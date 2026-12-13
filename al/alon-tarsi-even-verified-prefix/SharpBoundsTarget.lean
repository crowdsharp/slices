/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.AlonTarsiEvenVerifiedPrefixBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : AlonTarsiEvenVerifiedPrefixBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under al/alon-tarsi-even-verified-prefix/ (exclude .lake/) -/

/-
Adapted from the Apache-2.0 release of the Drisko congruence formalization.
https://github.com/david44hello/paper_alon-tarsi-1992-congruences/tree/v1.60/lean
Flattened dependency modules and added CrowdSharp row-permutation and prefix adapters.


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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


private theorem crowdsharp_pow_multiplicity_dvd {p n : ℕ} :
    p ^ multiplicity p n ∣ n :=
  pow_multiplicity_dvd p n

private theorem crowdsharp_finsupp_sum_apply {I A M : Type*} [AddCommMonoid M]
    (s : Finset I) (f : I → A →₀ M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => simp [Finset.sum_insert h, ih]

private theorem crowdsharp_polynomial_eval_sum {I R : Type*} [Semiring R]
    (x : R) (s : Finset I) (f : I → Polynomial R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => simp [Finset.sum_insert h, ih]

/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/








/-!
# Core Definitions for Latin Squares, Signs, and Congruence Moduli

This file defines Latin squares of order `n`, their row/column/symbol permutations and signs,
the signed counts `Δ_n = L^e_n - L^o_n` and `D_n` (for reduced squares), the isotopy group
`S_n^3`, the `q`-adic valuation `v_q` with `v_q(0) = ∞`, the natural modulus `M_q(n)`,
the obstruction integer `c_n`, and the minimal factorial-valuation function `f_q(n, N)`.
-/

namespace AlonTarsi

/-- A Latin square of order `n`, indexed by `Fin n`. -/
structure LatinSquare (n : ℕ) where
  entry : Fin n → Fin n → Fin n
  row_bijective : ∀ r : Fin n, Function.Bijective (fun c => entry r c)
  col_bijective : ∀ c : Fin n, Function.Bijective (fun r => entry r c)

@[ext]
theorem LatinSquare.ext {n : ℕ} {L₁ L₂ : LatinSquare n}
    (h : L₁.entry = L₂.entry) : L₁ = L₂ := by
  cases L₁; cases L₂; cases h; rfl

/-- Equivalence between `LatinSquare n` and the subtype of bijective-row/column grids. -/
def latinSquareSubtypeEquiv (n : ℕ) :
    LatinSquare n ≃
      { f : Fin n → Fin n → Fin n //
        (∀ r, Function.Bijective (fun c => f r c)) ∧
        (∀ c, Function.Bijective (fun r => f r c)) } where
  toFun L := ⟨L.entry, L.row_bijective, L.col_bijective⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {n : ℕ} : DecidableEq (LatinSquare n) :=
  fun L₁ L₂ => decidable_of_iff (L₁.entry = L₂.entry)
    ⟨LatinSquare.ext, fun h => h ▸ rfl⟩

noncomputable instance {n : ℕ} : Fintype (LatinSquare n) := by
  classical
  exact Fintype.ofEquiv _ (latinSquareSubtypeEquiv n).symm

/-- Row `r` of a Latin square `L`, viewed as a permutation of `Fin n`. -/
noncomputable def rowPerm {n : ℕ} (L : LatinSquare n) (r : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun c => L.entry r c) (L.row_bijective r)

/-- Column `c` of a Latin square `L`, viewed as a permutation of `Fin n`. -/
noncomputable def colPerm {n : ℕ} (L : LatinSquare n) (c : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun r => L.entry r c) (L.col_bijective c)

/-- Symbol permutation `ζ_s` sending row `r` to the unique column `c` with `L(r, c) = s`. -/
noncomputable def symPerm {n : ℕ} (L : LatinSquare n) (s : Fin n) : Equiv.Perm (Fin n) where
  toFun r := (rowPerm L r).symm s
  invFun c := (colPerm L c).symm s
  left_inv r := by
    apply (colPerm L ((rowPerm L r).symm s)).injective
    rw [Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply (rowPerm L r) s).symm
  right_inv c := by
    apply (rowPerm L ((colPerm L c).symm s)).injective
    rw [Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply (colPerm L c) s).symm

/-- Product of the signs of all rows of `L`. -/
noncomputable def rowSign {n : ℕ} (L : LatinSquare n) : ℤˣ :=
  ∏ r : Fin n, Equiv.Perm.sign (rowPerm L r)

/-- Product of the signs of all columns of `L`. -/
noncomputable def colSign {n : ℕ} (L : LatinSquare n) : ℤˣ :=
  ∏ c : Fin n, Equiv.Perm.sign (colPerm L c)

/-- Product of the signs of all symbol permutations of `L`. -/
noncomputable def symSign {n : ℕ} (L : LatinSquare n) : ℤˣ :=
  ∏ s : Fin n, Equiv.Perm.sign (symPerm L s)

/-- The sign `ε(L) = sgn_row(L) * sgn_col(L)` of a Latin square `L`. -/
noncomputable def squareSign {n : ℕ} (L : LatinSquare n) : ℤˣ :=
  rowSign L * colSign L

/-- Number `L^e_n` of even Latin squares of order `n`. -/
noncomputable def evenCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun L : LatinSquare n => squareSign L = 1).card

/-- Number `L^o_n` of odd Latin squares of order `n`. -/
noncomputable def oddCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun L : LatinSquare n => squareSign L = -1).card

/-- The signed count `Δ_n = L^e_n - L^o_n`. -/
noncomputable def delta (n : ℕ) : ℤ :=
  (evenCount n : ℤ) - (oddCount n : ℤ)

/-- A Latin square is reduced if its first row and first column are `0, 1, ..., n - 1`. -/
def IsReduced {n : ℕ} (L : LatinSquare n) : Prop :=
  ∀ h : 0 < n, (∀ c : Fin n, L.entry ⟨0, h⟩ c = c) ∧ (∀ r : Fin n, L.entry r ⟨0, h⟩ = r)

/-- The signed count `D_n` of reduced Latin squares of order `n`. -/
noncomputable def reducedDelta (n : ℕ) : ℤ := by
  classical
  exact ∑ L ∈ Finset.univ.filter (fun L : LatinSquare n => IsReduced L), (squareSign L : ℤ)

/-- The isotopy group `S_n^3`, acting on rows, columns, and symbols. -/
abbrev Isotopy (n : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

/-- Action of an isotopy `σ = (σ₁, σ₂, σ₃)` on a Latin square:
`(σ L)(σ₁ r, σ₂ c) = σ₃ (L(r, c))`. -/
def isotopyAct {n : ℕ} (σ : Isotopy n) (L : LatinSquare n) : LatinSquare n where
  entry r c := σ.2.2 (L.entry (σ.1.symm r) (σ.2.1.symm c))
  row_bijective r :=
    σ.2.2.bijective.comp ((L.row_bijective (σ.1.symm r)).comp σ.2.1.symm.bijective)
  col_bijective c :=
    σ.2.2.bijective.comp ((L.col_bijective (σ.2.1.symm c)).comp σ.1.symm.bijective)

instance {n : ℕ} : MulAction (Isotopy n) (LatinSquare n) where
  smul := isotopyAct
  one_smul L := by
    ext r c
    rfl
  mul_smul σ τ L := by
    ext r c
    rfl

/-- Transpose of a Latin square (exchanging rows and columns). -/
def transposeSquare {n : ℕ} (L : LatinSquare n) : LatinSquare n where
  entry r c := L.entry c r
  row_bijective r := L.col_bijective r
  col_bijective c := L.row_bijective c

/-- The `q`-adic valuation `v_q(x)` of an integer `x`, with the convention `v_q(0) = ∞`. -/
noncomputable def qVal (q : ℕ) (x : ℤ) : ℕ∞ :=
  if x = 0 then ⊤ else (padicValInt q x : ℕ∞)

/-- The natural modulus `M_q(n) = q^(v_q(n!) + v_q(n))` of `D_n` at a prime `q`. -/
noncomputable def naturalModulus (q n : ℕ) : ℕ :=
  q ^ (multiplicity q n.factorial + multiplicity q n)

/-- The Stones–Wanless obstruction integer `c_n = (n!)^3 / gcd(|Δ_n|, (n!)^3)`. -/
noncomputable def cVal (n : ℕ) : ℕ :=
  n.factorial ^ 3 / Nat.gcd (delta n).natAbs (n.factorial ^ 3)

/-- The minimal exponent `f_q(n, N)` of `q` in `m₁! ⋯ m_N!` over all positive integer
compositions `m₁ + ⋯ + m_N = n`. -/
noncomputable def fVal (q n N : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ m : Fin N → ℕ, (∀ i, 0 < m i) ∧ (∑ i, m i = n) ∧
    k = multiplicity q (∏ i, (m i).factorial) }

end AlonTarsi

/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/







/-!
# Definitions for the Prime `q = n / 2` Case

This file defines the Sylow `q`-subgroup `P ≅ F_q^6` of `S_{2q}^3`, elementary abelian
subgroups and their ranks, fixed-square sums `S(H)`, ordered-subset signs `θ(I)`, complete
maps and `τ_q, t_q`, rank-one generators `ℓ_0, ℓ_B, ℓ_C`, patterns, layers, centered layers
`Ω(E)`, mixed-orbit counts `N_{B,m}, N_{C,m}`, and the trace matrices
`A_X, B_X, E, F, U, S` built from minors of the generic circulant matrix `Γ(x)`.
-/

namespace AlonTarsi

/-- Bijection `{0, 1} × ZMod q ≃ Fin (2 * q)` ordering `ZMod q` by `0 < 1 < ... < q - 1`. -/
def blockEquiv (q : ℕ) [NeZero q] : Fin 2 × ZMod q ≃ Fin (2 * q) where
  toFun p := ⟨p.1.val * q + p.2.val, by
    have hq : 0 < q := NeZero.pos q
    have h1 : p.1.val = 0 ∨ p.1.val = 1 := by omega
    have h2 : p.2.val < q := p.2.val_lt
    rcases h1 with h1 | h1 <;> simp [h1] <;> omega⟩
  invFun k := (⟨k.val / q, by
    have hq : 0 < q := NeZero.pos q
    exact Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩, (k.val % q : ℕ))
  left_inv p := by
    have hq : 0 < q := NeZero.pos q
    have h2 : p.2.val < q := p.2.val_lt
    ext
    · change (p.1.val * q + p.2.val) / q = p.1.val
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt h2, add_zero]
    · apply ZMod.val_injective q
      change (((p.1.val * q + p.2.val) % q : ℕ) : ZMod q).val = p.2.val
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2, ZMod.val_natCast_of_lt h2]
  right_inv k := by
    have hq : 0 < q := NeZero.pos q
    apply Fin.ext
    change k.val / q * q + ((k.val % q : ℕ) : ZMod q).val = k.val
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq), Nat.mul_comm, Nat.div_add_mod]

/-- Translation within the two blocks `{0, 1} × ZMod q` by `(u₀, u₁)`. -/
def blockTransPerm (q : ℕ) [NeZero q] (u : Fin 2 → ZMod q) : Equiv.Perm (Fin (2 * q)) :=
  (blockEquiv q).symm.trans <|
    ({ toFun := fun p => (p.1, p.2 + u p.1)
       invFun := fun p => (p.1, p.2 - u p.1)
       left_inv := fun p => by ext <;> simp
       right_inv := fun p => by ext <;> simp } : Equiv.Perm (Fin 2 × ZMod q)).trans
    (blockEquiv q)

/-- Parameter space `(u₀, u₁; v₀, v₁; w₀, w₁) ∈ F_q^6` for the Sylow `q`-subgroup `P`. -/
abbrev SylowVec (q : ℕ) := (Fin 2 → ZMod q) × (Fin 2 → ZMod q) × (Fin 2 → ZMod q)

/-- Group homomorphism `Multiplicative (F_q^6) →* Isotopy (2 * q)` defining `P`. -/
def sylowHom (q : ℕ) [NeZero q] : Multiplicative (SylowVec q) →* Isotopy (2 * q) where
  toFun g :=
    let v := Multiplicative.toAdd g
    (blockTransPerm q v.1, blockTransPerm q v.2.1, blockTransPerm q v.2.2)
  map_one' := by
    have h0 : blockTransPerm q (0 : Fin 2 → ZMod q) = 1 := by
      ext k
      simp [blockTransPerm]
    change (blockTransPerm q 0, blockTransPerm q 0, blockTransPerm q 0) = (1, 1, 1)
    simp [h0]
  map_mul' g₁ g₂ := by
    have hmul : ∀ a b : Fin 2 → ZMod q,
        blockTransPerm q (a + b) = blockTransPerm q a * blockTransPerm q b := by
      intro a b
      ext k
      simp only [blockTransPerm, Equiv.Perm.mul_apply, Equiv.trans_apply,
        Equiv.coe_fn_mk, Equiv.symm_apply_apply, Pi.add_apply]
      have hadd :
          ((blockEquiv q).symm k).2 + (a ((blockEquiv q).symm k).1 + b ((blockEquiv q).symm k).1) =
          ((blockEquiv q).symm k).2 + b ((blockEquiv q).symm k).1 + a ((blockEquiv q).symm k).1 := by
        ring
      rw [hadd]
    change (blockTransPerm q ((Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1),
            blockTransPerm q ((Multiplicative.toAdd g₁).2.1 + (Multiplicative.toAdd g₂).2.1),
            blockTransPerm q ((Multiplicative.toAdd g₁).2.2 + (Multiplicative.toAdd g₂).2.2)) = _
    simp [hmul, Prod.mk_mul_mk]

/-- The Sylow `q`-subgroup `P ≅ F_q^6` of `Isotopy (2 * q)`. -/
def sylowP (q : ℕ) [NeZero q] : Subgroup (Isotopy (2 * q)) :=
  (sylowHom q).range

/-- Fixed-point set `Fix(H)` of a subgroup `H` acting on `X`. -/
def fixSet {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) : Set X :=
  { x : X | ∀ g ∈ H, g • x = x }

/-- Signed fixed-point sum `S_X(H) = ∑_{x ∈ Fix(H)} ε(x)`. -/
noncomputable def signedFixSum {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    (ε : X → ℤˣ) (H : Subgroup G) : ℤ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : X => x ∈ fixSet H), (ε x : ℤ)

/-- Signed count `S(H)` of Latin squares of order `2q` fixed by `H ≤ P`. -/
noncomputable def S_twoq (q : ℕ) [NeZero q] (H : Subgroup (sylowP q)) : ℤ :=
  signedFixSum (squareSign (n := 2 * q)) (H.map (sylowP q).subtype)

/-- A subgroup `H` is an elementary abelian `q`-group if it is abelian and of exponent dividing `q`. -/
def IsElemAbelian {G : Type*} [Group G] (q : ℕ) (H : Subgroup G) : Prop :=
  (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ∧ (∀ a ∈ H, a ^ q = 1)

/-- Rank `r(H) = log_q |H|` of a finite elementary abelian `q`-group `H`. -/
noncomputable def elemRank {G : Type*} [Group G] (q : ℕ) (H : Subgroup G) : ℕ :=
  Nat.log q (Nat.card H)

/-- Finset of nontrivial elementary abelian `q`-subgroups of a finite group `G`. -/
noncomputable def elemAbelianNontrivial {G : Type*} [Group G] [Fintype G] (q : ℕ) :
    Finset (Subgroup G) := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  exact Finset.univ.filter fun H : Subgroup G => H ≠ ⊥ ∧ IsElemAbelian q H

/-- Finset of subgroups of `P = sylowP q` of rank `r`. -/
noncomputable def sylowSubgroupsOfRank (q r : ℕ) [NeZero q] :
    Finset (Subgroup (sylowP q)) := by
  classical
  have : Finite (Subgroup (sylowP q)) :=
    Finite.of_injective (fun H : Subgroup (sylowP q) => (H : Set (sylowP q))) SetLike.coe_injective
  letI : Fintype (Subgroup (sylowP q)) := Fintype.ofFinite _
  exact Finset.univ.filter fun H : Subgroup (sylowP q) => elemRank q H = r

/-- Standard linear order `0 < 1 < ... < q - 1` on `ZMod q`. -/
@[instance_reducible]
def zmodLinearOrder (q : ℕ) [NeZero q] : LinearOrder (ZMod q) :=
  LinearOrder.lift' ZMod.val (ZMod.val_injective q)

/-- Sign of a bijection `f : A ≃ B` between equal-sized subsets of `ZMod q`,
using the increasing order `0 < 1 < ... < q - 1` on both subsets. -/
noncomputable def orderedSign {q : ℕ} [NeZero q] {A B : Finset (ZMod q)}
    (hcard : A.card = B.card) (f : A ≃ B) : ℤˣ := by
  letI : LinearOrder (ZMod q) := zmodLinearOrder q
  let eA : Fin A.card ≃o A := A.orderIsoOfFin rfl
  let eB : Fin A.card ≃o B := B.orderIsoOfFin hcard.symm
  exact Equiv.Perm.sign (eA.toEquiv.trans (f.trans eB.toEquiv.symm))

/-- Shuffle sign `θ(I) = (-1)^(ι(I) - C(|I|, 2))` of listing `I` before `Iᶜ` in `ZMod q`. -/
def thetaSign {q : ℕ} [NeZero q] (I : Finset (ZMod q)) : ℤˣ :=
  (-1 : ℤˣ) ^ ((∑ x ∈ I, x.val) - I.card.choose 2)

/-- A complete map (orthomorphism) of `ZMod q`: both `h` and `h - id` are bijections. -/
def IsCompleteMap {q : ℕ} (h : Equiv.Perm (ZMod q)) : Prop :=
  Function.Bijective (fun x : ZMod q => h x - x)

/-- Signed sum `τ_q = ∑_h sgn(h) sgn(h - id)` over all complete maps of `ZMod q`. -/
noncomputable def tauQ (q : ℕ) [NeZero q] : ℤ := by
  classical
  exact ∑ h : { h : Equiv.Perm (ZMod q) // IsCompleteMap h },
    ((Equiv.Perm.sign h.1 : ℤ) *
      (Equiv.Perm.sign (Equiv.ofBijective (fun x => h.1 x - x) h.2) : ℤ))

/-- Normalized signed sum `t_q` over complete maps with `h(0) = 0`. -/
noncomputable def tQ (q : ℕ) [NeZero q] : ℤ := by
  classical
  exact ∑ h ∈ Finset.univ.filter
      (fun h : { h : Equiv.Perm (ZMod q) // IsCompleteMap h } => h.1 0 = 0),
    ((Equiv.Perm.sign h.1 : ℤ) *
      (Equiv.Perm.sign (Equiv.ofBijective (fun x => h.1 x - x) h.2) : ℤ))

/-- Element of `P` specified by row, column, and symbol block shifts. -/
def sylowElem (q : ℕ) [NeZero q] (u₀ u₁ v₀ v₁ w₀ w₁ : ZMod q) : sylowP q :=
  ⟨sylowHom q (Multiplicative.ofAdd
      (fun a => if a = 0 then u₀ else u₁,
       fun b => if b = 0 then v₀ else v₁,
       fun c => if c = 0 then w₀ else w₁)),
    ⟨_, rfl⟩⟩

/-- Rank-one representative `ℓ_0 = (1,1; 1,1; 0,0)`. -/
def ell0 (q : ℕ) [NeZero q] : sylowP q := sylowElem q 1 1 1 1 0 0

/-- Rank-one representative `ℓ_B = (1,1; 1,1; 0,1)`. -/
def ellB (q : ℕ) [NeZero q] : sylowP q := sylowElem q 1 1 1 1 0 1

/-- Rank-one representative `ℓ_C = (1,1; 1,1; 1,1)`. -/
def ellC (q : ℕ) [NeZero q] : sylowP q := sylowElem q 1 1 1 1 1 1

/-- Stratum `m` of a Latin square `L` of order `2q`: number of offsets `d ∈ ZMod q`
for which `L((0,0), (0,d))` lies in the first symbol block `Σ_0`. -/
def stratumOf (q : ℕ) [NeZero q] (L : LatinSquare (2 * q)) : ℕ :=
  (Finset.univ.filter fun d : ZMod q =>
    ((blockEquiv q).symm (L.entry (blockEquiv q (0, 0)) (blockEquiv q (0, d)))).1 = 0).card

/-- A pattern `O = (O_{00}, O_{01}; O_{10}, O_{11})` of size `m` in `ZMod q`. -/
structure Pattern (q m : ℕ) [NeZero q] where
  O : Fin 2 → Fin 2 → Finset (ZMod q)
  card_00 : (O 0 0).card = m
  card_11 : (O 1 1).card = m
  card_01 : (O 0 1).card = q - m
  card_10 : (O 1 0).card = q - m

@[ext]
theorem Pattern.ext {q m : ℕ} [NeZero q] {P₁ P₂ : Pattern q m} (h : P₁.O = P₂.O) : P₁ = P₂ := by
  cases P₁; cases P₂; cases h; rfl

noncomputable instance {q m : ℕ} [NeZero q] : Fintype (Pattern q m) := by
  classical
  let e : Pattern q m ≃
      { O : Fin 2 → Fin 2 → Finset (ZMod q) //
        (O 0 0).card = m ∧ (O 1 1).card = m ∧ (O 0 1).card = q - m ∧ (O 1 0).card = q - m } :=
    { toFun := fun P => ⟨P.O, P.card_00, P.card_11, P.card_01, P.card_10⟩
      invFun := fun f => ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Complement `O^c` of a pattern of size `m`, forming a pattern of size `q - m`. -/
def Pattern.compl {q m : ℕ} [NeZero q] (hm : m ≤ q) (P : Pattern q m) : Pattern q (q - m) where
  O a b := (P.O a b)ᶜ
  card_00 := by simp [Finset.card_compl, ZMod.card, P.card_00]
  card_11 := by simp [Finset.card_compl, ZMod.card, P.card_11]
  card_01 := by simp [Finset.card_compl, ZMod.card, P.card_01, Nat.sub_sub_self hm]
  card_10 := by simp [Finset.card_compl, ZMod.card, P.card_10, Nat.sub_sub_self hm]

/-- A pattern `O` is centered if every `O_{ab}` has element sum `0` in `ZMod q`. -/
def Pattern.IsCentered {q m : ℕ} [NeZero q] (P : Pattern q m) : Prop :=
  ∀ a b : Fin 2, ∑ d ∈ P.O a b, d = 0

/-- Finset of all centered patterns of size `m` in `ZMod q`. -/
noncomputable def centeredPatterns (q m : ℕ) [NeZero q] : Finset (Pattern q m) := by
  classical
  exact Finset.univ.filter Pattern.IsCentered

/-- A moving layer `h = (h_{ab})` on a pattern `E`, satisfying (L1) and (L2). -/
structure Layer {q m : ℕ} [NeZero q] (E : Pattern q m) where
  h : ∀ a b : Fin 2, E.O a b → ZMod q
  L1 : ∀ a : Fin 2,
    Function.Bijective (fun x : E.O a 0 ⊕ E.O a 1 => Sum.elim (h a 0) (h a 1) x)
  L2 : ∀ b : Fin 2,
    Function.Bijective (fun x : E.O 0 b ⊕ E.O 1 b =>
      Sum.elim (fun d => h 0 b d - d.1) (fun d => h 1 b d - d.1) x)

@[ext]
theorem Layer.ext {q m : ℕ} [NeZero q] {E : Pattern q m} {h₁ h₂ : Layer E}
    (heq : h₁.h = h₂.h) : h₁ = h₂ := by
  cases h₁; cases h₂; cases heq; rfl

noncomputable instance {q m : ℕ} [NeZero q] (E : Pattern q m) : Fintype (Layer E) := by
  classical
  let e : Layer E ≃
      { h : ∀ a b : Fin 2, E.O a b → ZMod q //
        (∀ a, Function.Bijective (fun x : E.O a 0 ⊕ E.O a 1 => Sum.elim (h a 0) (h a 1) x)) ∧
        (∀ b, Function.Bijective (fun x : E.O 0 b ⊕ E.O 1 b =>
          Sum.elim (fun d => h 0 b d - d.1) (fun d => h 1 b d - d.1) x)) } :=
    { toFun := fun L => ⟨L.h, L.L1, L.L2⟩
      invFun := fun f => ⟨f.1, f.2.1, f.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Sign of a bijection `f : A ⊕ B ≃ ZMod q` relative to `A` before `B` and `0 < ... < q - 1`. -/
noncomputable def sumBijectionSign {q : ℕ} [NeZero q] {A B : Finset (ZMod q)}
    (f : (A ⊕ B) ≃ ZMod q) : ℤˣ := by
  letI : LinearOrder (ZMod q) := zmodLinearOrder q
  letI : LinearOrder A := Subtype.instLinearOrder _
  letI : LinearOrder B := Subtype.instLinearOrder _
  have hcard : Fintype.card (A ⊕ₗ B) = q := by
    have h1 : Fintype.card (A ⊕ₗ B) = Fintype.card (A ⊕ B) :=
      Fintype.card_congr ofLex
    rw [h1]
    simpa [ZMod.card] using Fintype.card_congr f
  let eDom : Fin q ≃o (A ⊕ₗ B) := Fintype.orderIsoFinOfCardEq (α := A ⊕ₗ B) hcard
  let eCod : Fin q ≃o ZMod q := Fintype.orderIsoFinOfCardEq (α := ZMod q) (ZMod.card q)
  exact Equiv.Perm.sign
    (eDom.toEquiv.trans (ofLex.trans (f.trans eCod.toEquiv.symm)))

/-- Sign `ω(h)` of a layer `h`: product of its two (L1) signs and two (L2) signs. -/
noncomputable def layerSign {q m : ℕ} [NeZero q] {E : Pattern q m} (L : Layer E) : ℤˣ :=
  (∏ a : Fin 2, sumBijectionSign (Equiv.ofBijective _ (L.L1 a))) *
  (∏ b : Fin 2, sumBijectionSign (Equiv.ofBijective _ (L.L2 b)))

/-- A layer `h` is centered if all four phase sums `Φ_{ab}(h) = ∑_{d ∈ E_{ab}} h_{ab}(d)` vanish. -/
def Layer.IsCentered {q m : ℕ} [NeZero q] {E : Pattern q m} (L : Layer E) : Prop :=
  ∀ a b : Fin 2, ∑ d : E.O a b, L.h a b d = 0

/-- Signed count `Ω(E) = ∑_{h centered} ω(h)` of centered layers on `E`. -/
noncomputable def OmegaSum {q m : ℕ} [NeZero q] (E : Pattern q m) : ℤ := by
  classical
  exact ∑ L ∈ Finset.univ.filter (fun L : Layer E => L.IsCentered), (layerSign L : ℤ)

/-- Subtype of Latin squares of order `2q` fixed by `ℓ` in stratum `m`. -/
abbrev StratumFix (q : ℕ) [NeZero q] (ℓ : sylowP q) (m : ℕ) :=
  { L : LatinSquare (2 * q) // L ∈ fixSet ((Subgroup.zpowers ℓ).map (sylowP q).subtype) ∧
      stratumOf q L = m }

/-- `sylowP q` preserves `StratumFix q ℓ m` (because `P` is abelian and block translations
preserve membership in `Σ_0` and permute offsets). -/
noncomputable def mixedOrbitCount (q : ℕ) [NeZero q] (ℓ : sylowP q) (m : ℕ) : ℤ := by
  classical
  let R : Setoid (StratumFix q ℓ m) :=
    { r := fun L₁ L₂ => ∃ g : sylowP q, g.1 • L₁.1 = L₂.1
      iseqv :=
        ⟨fun L => ⟨1, one_smul _ _⟩,
         fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg]; simp⟩,
         fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by rw [← h₂, ← h₁]; exact mul_smul _ _ _⟩⟩ }
  exact ∑ o : Quotient R, (squareSign (Quotient.out o).1 : ℤ)

/-- Signed sum of squares fixed by `ℓ` in the homogeneous strata `m = 0` and `m = q`. -/
noncomputable def homogStrataSum (q : ℕ) [NeZero q] (ℓ : sylowP q) : ℤ := by
  classical
  exact ∑ L ∈ (Finset.univ : Finset (LatinSquare (2 * q))).filter
      (fun L => L ∈ fixSet ((Subgroup.zpowers ℓ).map (sylowP q).subtype) ∧
        (stratumOf q L = 0 ∨ stratumOf q L = q)),
    (squareSign L : ℤ)

/-- `N_{B, m}`: signed number of `P`-orbits of mixed stratum `m` fixed by `ℓ_B`. -/
noncomputable def mixedOrbitCountB (q m : ℕ) [NeZero q] : ℤ :=
  mixedOrbitCount q (ellB q) m

/-- `N_{C, m}`: signed number of `P`-orbits of mixed stratum `m` fixed by `ℓ_C`. -/
noncomputable def mixedOrbitCountC (q m : ℕ) [NeZero q] : ℤ :=
  mixedOrbitCount q (ellC q) m

/-- `N_B = ∑_{0 < m < q} N_{B, m}`. -/
noncomputable def NB (q : ℕ) [NeZero q] : ℤ :=
  ∑ m ∈ Finset.Ioo 0 q, mixedOrbitCountB q m

/-- `N_C = ∑_{0 < m < q} N_{C, m}`. -/
noncomputable def NC (q : ℕ) [NeZero q] : ℤ :=
  ∑ m ∈ Finset.Ioo 0 q, mixedOrbitCountC q m

/-- `Z_Y(I, J)`: sum of `sgn(h) sgn(h - id)` over bijections `h : Y ≃ I` such that
`d ↦ h(d) - d` is a bijection `Y → J`. -/
noncomputable def ZY {q : ℕ} [NeZero q] (Y I J : Finset (ZMod q)) : ℤ := by
  classical
  exact if hYI : Y.card = I.card then
    if hYJ : Y.card = J.card then
      ∑ h : Y ≃ I,
        if hmem : ∀ d : Y, (h d).1 - d.1 ∈ J then
          if hbij : Function.Bijective (fun d : Y => (⟨(h d).1 - d.1, hmem d⟩ : J)) then
            (orderedSign hYI h : ℤ) *
              (orderedSign hYJ (Equiv.ofBijective _ hbij) : ℤ)
          else 0
        else 0
    else 0
  else 0

/-- The generic `q × q` circulant matrix `Γ(x) = ∑_d x_d T_d` with `(Γ(x))_{ij} = x_{i - j}`. -/
noncomputable def genericCirculant (q : ℕ) [NeZero q] :
    Matrix (ZMod q) (ZMod q) (MvPolynomial (ZMod q) ℤ) :=
  Matrix.of fun i j => MvPolynomial.X (i - j)

/-- Submatrix `Γ(x)[I, J]` for equal-sized subsets `I, J ⊆ ZMod q`, ordered by `0 < ... < q - 1`. -/
noncomputable def circulantSubmatrix {q : ℕ} [NeZero q] {I J : Finset (ZMod q)}
    (hIJ : I.card = J.card) :
    Matrix (Fin I.card) (Fin I.card) (MvPolynomial (ZMod q) ℤ) := by
  letI : LinearOrder (ZMod q) := zmodLinearOrder q
  let eI : Fin I.card ≃o I := I.orderIsoOfFin rfl
  let eJ : Fin I.card ≃o J := J.orderIsoOfFin hIJ.symm
  exact Matrix.of fun r c => genericCirculant q (eI r).1 (eJ c).1

/-- Indicator monomial `x^Y = ∏_{d ∈ Y} x_d`. -/
noncomputable def subsetMonomial {q : ℕ} [NeZero q] (Y : Finset (ZMod q)) : ZMod q →₀ ℕ := by
  classical
  exact Finsupp.equivFunOnFinite.symm fun d => if d ∈ Y then 1 else 0

/-- Set `C_m` of centered `m`-subsets of `ZMod q`. -/
def centeredSubsets (q m : ℕ) [NeZero q] : Finset (Finset (ZMod q)) :=
  Finset.univ.filter fun X : Finset (ZMod q) => X.card = m ∧ ∑ d ∈ X, d = 0

/-- Index type for `C_m`. -/
abbrev CenteredIdx (q m : ℕ) [NeZero q] := { X : Finset (ZMod q) // X ∈ centeredSubsets q m }

/-- For odd `q`, the sum of all elements of `ZMod q` is `0`. -/
lemma sum_univ_zmod_odd {q : ℕ} [NeZero q] (hodd : Odd q) :
    (∑ x : ZMod q, x) = 0 := by
  have h2 : (2 : ZMod q) * (∑ x : ZMod q, x) = 0 := by
    have hneg : (∑ x : ZMod q, -x) = ∑ x : ZMod q, x :=
      Equiv.sum_comp (Equiv.neg (ZMod q)) (fun x => x)
    rw [Finset.sum_neg_distrib] at hneg
    calc (2 : ZMod q) * (∑ x : ZMod q, x)
        = (∑ x : ZMod q, x) + (∑ x : ZMod q, x) := two_mul _
      _ = (∑ x : ZMod q, x) + -(∑ x : ZMod q, x) := congrArg ((∑ x : ZMod q, x) + ·) hneg.symm
      _ = 0 := add_neg_cancel _
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hodd
  have hunit : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
  exact hunit.mul_right_eq_zero.mp h2

/-- Complement of a centered `(q - m)`-subset gives a centered `m`-subset when `q` is odd. -/
def complCentered {q m : ℕ} [NeZero q] (hodd : Odd q) (hm : m ≤ q)
    (X : Finset (ZMod q)) (hcard : X.card = q - m) (hsum : ∑ d ∈ X, d = 0) :
    CenteredIdx q m :=
  ⟨Xᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simp [Finset.card_compl, ZMod.card, hcard, Nat.sub_sub_self hm],
    by
      have htot := Finset.sum_add_sum_compl X (fun d : ZMod q => d)
      rw [hsum, zero_add, sum_univ_zmod_odd hodd] at htot
      exact htot⟩⟩

/-- Negation `-X` of a centered `m`-subset of `ZMod q`. -/
def negCentered {q m : ℕ} [NeZero q] (X : CenteredIdx q m) : CenteredIdx q m :=
  ⟨X.1.image (fun d => -d), by
    have hX := Finset.mem_filter.mp X.2
    dsimp only [centeredSubsets]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ neg_injective, hX.2.1]
    · rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h), Finset.sum_neg_distrib, hX.2.2,
        neg_zero]⟩

/-- Matrix `A_X(I, J) = Z_X(I, J)` indexed by `C_m`. -/
noncomputable def matA (q m : ℕ) [NeZero q] (X : CenteredIdx q m) :
    Matrix (CenteredIdx q m) (CenteredIdx q m) ℤ :=
  Matrix.of fun I J => ZY X.1 I.1 J.1

/-- Matrix `B_X(I, J) = θ(I) θ(J) Z_{Xᶜ}(Iᶜ, Jᶜ)` indexed by `C_m`. -/
noncomputable def matB (q m : ℕ) [NeZero q] (X : CenteredIdx q m) :
    Matrix (CenteredIdx q m) (CenteredIdx q m) ℤ :=
  Matrix.of fun I J => (thetaSign I.1 : ℤ) * (thetaSign J.1 : ℤ) * ZY X.1ᶜ I.1ᶜ J.1ᶜ

/-- Sum matrix `E = ∑_{X ∈ C_m} A_X`. -/
noncomputable def matE (q m : ℕ) [NeZero q] : Matrix (CenteredIdx q m) (CenteredIdx q m) ℤ :=
  ∑ X : CenteredIdx q m, matA q m X

/-- Sum matrix `F = ∑_{X ∈ C_m} B_X`. -/
noncomputable def matF (q m : ℕ) [NeZero q] : Matrix (CenteredIdx q m) (CenteredIdx q m) ℤ :=
  ∑ X : CenteredIdx q m, matB q m X

/-- Kronecker product `A ⊗ B` of square matrices. -/
def kronMat {α β R : Type*} [Mul R] (A : Matrix α α R) (B : Matrix β β R) :
    Matrix (α × β) (α × β) R :=
  Matrix.of fun p r => A p.1 r.1 * B p.2 r.2

/-- Tensor-sum matrix `U = ∑_{X ∈ C_m} A_X ⊗ B_X` indexed by `C_m × C_m`. -/
noncomputable def matU (q m : ℕ) [NeZero q] :
    Matrix (CenteredIdx q m × CenteredIdx q m) (CenteredIdx q m × CenteredIdx q m) ℤ :=
  ∑ X : CenteredIdx q m, kronMat (matA q m X) (matB q m X)

/-- Swap matrix `S` on `C_m × C_m`: `S((I, J), (I', J')) = [I = J' ∧ J = I']`. -/
def matS (q m : ℕ) [NeZero q] :
    Matrix (CenteredIdx q m × CenteredIdx q m) (CenteredIdx q m × CenteredIdx q m) ℤ :=
  Matrix.of fun p r => if p.1 = r.2 ∧ p.2 = r.1 then 1 else 0

/-- Transpose of a subgroup `H ≤ P` (exchanging row and column coordinates). -/
def transposeSubgroup {q : ℕ} [NeZero q] (H : Subgroup (sylowP q)) : Subgroup (sylowP q) :=
  let swap : Isotopy (2 * q) ≃* Isotopy (2 * q) :=
    { toFun := fun σ => (σ.2.1, σ.1, σ.2.2)
      invFun := fun σ => (σ.2.1, σ.1, σ.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  H.map
    { toFun := fun g => ⟨swap g.1, by
        rcases g.2 with ⟨v, hv⟩
        refine ⟨Multiplicative.ofAdd
          ((Multiplicative.toAdd v).2.1, (Multiplicative.toAdd v).1, (Multiplicative.toAdd v).2.2),
          ?_⟩
        rw [← hv]; rfl⟩
      map_one' := by ext <;> rfl
      map_mul' := fun _ _ => by ext <;> rfl }

/-- Helper: given a `1`-variable or `2`-variable block rescaling or interchange on `{0, 1} × ZMod q`. -/
def blockSwapPerm (q : ℕ) [NeZero q] : Equiv.Perm (Fin (2 * q)) :=
  (blockEquiv q).symm.trans <|
    ({ toFun := fun p => (1 - p.1, p.2)
       invFun := fun p => (1 - p.1, p.2)
       left_inv := fun p => by
         rcases p with ⟨⟨i, hi⟩, x⟩
         have h : i = 0 ∨ i = 1 := by omega
         rcases h with rfl | rfl <;> rfl
       right_inv := fun p => by
         rcases p with ⟨⟨i, hi⟩, x⟩
         have h : i = 0 ∨ i = 1 := by omega
         rcases h with rfl | rfl <;> rfl } : Equiv.Perm (Fin 2 × ZMod q)).trans
    (blockEquiv q)

/-- Rescaling of a single block `a₀ ∈ Fin 2` by `λ : (ZMod q)ˣ`. -/
def blockScalePerm (q : ℕ) [NeZero q] (a₀ : Fin 2) (lam : (ZMod q)ˣ) : Equiv.Perm (Fin (2 * q)) :=
  (blockEquiv q).symm.trans <|
    ({ toFun := fun p => (p.1, if p.1 = a₀ then lam.1 * p.2 else p.2)
       invFun := fun p => (p.1, if p.1 = a₀ then (lam⁻¹).1 * p.2 else p.2)
       left_inv := fun p => by
         ext
         · rfl
         · dsimp; split_ifs <;> simp [← mul_assoc]
       right_inv := fun p => by
         ext
         · rfl
         · dsimp; split_ifs <;> simp [← mul_assoc] } : Equiv.Perm (Fin 2 × ZMod q)).trans
    (blockEquiv q)

end AlonTarsi

/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/






/-!
# Multidigraphs, Circuit Partition Polynomials, and Vertex Removal

This file defines finite multidigraphs, `d`-regularity, transition systems, closed-trail
counts, the circuit partition polynomial `j(H; x)`, its evaluation `j(M) = j(H; -d)`,
the complete digraph with loops `K_n^∘`, single-vertex removal `H_σ`, subset elimination
`H_{π_T}`, and multidigraph automorphisms.
-/

namespace AlonTarsi

/-- A finite multidigraph on vertex set `V` with labeled arcs. -/
structure Multidigraph (V : Type) where
  Arc : Type
  [arcFintype : Fintype Arc]
  [arcDecEq : DecidableEq Arc]
  tail : Arc → V
  head : Arc → V

attribute [instance] Multidigraph.arcFintype Multidigraph.arcDecEq

/-- Adjacency matrix `M(H)` whose `(u, v)` entry is the number of arcs from `u` to `v`. -/
def adjMatrix {V : Type} [DecidableEq V] (H : Multidigraph V) : Matrix V V ℕ :=
  Matrix.of fun u v => (Finset.univ.filter fun a : H.Arc => H.tail a = u ∧ H.head a = v).card

/-- A multidigraph `H` is `d`-regular if every vertex has in-degree `d` and out-degree `d`. -/
def IsRegular {V : Type} [DecidableEq V] (H : Multidigraph V) (d : ℕ) : Prop :=
  (∀ v : V, (Finset.univ.filter fun a : H.Arc => H.head a = v).card = d) ∧
  (∀ v : V, (Finset.univ.filter fun a : H.Arc => H.tail a = v).card = d)

/-- Arcs entering vertex `v`. -/
abbrev inArcs {V : Type} (H : Multidigraph V) (v : V) := { a : H.Arc // H.head a = v }

/-- Arcs leaving vertex `v`. -/
abbrev outArcs {V : Type} (H : Multidigraph V) (v : V) := { a : H.Arc // H.tail a = v }

/-- A transition system assigns at each vertex `v` a bijection from incoming arcs to outgoing arcs. -/
abbrev TransitionSystem {V : Type} (H : Multidigraph V) :=
  ∀ v : V, inArcs H v ≃ outArcs H v

/-- The permutation of arcs induced by a transition system: `a ↦ π_{head(a)}(a)`. -/
def arcPerm {V : Type} (H : Multidigraph V) (π : TransitionSystem H) : Equiv.Perm H.Arc where
  toFun a := (π (H.head a) ⟨a, rfl⟩).1
  invFun b := ((π (H.tail b)).symm ⟨b, rfl⟩).1
  left_inv a := by
    let b := π (H.head a) ⟨a, rfl⟩
    have hb : H.tail b.1 = H.head a := b.2
    change ((π (H.tail b.1)).symm ⟨b.1, rfl⟩).1 = a
    have hsub : ∀ {v : V} (hv : H.tail b.1 = v),
        ((π v).symm ⟨b.1, hv⟩).1 = ((π (H.tail b.1)).symm ⟨b.1, rfl⟩).1 := by
      intro v hv; subst hv; rfl
    rw [← hsub hb]
    have hb_eq : (⟨b.1, hb⟩ : outArcs H (H.head a)) = b := rfl
    rw [hb_eq]
    exact congrArg Subtype.val ((π (H.head a)).symm_apply_apply ⟨a, rfl⟩)
  right_inv b := by
    let a := (π (H.tail b)).symm ⟨b, rfl⟩
    have ha : H.head a.1 = H.tail b := a.2
    change (π (H.head a.1) ⟨a.1, rfl⟩).1 = b
    have hsub : ∀ {v : V} (hv : H.head a.1 = v),
        (π v ⟨a.1, hv⟩).1 = (π (H.head a.1) ⟨a.1, rfl⟩).1 := by
      intro v hv; subst hv; rfl
    rw [← hsub ha]
    have ha_eq : (⟨a.1, ha⟩ : inArcs H (H.tail b)) = a := rfl
    rw [ha_eq]
    exact congrArg Subtype.val ((π (H.tail b)).apply_symm_apply ⟨b, rfl⟩)

/-- Number of cycles (including fixed points / 1-cycles) of a permutation of a finite type. -/
noncomputable def permCycleCount {α : Type*} [Fintype α] (p : Equiv.Perm α) : ℕ := by
  classical
  exact Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers p) α))

/-- Number `cyc(π)` of closed trails in the transition system `π`. -/
noncomputable def cycCount {V : Type} (H : Multidigraph V) (π : TransitionSystem H) : ℕ :=
  permCycleCount (arcPerm H π)

/-- The circuit partition polynomial `j(H; x) = ∑_π x^{cyc(π)}`. -/
noncomputable def circuitPoly {V : Type} [Fintype V] (H : Multidigraph V) : Polynomial ℤ := by
  classical
  exact ∑ π : TransitionSystem H, Polynomial.X ^ (cycCount H π)

/-- Canonical multidigraph constructed from an adjacency matrix `M`. -/
def ofMatrix {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℕ) : Multidigraph V where
  Arc := Σ u : V, Σ v : V, Fin (M u v)
  arcFintype :=
    letI : ∀ u : V, Fintype (Σ v : V, Fin (M u v)) := fun _ => Sigma.instFintype
    Sigma.instFintype
  tail a := a.1
  head a := a.2.1

/-- Evaluation `j(M) = j(H; -d)` for a `d`-regular matrix `M`. -/
noncomputable def circuitEval {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℕ) (d : ℕ) : ℤ :=
  (circuitPoly (ofMatrix M)).eval (-(d : ℤ))

/-- The all-ones matrix `J` on vertex set `V`. -/
def allOnesMatrix (V : Type) : Matrix V V ℕ :=
  Matrix.of fun _ _ => 1

/-- The complete digraph with one loop at each vertex, `K_n^∘`. -/
def completeLoopDigraph (n : ℕ) : Multidigraph (Fin n) :=
  ofMatrix (allOnesMatrix (Fin n))

/-- The generic `V × V` matrix `X = (x_{uv})` of independent indeterminates over `ℤ`. -/
noncomputable def genericMatrix (V : Type) [Fintype V] [DecidableEq V] :
    Matrix V V (MvPolynomial (V × V) ℤ) :=
  Matrix.of fun u v => MvPolynomial.X (u, v)

/-- Monomial exponent `x^M` corresponding to a matrix `M : Matrix V V ℕ`. -/
noncomputable def matMonomial {V : Type} [Fintype V] (M : Matrix V V ℕ) : (V × V) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => M p.1 p.2

/-- The coefficient `[x^M] det(X)^d`. -/
noncomputable def detPowCoeff {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℕ) (d : ℕ) : ℤ :=
  ((genericMatrix V).det ^ d).coeff (matMonomial M)

/-- Non-loop arcs entering vertex `w`. -/
abbrev nonLoopIn {V : Type} (H : Multidigraph V) (w : V) :=
  { a : H.Arc // H.head a = w ∧ H.tail a ≠ w }

/-- Non-loop arcs leaving vertex `w`. -/
abbrev nonLoopOut {V : Type} (H : Multidigraph V) (w : V) :=
  { a : H.Arc // H.tail a = w ∧ H.head a ≠ w }

/-- The multidigraph `H_σ` on `V \ {w}` obtained by removing `w` along a bijection `σ`
from non-loop arcs into `w` to non-loop arcs out of `w`. -/
def elimDigraph {V : Type} [DecidableEq V] (H : Multidigraph V) (w : V)
    (σ : nonLoopIn H w ≃ nonLoopOut H w) : Multidigraph { v : V // v ≠ w } where
  Arc := { a : H.Arc // H.tail a ≠ w ∧ H.head a ≠ w } ⊕ nonLoopIn H w
  tail
    | Sum.inl a => ⟨H.tail a.1, a.2.1⟩
    | Sum.inr e => ⟨H.tail e.1, e.2.2⟩
  head
    | Sum.inl a => ⟨H.head a.1, a.2.2⟩
    | Sum.inr e => ⟨H.head (σ e).1, (σ e).2.2⟩

/-- Restriction of a matrix `M` to `V \ {w}`. -/
def subMatrix {V : Type} (M : Matrix V V ℕ) (w : V) :
    Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ :=
  Matrix.of fun u v => M u.1 v.1

/-- Valid profile matrices `R` on `(V \ {w})²` with row sums `M_{uw}` and column sums `M_{wv}`. -/
def ValidProfile {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℕ) (w : V)
    (R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ) : Prop :=
  (∀ u : { v : V // v ≠ w }, ∑ v, R u v = M u.1 w) ∧
  (∀ v : { v : V // v ≠ w }, ∑ u, R u v = M w v.1)

/-- The set of valid profiles for `(M, w)` is finite because each entry `R u v ≤ M u.1 w`. -/
noncomputable instance validProfileFintype {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℕ) (w : V) :
    Fintype { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R } := by
  classical
  let f : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R } →
      (u : { v : V // v ≠ w }) → { v : V // v ≠ w } → Fin (M u.1 w + 1) :=
    fun R u v => ⟨R.1 u v, Nat.lt_succ_of_le <| by
      calc R.1 u v ≤ ∑ v', R.1 u v' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        _ = M u.1 w := R.2.1 u⟩
  have hf : Function.Injective f := by
    intro R₁ R₂ h
    apply Subtype.ext
    ext u v
    exact congrArg Fin.val (congrFun (congrFun h u) v)
  have : Finite { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R } :=
    Finite.of_injective f hf
  exact Fintype.ofFinite _

/-- The profile multiplicity `count(R)` from vertex removal (E'). -/
def profileCount {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℕ) (w : V)
    (R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ) : ℕ :=
  ((∏ u : { v : V // v ≠ w }, (M u.1 w).factorial) *
    (∏ v : { v : V // v ≠ w }, (M w v.1).factorial)) /
  (∏ u : { v : V // v ≠ w }, ∏ v : { v : V // v ≠ w }, (R u v).factorial)

/-- Families of transitions `π_T` at the vertices outside a subset `S ⊆ V`. -/
abbrev PartialTransition {V : Type} (H : Multidigraph V) (S : Finset V) :=
  ∀ w : { v : V // v ∉ S }, inArcs H w.1 ≃ outArcs H w.1

/-- One transition step inside `T = Sᶜ`: if `head(a) ∉ S`, advance along `π_T`; otherwise stay. -/
def partialStep {V : Type} [DecidableEq V] (H : Multidigraph V) (S : Finset V)
    (πT : PartialTransition H S) (a : H.Arc) : H.Arc :=
  if h : H.head a ∉ S then (πT ⟨H.head a, h⟩ ⟨a, rfl⟩).1 else a

/-- Injectivity of `partialStep` on arcs whose head lies outside `S`. -/
lemma partialStep_inj_on_outside {V : Type} [DecidableEq V] (H : Multidigraph V) (S : Finset V)
    (πT : PartialTransition H S) {a b : H.Arc} (ha : H.head a ∉ S) (hb : H.head b ∉ S)
    (hstep : partialStep H S πT a = partialStep H S πT b) : a = b := by
  simp [partialStep, ha, hb] at hstep
  have h1 : H.tail (πT ⟨H.head a, ha⟩ ⟨a, rfl⟩).1 = H.head a := (πT ⟨H.head a, ha⟩ ⟨a, rfl⟩).2
  have h2 : H.tail (πT ⟨H.head b, hb⟩ ⟨b, rfl⟩).1 = H.head b := (πT ⟨H.head b, hb⟩ ⟨b, rfl⟩).2
  have hhead : H.head a = H.head b := by rw [← h1, hstep, h2]
  have hsub : ∀ {v : V} (hv : H.head a = v) (hmem : v ∉ S),
      (πT ⟨v, hmem⟩ ⟨a, hv⟩).1 = (πT ⟨H.head a, ha⟩ ⟨a, rfl⟩).1 := by
    intro v hv hmem; subst hv; rfl
  have hval : (πT ⟨H.head b, hb⟩ ⟨a, hhead⟩).1 = (πT ⟨H.head b, hb⟩ ⟨b, rfl⟩).1 := by
    rw [hsub hhead hb, hstep]
  have hinj := (πT ⟨H.head b, hb⟩).injective (Subtype.ext hval)
  exact congrArg Subtype.val hinj

/-- Every exit from `S` to `T` eventually reaches an entry back into `S` under `partialStep`. -/
lemma exit_reaches_S {V : Type} [DecidableEq V] (H : Multidigraph V) (S : Finset V)
    (πT : PartialTransition H S) (e : H.Arc) (htail : H.tail e ∈ S) (_hhead : H.head e ∉ S) :
    ∃ k : ℕ, H.head ((partialStep H S πT)^[k] e) ∈ S := by
  by_contra hno
  push Not at hno
  have htail_succ : ∀ n, H.tail ((partialStep H S πT)^[n + 1] e) ∉ S := by
    intro n
    rw [Function.iterate_succ_apply']
    simp [partialStep, hno n]
    have h1 := (πT ⟨H.head ((partialStep H S πT)^[n] e), hno n⟩
      ⟨(partialStep H S πT)^[n] e, rfl⟩).2
    simpa [h1] using hno n
  have hinj : Function.Injective (fun n : ℕ => (partialStep H S πT)^[n] e) := by
    intro i j hij
    dsimp only at hij
    wlog hlt : i ≤ j generalizing i j
    · exact (this hij.symm (le_of_not_ge hlt)).symm
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => rfl
      | succ k =>
        exfalso
        have h0 : e = (partialStep H S πT)^[k + 1] e := hij
        exact htail_succ k (h0 ▸ htail)
    | succ m ih =>
      cases j with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hij
        have hprev := partialStep_inj_on_outside H S πT (hno m) (hno k) hij
        exact congrArg Nat.succ (ih hprev (Nat.le_of_succ_le_succ hlt))
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- The entry arc ending the walk through `T` from an exit arc `e`. -/
noncomputable def walkEnd {V : Type} [DecidableEq V] (H : Multidigraph V) (S : Finset V)
    (πT : PartialTransition H S)
    (e : { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S }) :
    { a : H.Arc // H.head a ∈ S } := by
  classical
  let k := Nat.find (exit_reaches_S H S πT e.1 e.2.1 e.2.2)
  exact ⟨(partialStep H S πT)^[k] e.1, Nat.find_spec (exit_reaches_S H S πT e.1 e.2.1 e.2.2)⟩

/-- Arcs trapped in closed trails strictly inside `T = Sᶜ` under `π_T`. -/
abbrev closedTArcs {V : Type} [DecidableEq V] (H : Multidigraph V) (S : Finset V)
    (πT : PartialTransition H S) :=
  { a : H.Arc // ∀ n : ℕ, H.head ((partialStep H S πT)^[n] a) ∉ S }

/-- `partialStep` induces a permutation on `closedTArcs H S πT`. -/
noncomputable def closedTPerm {V : Type} [DecidableEq V] (H : Multidigraph V) (S : Finset V)
    (πT : PartialTransition H S) : Equiv.Perm (closedTArcs H S πT) := by
  classical
  let f : closedTArcs H S πT → closedTArcs H S πT := fun a =>
    ⟨partialStep H S πT a.1, fun n => by
      have := a.2 (n + 1)
      rwa [Function.iterate_succ_apply] at this⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact partialStep_inj_on_outside H S πT (a.2 0) (b.2 0) (congrArg Subtype.val hab)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

/-- Number `cyc_T(π_T)` of closed trails strictly inside `T = Sᶜ`. -/
noncomputable def cycInsideT {V : Type} [DecidableEq V] (H : Multidigraph V) (S : Finset V)
    (πT : PartialTransition H S) : ℕ := by
  classical
  exact permCycleCount (closedTPerm H S πT)

/-- The reduced multidigraph `H_{π_T}` on `S` obtained by contracting walks through `T = Sᶜ`. -/
noncomputable def splitDigraph {V : Type} [DecidableEq V] (H : Multidigraph V) (S : Finset V)
    (πT : PartialTransition H S) : Multidigraph { v : V // v ∈ S } where
  Arc := { a : H.Arc // H.tail a ∈ S ∧ H.head a ∈ S } ⊕
    { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S }
  tail
    | Sum.inl a => ⟨H.tail a.1, a.2.1⟩
    | Sum.inr e => ⟨H.tail e.1, e.2.1⟩
  head
    | Sum.inl a => ⟨H.head a.1, a.2.2⟩
    | Sum.inr e => ⟨H.head (walkEnd H S πT e).1, (walkEnd H S πT e).2⟩

/-- An automorphism of a multidigraph `H`: a vertex permutation and an arc permutation
preserving tails and heads. -/
structure MultidigraphAut {V : Type} (H : Multidigraph V) where
  vPerm : Equiv.Perm V
  aPerm : Equiv.Perm H.Arc
  map_tail : ∀ a : H.Arc, H.tail (aPerm a) = vPerm (H.tail a)
  map_head : ∀ a : H.Arc, H.head (aPerm a) = vPerm (H.head a)

@[ext]
theorem MultidigraphAut.ext {V : Type} {H : Multidigraph V}
    {g₁ g₂ : MultidigraphAut H} (hv : g₁.vPerm = g₂.vPerm) (ha : g₁.aPerm = g₂.aPerm) :
    g₁ = g₂ := by
  cases g₁; cases g₂; cases hv; cases ha; rfl

instance {V : Type} (H : Multidigraph V) : Group (MultidigraphAut H) where
  mul g₁ g₂ :=
    { vPerm := g₁.vPerm * g₂.vPerm
      aPerm := g₁.aPerm * g₂.aPerm
      map_tail := fun a => by simp [g₁.map_tail, g₂.map_tail]
      map_head := fun a => by simp [g₁.map_head, g₂.map_head] }
  one :=
    { vPerm := 1
      aPerm := 1
      map_tail := fun _ => rfl
      map_head := fun _ => rfl }
  inv g :=
    { vPerm := g.vPerm⁻¹
      aPerm := g.aPerm⁻¹
      map_tail := fun a => by
        apply g.vPerm.injective
        rw [← g.map_tail]
        change H.tail (g.aPerm (g.aPerm.symm a)) = g.vPerm (g.vPerm.symm (H.tail a))
        rw [g.aPerm.apply_symm_apply, g.vPerm.apply_symm_apply]
      map_head := fun a => by
        apply g.vPerm.injective
        rw [← g.map_head]
        change H.head (g.aPerm (g.aPerm.symm a)) = g.vPerm (g.vPerm.symm (H.head a))
        rw [g.aPerm.apply_symm_apply, g.vPerm.apply_symm_apply] }
  mul_assoc _ _ _ := by apply MultidigraphAut.ext <;> exact mul_assoc _ _ _
  one_mul _ := by apply MultidigraphAut.ext <;> exact one_mul _
  mul_one _ := by apply MultidigraphAut.ext <;> exact mul_one _
  inv_mul_cancel _ := by apply MultidigraphAut.ext <;> exact inv_mul_cancel _

/-- Action of a multidigraph automorphism `g` preserving `T = Sᶜ` on `PartialTransition H S`. -/
def autActPartial {V : Type} [DecidableEq V] {H : Multidigraph V} {S : Finset V}
    (g : MultidigraphAut H) (hS : ∀ v, v ∈ S ↔ g.vPerm v ∈ S)
    (πT : PartialTransition H S) : PartialTransition H S :=
  fun w =>
    let w' : { v : V // v ∉ S } := ⟨g.vPerm.symm w.1, by
      intro hmem
      have := (hS (g.vPerm.symm w.1)).mp hmem
      rw [g.vPerm.apply_symm_apply] at this
      exact w.2 this⟩
    { toFun := fun e =>
        let e' : inArcs H w'.1 := ⟨g.aPerm.symm e.1, by
          apply g.vPerm.injective
          rw [← g.map_head, g.aPerm.apply_symm_apply, e.2, g.vPerm.apply_symm_apply]⟩
        ⟨g.aPerm (πT w' e').1, by
          rw [g.map_tail, (πT w' e').2, g.vPerm.apply_symm_apply]⟩
      invFun := fun f =>
        let f' : outArcs H w'.1 := ⟨g.aPerm.symm f.1, by
          apply g.vPerm.injective
          rw [← g.map_tail, g.aPerm.apply_symm_apply, f.2, g.vPerm.apply_symm_apply]⟩
        ⟨g.aPerm ((πT w').symm f').1, by
          rw [g.map_head, ((πT w').symm f').2, g.vPerm.apply_symm_apply]⟩
      left_inv := fun e => by
        apply Subtype.ext
        simp
      right_inv := fun f => by
        apply Subtype.ext
        simp }

end AlonTarsi

/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/




/-!
# Basic Identities for Latin Squares, Signs, Isotopies, and Normalization

Proves the Section 1 and Section 2 identities directly from Lean's standard axioms:
- `odd_order_delta_zero_proved`: `L^e_n = L^o_n` and `Δ_n = 0` for odd `n > 1`.
- `eq_janssen_proved`: Janssen's identity `sgn_row(L) * sgn_col(L) * sgn_sym(L) = (-1)^(n(n-1)/2)`.
- `eq_isotopy_proved`: Isotopy sign transformation formulas and invariance for even `n`.
- `eq_normal_proved`: Normalization `Δ_n = n! (n - 1)! D_n` for even `n`.
- `eq_cn_reduced_proved`: `c_n = (n! n) / gcd(|D_n|, n! n)` and `q ∤ c_n ↔ M_q(n) ∣ D_n`.
-/

namespace AlonTarsi.Proofs

open AlonTarsi

/-- `Δ_n = ∑_L ε(L)`. -/
lemma delta_eq_sum (n : ℕ) :
    delta n = ∑ L : LatinSquare n, (squareSign L : ℤ) := by
  classical
  have hpart :
      (∑ L : LatinSquare n, (squareSign L : ℤ)) =
        (∑ L ∈ Finset.univ.filter (fun L : LatinSquare n => squareSign L = 1),
          (squareSign L : ℤ)) +
        (∑ L ∈ Finset.univ.filter (fun L : LatinSquare n => squareSign L ≠ 1),
          (squareSign L : ℤ)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have h1 :
      (∑ L ∈ Finset.univ.filter (fun L : LatinSquare n => squareSign L = 1),
        (squareSign L : ℤ)) = (evenCount n : ℤ) := by
    rw [evenCount]
    calc ∑ L ∈ Finset.univ.filter (fun L : LatinSquare n => squareSign L = 1), (squareSign L : ℤ)
        = ∑ _L ∈ Finset.univ.filter (fun L : LatinSquare n => squareSign L = 1), (1 : ℤ) := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [(Finset.mem_filter.mp hL).2]; rfl
      _ = ((Finset.univ.filter (fun L : LatinSquare n => squareSign L = 1)).card : ℤ) := by
          simp
  have hfilter :
      Finset.univ.filter (fun L : LatinSquare n => squareSign L ≠ 1) =
        Finset.univ.filter (fun L : LatinSquare n => squareSign L = -1) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (squareSign L) with h | h <;> simp [h]
  have h2 :
      (∑ L ∈ Finset.univ.filter (fun L : LatinSquare n => squareSign L ≠ 1),
        (squareSign L : ℤ)) = -(oddCount n : ℤ) := by
    rw [hfilter, oddCount]
    calc ∑ L ∈ Finset.univ.filter (fun L : LatinSquare n => squareSign L = -1), (squareSign L : ℤ)
        = ∑ _L ∈ Finset.univ.filter (fun L : LatinSquare n => squareSign L = -1), (-1 : ℤ) := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [(Finset.mem_filter.mp hL).2]; rfl
      _ = -((Finset.univ.filter (fun L : LatinSquare n => squareSign L = -1)).card : ℤ) := by
          simp
  rw [hpart, h1, h2, delta, sub_eq_add_neg]

/-- Row permutation of `σ • L` at `σ.1 r`. -/
lemma rowPerm_smul {n : ℕ} (σ : Isotopy n) (L : LatinSquare n) (r : Fin n) :
    rowPerm (σ • L) (σ.1 r) = σ.2.2 * rowPerm L r * σ.2.1⁻¹ := by
  apply Equiv.ext
  intro c
  change σ.2.2 (L.entry (σ.1.symm (σ.1 r)) (σ.2.1.symm c)) =
    σ.2.2 (L.entry r (σ.2.1.symm c))
  rw [σ.1.symm_apply_apply]

/-- Column permutation of `σ • L` at `σ.2.1 c`. -/
lemma colPerm_smul {n : ℕ} (σ : Isotopy n) (L : LatinSquare n) (c : Fin n) :
    colPerm (σ • L) (σ.2.1 c) = σ.2.2 * colPerm L c * σ.1⁻¹ := by
  apply Equiv.ext
  intro r
  change σ.2.2 (L.entry (σ.1.symm r) (σ.2.1.symm (σ.2.1 c))) =
    σ.2.2 (L.entry (σ.1.symm r) c)
  rw [σ.2.1.symm_apply_apply]

/-- Proof of Section 2 (Isotopy invariance). -/
theorem eq_isotopy_proved (n : ℕ) (σ : Isotopy n) (L : LatinSquare n) :
    rowSign (σ • L) =
      rowSign L * (Equiv.Perm.sign σ.2.1 * Equiv.Perm.sign σ.2.2) ^ n ∧
    colSign (σ • L) =
      colSign L * (Equiv.Perm.sign σ.1 * Equiv.Perm.sign σ.2.2) ^ n ∧
    (Even n → squareSign (σ • L) = squareSign L) := by
  have hrow : rowSign (σ • L) =
      rowSign L * (Equiv.Perm.sign σ.2.1 * Equiv.Perm.sign σ.2.2) ^ n := by
    unfold rowSign
    rw [← Equiv.prod_comp σ.1 (fun r => Equiv.Perm.sign (rowPerm (σ • L) r))]
    simp_rw [rowPerm_smul, map_mul, map_inv, Int.units_inv_eq_self]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_pow]
    ac_rfl
  have hcol : colSign (σ • L) =
      colSign L * (Equiv.Perm.sign σ.1 * Equiv.Perm.sign σ.2.2) ^ n := by
    unfold colSign
    rw [← Equiv.prod_comp σ.2.1 (fun c => Equiv.Perm.sign (colPerm (σ • L) c))]
    simp_rw [colPerm_smul, map_mul, map_inv, Int.units_inv_eq_self]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_pow]
    ac_rfl
  refine ⟨hrow, hcol, ?_⟩
  intro heven
  unfold squareSign
  rw [hrow, hcol]
  rcases heven with ⟨k, rfl⟩
  have hsq : ∀ u : ℤˣ, u ^ (k + k) = 1 := fun u => by
    rw [← two_mul, pow_mul]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [hsq, hsq, mul_one, mul_one]

/-- Proof of Section 1 (odd orders `n > 1`): `L^e_n = L^o_n` and `Δ_n = 0`. -/
theorem odd_order_delta_zero_proved (n : ℕ) (hodd : Odd n) (hn : 1 < n) :
    evenCount n = oddCount n ∧ delta n = 0 := by
  classical
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, hn⟩
  have hne : r0 ≠ r1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let τ : Equiv.Perm (Fin n) := Equiv.swap r0 r1
  let σ : Isotopy n := (τ, 1, 1)
  have hsign : ∀ L : LatinSquare n, squareSign (σ • L) = -squareSign L := by
    intro L
    have hiso := eq_isotopy_proved n σ L
    unfold squareSign
    rw [hiso.1, hiso.2.1]
    simp only [σ, τ, map_one, one_pow, mul_one, Equiv.Perm.sign_swap hne]
    rcases hodd with ⟨k, rfl⟩
    have hneg : (-1 : ℤˣ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hneg]
    simp [mul_assoc]
  have heq : evenCount n = oddCount n := by
    unfold evenCount oddCount
    refine Finset.card_bij (fun L _ => σ • L) ?_ ?_ ?_
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
      rw [hsign, hL]
    · intro L₁ _ L₂ _ h
      have h1 := congrArg (σ⁻¹ • ·) h
      simpa [inv_smul_smul] using h1
    · intro L hL
      refine ⟨σ⁻¹ • L, ?_, smul_inv_smul σ L⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
      have := hsign (σ⁻¹ • L)
      rw [smul_inv_smul, hL] at this
      exact neg_inj.mp this.symm
  refine ⟨heq, ?_⟩
  rw [delta, heq, sub_self]

/-- Sign of a fiberwise permutation `(a, b) ↦ (a, f a b)` on `α × β`. -/
lemma sign_fiberwise {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → Equiv.Perm β) :
    Equiv.Perm.sign
      ({ toFun := fun p : α × β => (p.1, f p.1 p.2)
         invFun := fun p : α × β => (p.1, (f p.1).symm p.2)
         left_inv := fun p => by ext <;> simp
         right_inv := fun p => by ext <;> simp } : Equiv.Perm (α × β)) =
    ∏ a : α, Equiv.Perm.sign (f a) := by
  let single : α → Equiv.Perm β → Equiv.Perm (α × β) := fun a g =>
    { toFun := fun p => (p.1, if p.1 = a then g p.2 else p.2)
      invFun := fun p => (p.1, if p.1 = a then g.symm p.2 else p.2)
      left_inv := fun p => by
        apply Prod.ext
        · rfl
        · dsimp; split_ifs <;> simp
      right_inv := fun p => by
        apply Prod.ext
        · rfl
        · dsimp; split_ifs <;> simp }
  let fiberOn : Finset α → Equiv.Perm (α × β) := fun s =>
    { toFun := fun p => (p.1, if p.1 ∈ s then f p.1 p.2 else p.2)
      invFun := fun p => (p.1, if p.1 ∈ s then (f p.1).symm p.2 else p.2)
      left_inv := fun p => by
        apply Prod.ext
        · rfl
        · dsimp; split_ifs <;> simp
      right_inv := fun p => by
        apply Prod.ext
        · rfl
        · dsimp; split_ifs <;> simp }
  have hsign_single : ∀ a g, Equiv.Perm.sign (single a g) = Equiv.Perm.sign g := by
    intro a g
    let emb : β ↪ α × β := ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩
    let e : β ≃ Set.range emb := Equiv.ofInjective emb emb.injective
    have heq : single a g = g.extendDomain e := by
      apply Equiv.ext
      rintro ⟨a', b'⟩
      by_cases h : a' = a
      · subst h
        have h1 : g.extendDomain e (a', b') = (e (g b')).1 :=
          Equiv.Perm.extendDomain_apply_image g e b'
        rw [h1]
        simp [single, e, emb]
        rfl
      · have hmem : (a', b') ∉ Set.range emb := by
          rintro ⟨b, hb⟩; exact h (Prod.mk.inj hb).1.symm
        rw [Equiv.Perm.extendDomain_apply_not_subtype g e hmem]
        change (a', if a' = a then g b' else b') = (a', b')
        simp [h]
    rw [heq, Equiv.Perm.sign_extendDomain]
  have hsub : ∀ s : Finset α, Equiv.Perm.sign (fiberOn s) = ∏ a ∈ s, Equiv.Perm.sign (f a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : fiberOn ∅ = 1 := by
        apply Equiv.ext; intro p; apply Prod.ext <;> simp [fiberOn]
      rw [h1, map_one, Finset.prod_empty]
    | @insert a s ha ih =>
      have hmul : fiberOn (insert a s) = single a (f a) * fiberOn s := by
        apply Equiv.ext
        intro p
        apply Prod.ext
        · rfl
        · change (if p.1 ∈ insert a s then f p.1 p.2 else p.2) =
            (if p.1 = a then f a (if p.1 ∈ s then f p.1 p.2 else p.2)
             else if p.1 ∈ s then f p.1 p.2 else p.2)
          by_cases hpa : p.1 = a
          · subst hpa; simp [ha]
          · simp [hpa]
      rw [hmul, map_mul, hsign_single, ih, Finset.prod_insert ha]
  have huniv :
      ({ toFun := fun p : α × β => (p.1, f p.1 p.2)
         invFun := fun p : α × β => (p.1, (f p.1).symm p.2)
         left_inv := fun p => by ext <;> simp
         right_inv := fun p => by ext <;> simp } : Equiv.Perm (α × β)) = fiberOn Finset.univ := by
    apply Equiv.ext; intro p; apply Prod.ext <;> simp [fiberOn]
  rw [huniv]
  exact hsub Finset.univ

/-- Sign of the coordinate swap `(r, s) ↦ (s, r)` on `Fin n × Fin n` is `(-1)^(n(n-1)/2)`. -/
lemma sign_prod_swap (n : ℕ) :
    Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  have hcard : pairs.card = n * (n - 1) / 2 := by
    have h1 : pairs.card = n.choose 2 := by
      have hbi : pairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
        · intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
          have h1mem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by
            rw [← heq]; simp
          have h2mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by
            rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
          rcases h1mem with ha | ha <;> rcases h2mem with hb | hb
          · exfalso; exact ne_of_lt h1 (ha.trans hb.symm)
          · exact Prod.ext ha hb
          · exfalso; rw [ha, hb] at h1; exact not_lt_of_gt h2 h1
          · exfalso; exact ne_of_lt h1 (ha.trans hb.symm)
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
      rw [hbi, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [h1, Nat.choose_two_right]
  let swapOn : Finset (Fin n × Fin n) → Equiv.Perm (Fin n × Fin n) := fun s =>
    { toFun := fun x => if x ∈ s ∨ (x.2, x.1) ∈ s then (x.2, x.1) else x
      invFun := fun x => if x ∈ s ∨ (x.2, x.1) ∈ s then (x.2, x.1) else x
      left_inv := fun x => by dsimp; split_ifs with h1 h2 <;> simp_all [or_comm]
      right_inv := fun x => by dsimp; split_ifs with h1 h2 <;> simp_all [or_comm] }
  have hsub : ∀ s : Finset (Fin n × Fin n), s ⊆ pairs →
      Equiv.Perm.sign (swapOn s) = (-1 : ℤˣ) ^ s.card := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      have h1 : swapOn ∅ = 1 := by apply Equiv.ext; intro x; simp [swapOn]
      rw [h1, map_one, Finset.card_empty, pow_zero]
    | @insert p s hp ih =>
      have hs' : s ⊆ pairs := fun x hx => hs (Finset.mem_insert_of_mem hx)
      have hp_mem : p ∈ pairs := hs (Finset.mem_insert_self p s)
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp_mem).2
      have hp_ne : p ≠ (p.2, p.1) := fun h => ne_of_lt hp_lt (Prod.mk.inj h).1
      have hmul : swapOn (insert p s) = Equiv.swap p (p.2, p.1) * swapOn s := by
        apply Equiv.ext
        intro x
        change (if x ∈ insert p s ∨ (x.2, x.1) ∈ insert p s then (x.2, x.1) else x) =
          Equiv.swap p (p.2, p.1) (if x ∈ s ∨ (x.2, x.1) ∈ s then (x.2, x.1) else x)
        by_cases hxp : x = p
        · subst hxp
          have hnot : ¬ (x ∈ s ∨ (x.2, x.1) ∈ s) := by
            rintro (h | h)
            · exact hp h
            · have := (Finset.mem_filter.mp (hs' h)).2
              exact not_lt_of_gt hp_lt this
          simp [hnot]
        · by_cases hxp' : (x.2, x.1) = p
          · have hxeq : x = (p.2, p.1) := by cases hxp'; rfl
            subst hxeq
            have hnot : ¬ ((p.2, p.1) ∈ s ∨ (p.1, p.2) ∈ s) := by
              rintro (h | h)
              · have := (Finset.mem_filter.mp (hs' h)).2
                exact not_lt_of_gt hp_lt this
              · exact hp h
            simp [hnot]
          · have hne2 : x ≠ (p.2, p.1) := fun h => hxp' (by rw [h])
            by_cases hxs : x ∈ s ∨ (x.2, x.1) ∈ s
            · have hne3 : (x.2, x.1) ≠ (p.2, p.1) :=
                fun h => hxp (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
              have hmem : x ∈ insert p s ∨ (x.2, x.1) ∈ insert p s :=
                hxs.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
              rw [if_pos hmem, if_pos hxs, Equiv.swap_apply_of_ne_of_ne hxp' hne3]
            · have hnot : ¬ (x ∈ insert p s ∨ (x.2, x.1) ∈ insert p s) := by
                rintro (h | h) <;> simp only [Finset.mem_insert] at h
                · rcases h with rfl | h
                  · exact hxp rfl
                  · exact hxs (Or.inl h)
                · rcases h with h | h
                  · exact hxp' h
                  · exact hxs (Or.inr h)
              rw [if_neg hnot, if_neg hxs, Equiv.swap_apply_of_ne_of_ne hxp hne2]
      rw [hmul, map_mul, Equiv.Perm.sign_swap hp_ne, ih hs', Finset.card_insert_of_notMem hp,
        pow_succ, mul_comm]
  have heq : Equiv.prodComm (Fin n) (Fin n) = swapOn pairs := by
    apply Equiv.ext
    intro x
    change (x.2, x.1) = if x ∈ pairs ∨ (x.2, x.1) ∈ pairs then (x.2, x.1) else x
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · have hm : x ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      simp [hm]
    · have hnot : ¬ (x ∈ pairs ∨ (x.2, x.1) ∈ pairs) := by
        rintro (hm | hm) <;> simp [pairs, h] at hm
      rw [if_neg hnot]
      exact Prod.ext h.symm h
    · have hm : (x.2, x.1) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      simp [hm]
  rw [heq, hsub pairs (Finset.Subset.refl _), hcard]

/-- Proof of Section 2 (Janssen's identity). -/
theorem eq_janssen_proved (n : ℕ) (L : LatinSquare n) :
    rowSign L * colSign L * symSign L = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
  let P_row : Equiv.Perm (Fin n × Fin n) :=
    { toFun := fun p => (p.1, rowPerm L p.1 p.2)
      invFun := fun p => (p.1, (rowPerm L p.1).symm p.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  let Q_col : Equiv.Perm (Fin n × Fin n) :=
    { toFun := fun p => (p.1, colPerm L p.1 p.2)
      invFun := fun p => (p.1, (colPerm L p.1).symm p.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  let P_col : Equiv.Perm (Fin n × Fin n) :=
    (Equiv.prodComm (Fin n) (Fin n)).trans (Q_col.trans (Equiv.prodComm (Fin n) (Fin n)))
  let Q_sym : Equiv.Perm (Fin n × Fin n) :=
    { toFun := fun p => (p.1, symPerm L p.1 p.2)
      invFun := fun p => (p.1, (symPerm L p.1).symm p.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  have hcomp : P_col * P_row⁻¹ = Q_sym * Equiv.prodComm (Fin n) (Fin n) := by
    apply Equiv.ext
    rintro ⟨r, s⟩
    apply Prod.ext
    · change L.entry r ((rowPerm L r).symm s) = s
      exact (rowPerm L r).apply_symm_apply s
    · rfl
  have h1 : Equiv.Perm.sign P_row = rowSign L := sign_fiberwise (rowPerm L)
  have h2 : Equiv.Perm.sign P_col = colSign L := by
    have hconj : P_col = Equiv.prodComm (Fin n) (Fin n) * Q_col * (Equiv.prodComm (Fin n) (Fin n))⁻¹ := by
      apply Equiv.ext; rintro ⟨r, c⟩; rfl
    rw [hconj, map_mul, map_mul, map_inv, Int.units_inv_eq_self]
    have hsq : Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) *
        Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n))) with h | h <;>
        simp [h]
    calc Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) * Equiv.Perm.sign Q_col *
            Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n))
        = Equiv.Perm.sign Q_col *
            (Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) *
              Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n))) := by ac_rfl
      _ = Equiv.Perm.sign Q_col := by rw [hsq, mul_one]
      _ = colSign L := sign_fiberwise (colPerm L)
  have h3 : Equiv.Perm.sign Q_sym = symSign L := sign_fiberwise (symPerm L)
  have h4 := congrArg Equiv.Perm.sign hcomp
  rw [map_mul, map_inv, Int.units_inv_eq_self, map_mul, h1, h2, h3, sign_prod_swap] at h4
  have hsym_sq : symSign L * symSign L = 1 := by
    rcases Int.units_eq_one_or (symSign L) with h | h <;> simp [h]
  calc rowSign L * colSign L * symSign L
      = (colSign L * rowSign L) * symSign L := by ac_rfl
    _ = (symSign L * (-1 : ℤˣ) ^ (n * (n - 1) / 2)) * symSign L := by rw [h4]
    _ = (symSign L * symSign L) * (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by ac_rfl
    _ = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by rw [hsym_sq, one_mul]

/-- Proof of Section 2 (Normalization): for even `n`, `Δ_n = n! (n - 1)! D_n`. -/
theorem eq_normal_proved (n : ℕ) (heven : Even n) :
    delta n = ((n.factorial * (n - 1).factorial : ℕ) : ℤ) * reducedDelta n := by
  classical
  cases n with
  | zero =>
    rw [delta_eq_sum, reducedDelta]
    have hred : Finset.univ.filter (fun L : LatinSquare 0 => IsReduced L) = Finset.univ := by
      ext L; simp [IsReduced]
    rw [hred]
    simp
  | succ m =>
    have hpos : 0 < m + 1 := Nat.succ_pos m
    let z : Fin (m + 1) := ⟨0, hpos⟩
    let Fix0 := { τ : Equiv.Perm (Fin (m + 1)) // τ z = z }
    let RedSq := { R : LatinSquare (m + 1) // IsReduced R }
    let toL : Fix0 × Equiv.Perm (Fin (m + 1)) × RedSq → LatinSquare (m + 1) :=
      fun ⟨τ, σ₃, R⟩ => ((τ.1, (1 : Equiv.Perm (Fin (m + 1))), σ₃) : Isotopy (m + 1)) • R.1
    have hbij : Function.Bijective toL := by
      refine ⟨?_, ?_⟩
      · rintro ⟨τ₁, σ₁, R₁⟩ ⟨τ₂, σ₂, R₂⟩ h
        have hrow0 : σ₁ = σ₂ := by
          apply Equiv.ext
          intro c
          have hc := congrArg (fun L : LatinSquare (m + 1) => L.entry z c) h
          have hτ1 : τ₁.1.symm z = z := by
            apply τ₁.1.injective; rw [τ₁.1.apply_symm_apply, τ₁.2]
          have hτ2 : τ₂.1.symm z = z := by
            apply τ₂.1.injective; rw [τ₂.1.apply_symm_apply, τ₂.2]
          change σ₁ (R₁.1.entry (τ₁.1.symm z) c) = σ₂ (R₂.1.entry (τ₂.1.symm z) c) at hc
          rw [hτ1, hτ2, (R₁.2 hpos).1 c, (R₂.2 hpos).1 c] at hc
          exact hc
        subst hrow0
        have hcol0 : τ₁ = τ₂ := by
          apply Subtype.ext
          apply Equiv.symm_bijective.injective
          apply Equiv.ext
          intro r
          have hr := congrArg (fun L : LatinSquare (m + 1) => L.entry r z) h
          change σ₁ (R₁.1.entry (τ₁.1.symm r) z) = σ₁ (R₂.1.entry (τ₂.1.symm r) z) at hr
          have hr' := σ₁.injective hr
          rw [(R₁.2 hpos).2 _, (R₂.2 hpos).2 _] at hr'
          exact hr'
        subst hcol0
        have hR : R₁ = R₂ := by
          apply Subtype.ext
          have hsmul : ((τ₁.1, 1, σ₁) : Isotopy (m + 1)) • R₁.1 =
              ((τ₁.1, 1, σ₁) : Isotopy (m + 1)) • R₂.1 := h
          have hinv := congrArg (((τ₁.1, 1, σ₁) : Isotopy (m + 1))⁻¹ • ·) hsmul
          simpa [inv_smul_smul] using hinv
        subst hR
        rfl
      · intro L
        let σ₃ : Equiv.Perm (Fin (m + 1)) := rowPerm L z
        let τ_inv : Equiv.Perm (Fin (m + 1)) := (colPerm L z).trans σ₃.symm
        have hτ0 : τ_inv z = z := by
          show σ₃.symm (L.entry z z) = z
          exact (rowPerm L z).symm_apply_apply z
        let τ : Fix0 := ⟨τ_inv.symm, by
          apply τ_inv.injective; rw [τ_inv.apply_symm_apply, hτ0]⟩
        let R_raw : LatinSquare (m + 1) := ((τ.1, 1, σ₃) : Isotopy (m + 1))⁻¹ • L
        have hR : IsReduced R_raw := by
          intro _
          refine ⟨fun c => ?_, fun r => ?_⟩
          · change σ₃.symm (L.entry (τ.1 z) c) = c
            rw [τ.2]
            exact (rowPerm L z).symm_apply_apply c
          · show σ₃.symm (L.entry (τ.1 r) z) = r
            show τ_inv (τ_inv.symm r) = r
            exact τ_inv.apply_symm_apply r
        refine ⟨(τ, σ₃, ⟨R_raw, hR⟩), ?_⟩
        show ((τ.1, 1, σ₃) : Isotopy (m + 1)) • (((τ.1, 1, σ₃) : Isotopy (m + 1))⁻¹ • L) = L
        exact smul_inv_smul _ L
    have hcard_fix0 : Fintype.card Fix0 = m.factorial := by
      let e : Fix0 ≃ Equiv.Perm (Fin m) :=
        { toFun := fun τ =>
            { toFun := fun i => (τ.1 i.succ).pred (by
                intro h
                have : τ.1 i.succ = τ.1 z := h.trans τ.2.symm
                exact Fin.succ_ne_zero i (τ.1.injective this))
              invFun := fun i => (τ.1.symm i.succ).pred (by
                intro h
                have hτz : τ.1.symm z = z := by
                  apply τ.1.injective; rw [τ.1.apply_symm_apply, τ.2]
                have : τ.1.symm i.succ = τ.1.symm z := h.trans hτz.symm
                exact Fin.succ_ne_zero i (τ.1.symm.injective this))
              left_inv := fun i => by simp
              right_inv := fun i => by simp }
          invFun := fun g =>
            ⟨{ toFun := fun i => Fin.cases z (fun j => (g j).succ) i
               invFun := fun i => Fin.cases z (fun j => (g.symm j).succ) i
               left_inv := fun i => by
                 refine Fin.cases ?_ ?_ i
                 · rfl
                 · intro j; simp
               right_inv := fun i => by
                 refine Fin.cases ?_ ?_ i
                 · rfl
                 · intro j; simp }, rfl⟩
          left_inv := fun τ => by
            apply Subtype.ext
            apply Equiv.ext
            intro i
            refine Fin.cases ?_ ?_ i
            · exact τ.2.symm
            · intro j; simp
          right_inv := fun g => by
            apply Equiv.ext
            intro i; simp }
      rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
    rw [delta_eq_sum]
    rw [← Equiv.sum_comp (Equiv.ofBijective toL hbij)]
    have hsign_eq : ∀ x : Fix0 × Equiv.Perm (Fin (m + 1)) × RedSq,
        (squareSign (toL x) : ℤ) = (squareSign x.2.2.1 : ℤ) := by
      rintro ⟨τ, σ₃, R⟩
      exact congrArg Units.val ((eq_isotopy_proved (m + 1) (τ.1, 1, σ₃) R.1).2.2 heven)
    simp_rw [Equiv.ofBijective_apply, hsign_eq]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, hcard_fix0,
      Fintype.card_perm, Fintype.card_fin]
    have hred_sum :
        (∑ R : RedSq, (squareSign R.1 : ℤ)) = reducedDelta (m + 1) := by
      unfold reducedDelta
      let s : Finset (LatinSquare (m + 1)) := Finset.univ.filter (fun L => IsReduced L)
      change (∑ R : RedSq, (squareSign R.1 : ℤ)) = ∑ L ∈ s, (squareSign L : ℤ)
      rw [← Finset.sum_coe_sort s]
      let eR : RedSq ≃ { L : LatinSquare (m + 1) // L ∈ s } :=
        Equiv.subtypeEquivRight (fun L => by simp [s])
      exact Fintype.sum_equiv eR (fun R => (squareSign R.1 : ℤ))
        (fun R => (squareSign R.1 : ℤ)) (fun _ => rfl)
    rw [hred_sum]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast
    ring

/-- Proof of Section 2 (Reduced formula for `c_n`). -/
theorem eq_cn_reduced_proved (n : ℕ) (heven : Even n) (hn : 0 < n) :
    cVal n = (n.factorial * n) / Nat.gcd (reducedDelta n).natAbs (n.factorial * n) ∧
    ∀ q : ℕ, q.Prime → (¬ (q ∣ cVal n) ↔ (naturalModulus q n : ℤ) ∣ reducedDelta n) := by
  have hnorm := eq_normal_proved n heven
  have hfact_eq : n.factorial ^ 3 = (n.factorial * (n - 1).factorial) * (n.factorial * n) := by
    have h1 : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (ne_of_gt hn)).symm
    calc n.factorial ^ 3 = n.factorial * n.factorial * n.factorial := by ring
      _ = n.factorial * (n * (n - 1).factorial) * n.factorial := by rw [← h1]
      _ = (n.factorial * (n - 1).factorial) * (n.factorial * n) := by ring
  have hpos_k : 0 < n.factorial * (n - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos (n - 1))
  have habs : (delta n).natAbs = (n.factorial * (n - 1).factorial) * (reducedDelta n).natAbs := by
    rw [hnorm, Int.natAbs_mul, Int.natAbs_natCast]
  have hcn : cVal n = (n.factorial * n) / Nat.gcd (reducedDelta n).natAbs (n.factorial * n) := by
    unfold cVal
    rw [habs, hfact_eq, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hpos_k]
  refine ⟨hcn, ?_⟩
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  have hM_pos : 0 < n.factorial * n := Nat.mul_pos (Nat.factorial_pos n) hn
  have hg_dvd : Nat.gcd (reducedDelta n).natAbs (n.factorial * n) ∣ n.factorial * n :=
    Nat.gcd_dvd_right _ _
  have hval_M : multiplicity q (n.factorial * n) = multiplicity q n.factorial + multiplicity q n :=
    padicValNat.mul (Nat.factorial_ne_zero n) (ne_of_gt hn)
  have hcn_pos : 0 < cVal n := by
    rw [hcn]
    exact Nat.div_pos (Nat.le_of_dvd hM_pos hg_dvd)
      (Nat.pos_of_dvd_of_pos hg_dvd hM_pos)
  have hmul : cVal n * Nat.gcd (reducedDelta n).natAbs (n.factorial * n) = n.factorial * n := by
    rw [hcn, Nat.div_mul_cancel hg_dvd]
  have hval_mul : multiplicity q (cVal n) +
      multiplicity q (Nat.gcd (reducedDelta n).natAbs (n.factorial * n)) =
      multiplicity q n.factorial + multiplicity q n := by
    rw [← hval_M, ← padicValNat.mul (ne_of_gt hcn_pos)
      (ne_of_gt (Nat.pos_of_dvd_of_pos hg_dvd hM_pos)), hmul]
  have hnot_dvd_iff : ¬ (q ∣ cVal n) ↔ multiplicity q (cVal n) = 0 := by
    constructor
    · intro hnd
      exact padicValNat.eq_zero_of_not_dvd hnd
    · intro hz hd
      have h1 : 1 ≤ multiplicity q (cVal n) :=
        one_le_padicValNat_of_dvd (ne_of_gt hcn_pos) hd
      omega
  rw [hnot_dvd_iff]
  have hM_dvd_iff : (naturalModulus q n : ℤ) ∣ reducedDelta n ↔
      q ^ (multiplicity q n.factorial + multiplicity q n) ∣ (reducedDelta n).natAbs := by
    unfold naturalModulus
    exact Int.natCast_dvd
  rw [hM_dvd_iff]
  have hpow_dvd_M : q ^ (multiplicity q n.factorial + multiplicity q n) ∣ n.factorial * n := by
    rw [← hval_M]
    exact crowdsharp_pow_multiplicity_dvd
  constructor
  · intro hz
    have hv_gcd : multiplicity q (Nat.gcd (reducedDelta n).natAbs (n.factorial * n)) =
        multiplicity q n.factorial + multiplicity q n := by omega
    calc q ^ (multiplicity q n.factorial + multiplicity q n)
        = q ^ multiplicity q (Nat.gcd (reducedDelta n).natAbs (n.factorial * n)) := by rw [hv_gcd]
      _ ∣ Nat.gcd (reducedDelta n).natAbs (n.factorial * n) := crowdsharp_pow_multiplicity_dvd
      _ ∣ (reducedDelta n).natAbs := Nat.gcd_dvd_left _ _
  · intro hd
    have hd_gcd : q ^ (multiplicity q n.factorial + multiplicity q n) ∣
        Nat.gcd (reducedDelta n).natAbs (n.factorial * n) :=
      Nat.dvd_gcd hd hpow_dvd_M
    have hge : multiplicity q n.factorial + multiplicity q n ≤
        multiplicity q (Nat.gcd (reducedDelta n).natAbs (n.factorial * n)) := by
      exact (padicValNat_dvd_iff_le
        (ne_of_gt (Nat.pos_of_dvd_of_pos hg_dvd hM_pos))).mp hd_gcd
    omega

end AlonTarsi.Proofs

/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/





/-!
# Quadratic Valuation Bounds (Section 4)

Proves the pure arithmetic and valuation lemmas of Section 4:
- Valuation helper lemmas for `qVal : ℕ → ℤ → ℕ∞` (`qVal_zero`, `qVal_mul`, `natCast_le_qVal_iff_dvd`).
- Lower bounds on `f_q(n, N)` and the sum `Q = ∑_{N=2}^{n-1} f_q(n, N)`.
- Theorem 4.1 (`thm_4_1_quadratic_of`), Corollary 4.2 (`cor_4_2_floor_of`),
  the `n = 3q - 1` bound (`sec5_three_q_minus_one_of`), and exact DP evaluation
  of `f_2(n, N)` for `n = 2, 4, 6, 8, 10, 26`.
-/

namespace AlonTarsi.Proofs

open AlonTarsi

/-! ### `qVal` basic properties -/

lemma qVal_zero (q : ℕ) : qVal q 0 = ⊤ := if_pos rfl

lemma qVal_of_ne_zero (q : ℕ) {x : ℤ} (hx : x ≠ 0) :
    qVal q x = (padicValInt q x : ℕ∞) := if_neg hx

lemma natCast_le_qVal_iff_dvd {q : ℕ} (hq : q.Prime) (k : ℕ) (x : ℤ) :
    (k : ℕ∞) ≤ qVal q x ↔ ((q : ℤ) ^ k ∣ x) := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hx : x = 0
  · subst hx; simp [qVal_zero]
  · rw [qVal_of_ne_zero q hx, Nat.cast_le, padicValInt_dvd_iff]
    simp [hx]

lemma qVal_natCast {q n : ℕ} (hn : n ≠ 0) :
    qVal q (n : ℤ) = (multiplicity q n : ℕ∞) := by
  rw [qVal_of_ne_zero q (Nat.cast_ne_zero.mpr hn)]
  rfl

lemma qVal_mul {q : ℕ} (hq : q.Prime) (x y : ℤ) :
    qVal q (x * y) = qVal q x + qVal q y := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hx : x = 0
  · subst hx; simp [qVal_zero]
  · by_cases hy : y = 0
    · subst hy; simp [qVal_zero]
    · rw [qVal_of_ne_zero q (mul_ne_zero hx hy), qVal_of_ne_zero q hx, qVal_of_ne_zero q hy,
        padicValInt.mul hx hy, Nat.cast_add]

lemma qVal_neg (q : ℕ) (x : ℤ) : qVal q (-x) = qVal q x := by
  by_cases hx : x = 0
  · subst hx; simp [qVal_zero]
  · rw [qVal_of_ne_zero q (neg_ne_zero.mpr hx), qVal_of_ne_zero q hx]
    simp [padicValInt]

lemma qVal_neg_one_pow_mul {q : ℕ} (hq : q.Prime) (k : ℕ) (x : ℤ) :
    qVal q ((-1 : ℤ) ^ k * x) = qVal q x := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have : (-1 : ℤ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [this, one_mul]
  · have : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [this, neg_one_mul, qVal_neg]

lemma min_le_qVal_add {q : ℕ} (hq : q.Prime) (x y : ℤ) :
    min (qVal q x) (qVal q y) ≤ qVal q (x + y) := by
  by_cases hxy : x + y = 0
  · rw [hxy, qVal_zero]; exact le_top
  · by_cases hx : x = 0
    · subst hx; simp [qVal_zero]
    · by_cases hy : y = 0
      · subst hy; simp [qVal_zero]
      · rw [qVal_of_ne_zero q hx, qVal_of_ne_zero q hy]
        have hmin : min (padicValInt q x : ℕ∞) (padicValInt q y : ℕ∞) =
            ((min (padicValInt q x) (padicValInt q y) : ℕ) : ℕ∞) := by
          rcases le_total (padicValInt q x) (padicValInt q y) with h | h
          · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
          · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]
        rw [hmin, natCast_le_qVal_iff_dvd hq]
        have h1 : (q : ℤ) ^ min (padicValInt q x) (padicValInt q y) ∣ x :=
          (natCast_le_qVal_iff_dvd hq _ _).mp
            (by rw [qVal_of_ne_zero q hx, Nat.cast_le]; exact min_le_left _ _)
        have h2 : (q : ℤ) ^ min (padicValInt q x) (padicValInt q y) ∣ y :=
          (natCast_le_qVal_iff_dvd hq _ _).mp
            (by rw [qVal_of_ne_zero q hy, Nat.cast_le]; exact min_le_right _ _)
        exact dvd_add h1 h2

lemma iInf_le_qVal_sum {ι : Type*} {q : ℕ} (hq : q.Prime) (s : Finset ι) (f : ι → ℤ) :
    (⨅ i ∈ s, qVal q (f i)) ≤ qVal q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qVal_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iInf_insert]
    exact le_trans (min_le_min_left _ ih) (min_le_qVal_add hq _ _)

lemma padicValNat_finset_prod {ι : Type*} {q : ℕ} [Fact q.Prime] (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity q (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ### Elementary `fVal` bounds -/

lemma fVal_one {q n : ℕ} (hn : 0 < n) : fVal q n 1 = multiplicity q n.factorial := by
  unfold fVal
  have hset : { k : ℕ | ∃ m : Fin 1 → ℕ, (∀ i, 0 < m i) ∧ (∑ i, m i = n) ∧
      k = multiplicity q (∏ i, (m i).factorial) } = {multiplicity q n.factorial} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, _, hsum, rfl⟩
      simp only [Fin.sum_univ_one, Fin.prod_univ_one] at hsum ⊢
      rw [hsum]
    · rintro rfl
      exact ⟨fun _ => n, fun _ => hn, by simp, by simp⟩
  rw [hset, csInf_singleton]

lemma fVal_le_of_comp {q n N : ℕ} (m : Fin N → ℕ) (hpos : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = n) :
    fVal q n N ≤ multiplicity q (∏ i, (m i).factorial) :=
  Nat.sInf_le ⟨m, hpos, hsum, rfl⟩

lemma comp_set_nonempty {q n N : ℕ} (hN1 : 1 ≤ N) (hNn : N ≤ n) :
    { k : ℕ | ∃ m : Fin N → ℕ, (∀ i, 0 < m i) ∧ (∑ i, m i = n) ∧
      k = multiplicity q (∏ i, (m i).factorial) }.Nonempty := by
  let m : Fin N → ℕ := fun i => if i.val = 0 then n - N + 1 else 1
  refine ⟨multiplicity q (∏ i, (m i).factorial), m, ?_, ?_, rfl⟩
  · intro i; dsimp [m]; split_ifs <;> omega
  · have h0 : (⟨0, hN1⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hN1⟩ : Fin N), m i = N - 1 := by
      have h1 : ∀ i ∈ Finset.univ.erase (⟨0, hN1⟩ : Fin N), m i = 1 := by
        intro i hi
        have hv : i.val ≠ 0 := fun hv => (Finset.mem_erase.mp hi).1 (Fin.ext hv)
        simp [m, hv]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem h0,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hrest]
    simp only [m, ↓reduceIte]
    omega

lemma le_fVal_of_forall {q n N b : ℕ} (hN1 : 1 ≤ N) (hNn : N ≤ n)
    (h : ∀ m : Fin N → ℕ, (∀ i, 0 < m i) → (∑ i, m i = n) →
      b ≤ multiplicity q (∏ i, (m i).factorial)) :
    b ≤ fVal q n N := by
  obtain ⟨m, hpos, hsum, heq⟩ := Nat.sInf_mem (comp_set_nonempty (q := q) hN1 hNn)
  rw [fVal, heq]
  exact h m hpos hsum

/-- `v_q(m!) ≥ m / q` for every prime `q` and every `m : ℕ`. -/
lemma div_le_padicValNat_factorial {q : ℕ} (hq : q.Prime) (m : ℕ) :
    m / q ≤ multiplicity q m.factorial := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hm : m < q
  · rw [Nat.div_eq_of_lt hm]; exact Nat.zero_le _
  · have hlog : 1 ≤ Nat.log q m := Nat.le_log_of_pow_le hq.one_lt (by simpa using not_lt.mp hm)
    rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log q m))]
    have hmem : 1 ∈ Finset.Ico 1 (Nat.log q m + 1) :=
      Finset.mem_Ico.mpr ⟨le_refl 1, Nat.lt_succ_of_le hlog⟩
    calc m / q = m / q ^ 1 := by rw [pow_one]
      _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log q m + 1), m / q ^ i :=
        Finset.single_le_sum (f := fun i => m / q ^ i) (fun _ _ => Nat.zero_le _) hmem

/-- Core lower bound: `q * f_q(n, N) + N * (q - 1) ≥ n` for `1 ≤ N ≤ n`. -/
lemma linear_lower_bound_fVal {q n N : ℕ} (hq : q.Prime) (hN1 : 1 ≤ N) (hNn : N ≤ n) :
    n ≤ q * fVal q n N + N * (q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, _, hsum, heq⟩ := Nat.sInf_mem (comp_set_nonempty (q := q) hN1 hNn)
  rw [fVal, heq]
  have hprod : multiplicity q (∏ i : Fin N, (m i).factorial) =
      ∑ i : Fin N, multiplicity q (m i).factorial :=
    padicValNat_finset_prod Finset.univ (fun i => (m i).factorial)
      (fun i _ => Nat.factorial_ne_zero (m i))
  rw [hprod, Finset.mul_sum]
  have hterm : ∀ i : Fin N, m i ≤ q * multiplicity q (m i).factorial + (q - 1) := by
    intro i
    have hdiv := div_le_padicValNat_factorial hq (m i)
    have hmod : m i % q ≤ q - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt (m i) hq.pos)
    have heucl := Nat.div_add_mod (m i) q
    nlinarith
  calc n = ∑ i : Fin N, m i := hsum.symm
    _ ≤ ∑ i : Fin N, (q * multiplicity q (m i).factorial + (q - 1)) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin N, q * multiplicity q (m i).factorial) + N * (q - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- For `q = 2` and `1 ≤ N ≤ n`, `f_2(n, N) ≥ (n - N + 1) / 2` (i.e. `⌈(n - N)/2⌉`). -/
lemma fVal_two_ge {n N : ℕ} (hN1 : 1 ≤ N) (hNn : N ≤ n) :
    (n - N + 1) / 2 ≤ fVal 2 n N := by
  have h := linear_lower_bound_fVal Nat.prime_two hN1 hNn
  omega

/-- Exact identity `∑_{N=1}^{n-1} ⌈(n - N)/2⌉ = n^2 / 4` for even `n`. -/
lemma sum_ceil_half_eq_sq_div_four {n : ℕ} (heven : Even n) :
    (∑ N ∈ Finset.Icc 1 (n - 1), (n - N + 1) / 2) = n ^ 2 / 4 := by
  rcases heven with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum_shift :
        (∑ N ∈ Finset.Icc 1 (k + 1 + (k + 1) - 1), (k + 1 + (k + 1) - N + 1) / 2) =
        (∑ i ∈ Finset.Icc 1 (2 * k + 1), (i + 1) / 2) := by
      refine Finset.sum_bij (fun N _ => 2 * k + 2 - N) ?_ ?_ ?_ ?_
      · intro N hN; simp only [Finset.mem_Icc] at hN ⊢; omega
      · intro N₁ hN₁ N₂ hN₂ h; simp only [Finset.mem_Icc] at hN₁ hN₂; omega
      · intro i hi; refine ⟨2 * k + 2 - i, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at hi ⊢; omega)
      · intro N hN; simp only [Finset.mem_Icc] at hN; congr 1; omega
    have hsum_prev :
        (∑ N ∈ Finset.Icc 1 (k + k - 1), (k + k - N + 1) / 2) =
        (∑ i ∈ Finset.Icc 1 (2 * k - 1), (i + 1) / 2) := by
      refine Finset.sum_bij (fun N _ => 2 * k - N) ?_ ?_ ?_ ?_
      · intro N hN; simp only [Finset.mem_Icc] at hN ⊢; omega
      · intro N₁ hN₁ N₂ hN₂ h; simp only [Finset.mem_Icc] at hN₁ hN₂; omega
      · intro i hi; refine ⟨2 * k - i, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at hi ⊢; omega)
      · intro N hN; simp only [Finset.mem_Icc] at hN; congr 1; omega
    rw [hsum_prev] at ih
    rw [hsum_shift]
    cases k with
    | zero => decide
    | succ m =>
      have hsplit : Finset.Icc 1 (2 * (m + 1) + 1) =
          insert (2 * (m + 1) + 1) (insert (2 * (m + 1)) (Finset.Icc 1 (2 * (m + 1) - 1))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : (2 * (m + 1) + 1) ∉ insert (2 * (m + 1)) (Finset.Icc 1 (2 * (m + 1) - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : (2 * (m + 1)) ∉ Finset.Icc 1 (2 * (m + 1) - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
      have h1 : (2 * (m + 1) + 1 + 1) / 2 = m + 2 := by omega
      have h2 : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
      have h3 : (m + 1 + (m + 1)) ^ 2 / 4 = (m + 1) ^ 2 := by
        have : (m + 1 + (m + 1)) ^ 2 = 4 * (m + 1) ^ 2 := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      have h4 : (m + 1 + 1 + (m + 1 + 1)) ^ 2 / 4 = (m + 2) ^ 2 := by
        have : (m + 1 + 1 + (m + 1 + 1)) ^ 2 = 4 * (m + 2) ^ 2 := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [h1, h2, h3, h4]
      ring

/-- Triangular sum identity `∑_{N=2}^a (a - N + 1) = a (a - 1) / 2` for `a ≥ 2`. -/
lemma sum_Icc_sub_eq_triangular {a : ℕ} (ha : 2 ≤ a) :
    ∑ N ∈ Finset.Icc 2 a, (a - N + 1) = a * (a - 1) / 2 := by
  have h1 : ∑ N ∈ Finset.Icc 2 a, (a - N + 1) = ∑ i ∈ Finset.range (a - 1), (i + 1) := by
    refine Finset.sum_bij (fun N _ => a - N) ?_ ?_ ?_ ?_
    · intro N hN; simp only [Finset.mem_Icc, Finset.mem_range] at hN ⊢; omega
    · intro N₁ hN₁ N₂ hN₂ h; simp only [Finset.mem_Icc] at hN₁ hN₂; omega
    · intro i hi; refine ⟨a - i, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega)
    · intro _ _; rfl
  rw [h1]
  have h2 : ∑ i ∈ Finset.range (a - 1), (i + 1) =
      (∑ i ∈ Finset.range (a - 1), i) + (a - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [h2, Finset.sum_range_id]
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hA : (k + k - 1) * (k + k - 1 - 1) = 2 * ((2 * k - 1) * (k - 1)) := by
      have : k + k - 1 - 1 = 2 * (k - 1) := by omega
      have h1' : k + k - 1 = 2 * k - 1 := by omega
      rw [this, h1']; ring
    have hB : (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) := by
      have : k + k = 2 * k := by omega
      rw [this]; ring
    rw [hA, hB, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
    have hk1 : 1 ≤ k := by omega
    have h2k1 : 1 ≤ 2 * k := by omega
    have hsub1 : k + k - 1 = 2 * k - 1 := by omega
    rw [hsub1]
    zify [hk1, h2k1]; ring
  · have hA : (2 * k + 1 - 1) * (2 * k + 1 - 1 - 1) = 2 * (k * (2 * k - 1)) := by
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]; ring
    have hB : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]; ring
    rw [hA, hB, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
    have hk1 : 1 ≤ k := by omega
    have h2k1 : 1 ≤ 2 * k := by omega
    have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub1]
    zify [hk1, h2k1]; ring

/-- General quadratic lower bound on `Q = ∑_{N=2}^{n-1} f_q(n, N)`:
`Q ≥ a * (a - 1) / 2` where `a = n / q`, for every prime `q` and every `n : ℕ`. -/
lemma sum_fVal_tail_ge_triangular {q n : ℕ} (hq : q.Prime) :
    (n / q) * (n / q - 1) / 2 ≤ ∑ N ∈ Finset.Icc 2 (n - 1), fVal q n N := by
  set a := n / q
  by_cases ha : a ≤ 1
  · have : a * (a - 1) / 2 = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h | h <;> simp [h]
    rw [this]; exact Nat.zero_le _
  · have ha2 : 2 ≤ a := by omega
    have hqa : q * a ≤ n := Nat.mul_div_le n q
    have hq2 : 2 ≤ q := hq.two_le
    have h2a : 2 * a ≤ n := le_trans (Nat.mul_le_mul_right a hq2) hqa
    have hsub : Finset.Icc 2 a ⊆ Finset.Icc 2 (n - 1) := by
      intro N hN
      simp only [Finset.mem_Icc] at hN ⊢
      exact ⟨hN.1, by omega⟩
    have hterm : ∀ N ∈ Finset.Icc 2 a, a - N + 1 ≤ fVal q n N := by
      intro N hN
      simp only [Finset.mem_Icc] at hN
      have hNn : N ≤ n := by omega
      have hlin := linear_lower_bound_fVal hq (by omega : 1 ≤ N) hNn
      have hstrict : q * (a - N) < q * fVal q n N := by
        have h1 : N + N * (q - 1) = q * N := by zify [hq.one_le]; ring
        have h2 : q * (a - N) + q * N = q * a := by
          rw [← mul_add, Nat.sub_add_cancel hN.2]
        omega
      have hlt : a - N < fVal q n N := Nat.lt_of_mul_lt_mul_left hstrict
      omega
    calc a * (a - 1) / 2
        = ∑ N ∈ Finset.Icc 2 a, (a - N + 1) := (sum_Icc_sub_eq_triangular ha2).symm
      _ ≤ ∑ N ∈ Finset.Icc 2 a, fVal q n N := Finset.sum_le_sum hterm
      _ ≤ ∑ N ∈ Finset.Icc 2 (n - 1), fVal q n N :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- If `m < q`, then `v_q(m!) = 0`. -/
lemma padicValNat_factorial_eq_zero_of_lt {q m : ℕ} (hq : q.Prime) (hm : m < q) :
    multiplicity q m.factorial = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hlog : Nat.log q m < 1 := by
    rw [Nat.log_eq_zero_iff.mpr (Or.inl hm)]
    norm_num
  rw [padicValNat_factorial hlog]
  simp

/-- Legendre recursion `v_q(m!) = m / q + v_q((m / q)!)`. -/
lemma padicValNat_factorial_rec {q : ℕ} (hq : q.Prime) (m : ℕ) :
    multiplicity q m.factorial = m / q + multiplicity q (m / q).factorial := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hm : m < q
  · have hdiv0 : m / q = 0 := Nat.div_eq_of_lt hm
    have hz := padicValNat_factorial_eq_zero_of_lt hq hm
    simp [hdiv0, hz]
  · rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log q m)),
      padicValNat_factorial (Nat.lt_succ_self (Nat.log q (m / q)))]
    have hlog_eq : Nat.log q m = Nat.log q (m / q) + 1 := by
      rw [Nat.log_div_base]
      have : 1 ≤ Nat.log q m := Nat.le_log_of_pow_le hq.one_lt (by simpa using not_lt.mp hm)
      omega
    have hshift :
        Finset.Ico 1 (Nat.log q m + 1) =
        insert 1 ((Finset.Ico 1 (Nat.log q (m / q) + 1)).image (· + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro ⟨hx1, hxu⟩
        by_cases h1 : x = 1
        · exact Or.inl h1
        · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨y, ⟨hy1, hyu⟩, rfl⟩)
        · exact ⟨le_refl 1, by omega⟩
        · exact ⟨by omega, by omega⟩
    have hnot1 : 1 ∉ (Finset.Ico 1 (Nat.log q (m / q) + 1)).image (· + 1) := by
      simp only [Finset.mem_image, Finset.mem_Ico]; omega
    rw [hshift, Finset.sum_insert hnot1,
      Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h), pow_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ', Nat.div_div_eq_div_mul]

/-- Upper bound `v_q(m!) * (q - 1) ≤ m` (Legendre's formula). -/
lemma padicValNat_factorial_mul_le {q : ℕ} (hq : q.Prime) (m : ℕ) :
    (q - 1) * multiplicity q m.factorial ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < q
    · rw [padicValNat_factorial_eq_zero_of_lt hq hm, mul_zero]; exact Nat.zero_le _
    · have hm_pos : 0 < m := lt_of_lt_of_le hq.pos (not_lt.mp hm)
      have hih := ih (m / q) (Nat.div_lt_self hm_pos hq.one_lt)
      have hmul : q * (m / q) ≤ m := Nat.mul_div_le m q
      have hq1 : 1 ≤ q := hq.one_le
      have hsplit : (q - 1) * (m / q) + m / q = q * (m / q) := by zify [hq1]; ring
      rw [padicValNat_factorial_rec hq m, mul_add]
      omega

/-- Strict upper bound `v_q(m!) * (q - 1) < m` when `m ≥ 1`. -/
lemma padicValNat_factorial_mul_lt {q : ℕ} (hq : q.Prime) {m : ℕ} (hm : 1 ≤ m) :
    (q - 1) * multiplicity q m.factorial < m := by
  by_cases hlt : m < q
  · rw [padicValNat_factorial_eq_zero_of_lt hq hlt, mul_zero]; exact hm
  · have ha1 : 1 ≤ m / q := Nat.div_pos (not_lt.mp hlt) hq.pos
    have hlt_a := padicValNat_factorial_mul_lt hq ha1
    have hmul : q * (m / q) ≤ m := Nat.mul_div_le m q
    have hq1 : 1 ≤ q := hq.one_le
    have hsplit : (q - 1) * (m / q) + m / q = q * (m / q) := by zify [hq1]; ring
    rw [padicValNat_factorial_rec hq m, mul_add]
    omega
termination_by m
decreasing_by exact Nat.div_lt_self (by omega) hq.one_lt

/-- Core arithmetic inequality (4.1) for Theorem 4.1(c):
`Q = ∑_{N=2}^{n-1} f_q(n, N) ≥ v_q(n!) + v_q(n)` when (`q = 2, n ≥ 8`) or (`q` odd, `3q ≤ n`),
for even `n`. -/
lemma sum_fVal_tail_ge_natMod_exp {n q : ℕ} (heven : Even n) (hq : q.Prime)
    (hcase : (q = 2 ∧ 8 ≤ n) ∨ (q ≠ 2 ∧ 3 * q ≤ n)) :
    multiplicity q n.factorial + multiplicity q n ≤ ∑ N ∈ Finset.Icc 2 (n - 1), fVal q n N := by
  have : Fact q.Prime := ⟨hq⟩
  rcases hcase with ⟨rfl, hn8⟩ | ⟨hodd, h3q⟩
  · -- Case q = 2, n ≥ 8 even
    have hsum1 : ∑ N ∈ Finset.Icc 1 (n - 1), (n - N + 1) / 2 =
        n / 2 + ∑ N ∈ Finset.Icc 2 (n - 1), (n - N + 1) / 2 := by
      have hsplit : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      congr 1; omega
    have hQ : n ^ 2 / 4 - n / 2 ≤ ∑ N ∈ Finset.Icc 2 (n - 1), fVal 2 n N := by
      have htot := sum_ceil_half_eq_sq_div_four heven
      have hle : ∑ N ∈ Finset.Icc 2 (n - 1), (n - N + 1) / 2 ≤
          ∑ N ∈ Finset.Icc 2 (n - 1), fVal 2 n N :=
        Finset.sum_le_sum fun N hN => by
          simp only [Finset.mem_Icc] at hN
          exact fVal_two_ge (by omega) (by omega)
      omega
    have hvfact : multiplicity 2 n.factorial ≤ n - 1 := by
      have := padicValNat_factorial_mul_lt Nat.prime_two (by omega : 1 ≤ n)
      omega
    have hvn : multiplicity 2 n ≤ n / 2 := by
      have hpow : 2 ^ multiplicity 2 n ≤ n :=
        Nat.le_of_dvd (by omega) crowdsharp_pow_multiplicity_dvd
      by_cases h0 : multiplicity 2 n = 0
      · omega
      · have h2k' : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ 2 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            cases k with
            | zero => simp
            | succ m =>
              have := ih (by omega)
              rw [pow_succ]; omega
        have := h2k' (multiplicity 2 n) (by omega)
        omega
    rcases heven with ⟨k, rfl⟩
    have hsq : (k + k) ^ 2 / 4 = k ^ 2 := by
      have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    have hhalf : (k + k) / 2 = k := by omega
    rw [hsq] at hQ
    rw [hhalf] at hQ hvn
    have hk4 : 4 ≤ k := by omega
    have h4k : 4 * k ≤ k ^ 2 := by nlinarith
    omega
  · -- Case q odd prime, 3q ≤ n, n even
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    set a := n / q
    have ha3 : 3 ≤ a := Nat.le_div_iff_mul_le hq.pos |>.mpr (by linarith)
    have hQtri : a * (a - 1) / 2 ≤ ∑ N ∈ Finset.Icc 2 (n - 1), fVal q n N :=
      sum_fVal_tail_ge_triangular hq
    by_cases ha_lt : a < q
    · -- Subcase 1: a < q, so n < q^2, v_q(n!) = a, v_q(n) ≤ 1
      have hlt_sq : n < q ^ 2 := by
        have hmod : n % q < q := Nat.mod_lt n hq.pos
        have heucl : q * a + n % q = n := Nat.div_add_mod n q
        have h1 : q * a ≤ q * (q - 1) := Nat.mul_le_mul_left q (by omega)
        have h2 : q * (q - 1) + q = q ^ 2 := by zify [hq.one_le]; ring
        omega
      have hvfact : multiplicity q n.factorial = a := by
        rw [padicValNat_factorial (Nat.log_lt_of_lt_pow (by omega) hlt_sq)]
        have h1 : Finset.Ico 1 2 = {1} := by decide
        rw [h1, Finset.sum_singleton, pow_one]
      have hvn_le : multiplicity q n ≤ 1 := by
        by_contra h2
        have hge2 : 2 ≤ multiplicity q n := by omega
        have hd : q ^ 2 ∣ n := dvd_trans (pow_dvd_pow q hge2) crowdsharp_pow_multiplicity_dvd
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      by_cases ha4 : 4 ≤ a
      · have htri_ge : a + 1 ≤ a * (a - 1) / 2 := by
          have : 2 * (a + 1) ≤ a * (a - 1) := by
            zify [show 1 ≤ a by omega]; nlinarith
          omega
        omega
      · have ha_eq : a = 3 := by omega
        have hndvd : ¬ (q ∣ n) := by
          rintro ⟨m, hm⟩
          have hm3 : m = 3 := by
            have := congrArg (· / q) hm
            rw [Nat.mul_div_cancel_left m hq.pos] at this
            omega
          rw [hm3] at hm
          rcases hq.odd_of_ne_two hodd with ⟨r, rfl⟩
          rcases heven with ⟨s, hs⟩
          omega
        have hvn0 : multiplicity q n = 0 := padicValNat.eq_zero_of_not_dvd hndvd
        rw [hvfact, hvn0, ha_eq]
        rw [ha_eq] at hQtri
        omega
    · have ha_ge : q ≤ a := not_lt.mp ha_lt
      by_cases ha5 : 5 ≤ a
      · -- Subcase 2: a ≥ 5.
        have hvfact_rec : multiplicity q n.factorial = a + multiplicity q a.factorial :=
          padicValNat_factorial_rec hq n
        have hva_le : 2 * multiplicity q a.factorial ≤ a - 1 := by
          have h1 := padicValNat_factorial_mul_lt hq (by omega : 1 ≤ a)
          have h2 : 2 ≤ q - 1 := by omega
          have h3 : 2 * multiplicity q a.factorial ≤ (q - 1) * multiplicity q a.factorial :=
            Nat.mul_le_mul_right _ h2
          omega
        have hvn_pow : q ^ multiplicity q n ≤ n := Nat.le_of_dvd (by omega) crowdsharp_pow_multiplicity_dvd
        have hn_lt : n < (a + 1) * q := by
          have h1 : q * a + n % q = n := Nat.div_add_mod n q
          have h2 : n % q < q := Nat.mod_lt n hq.pos
          have h3 : (a + 1) * q = q * a + q := by ring
          omega
        set d := a * (a - 1) / 2 - a - (a - 1) / 2
        have h3pow : ∀ m : ℕ, 5 ≤ m → m < 3 ^ (m * (m - 1) / 2 - m - (m - 1) / 2) := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hm5 : m < 5
            · have hm_eq : m = 4 := by omega
              subst hm_eq; decide
            · have hih := ih (by omega)
              have hstep : m * (m - 1) / 2 - m - (m - 1) / 2 + 1 ≤
                  (m + 1) * m / 2 - (m + 1) - m / 2 := by
                have h1 : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
                  have hA : (m + 1) * m = m * (m - 1) + 2 * m := by
                    zify [show 1 ≤ m by omega]; ring
                  rw [hA, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
                have hm_ge : 2 * (m + (m - 1) / 2 + 1) ≤ m * (m - 1) := by
                  have hdiv : 2 * ((m - 1) / 2) ≤ m - 1 := Nat.mul_div_le (m - 1) 2
                  have hm5' : 5 ≤ m := by omega
                  have hquad : 2 * m + (m - 1) + 2 ≤ m * (m - 1) := by
                    zify [show 1 ≤ m by omega]; nlinarith
                  omega
                omega
              calc m + 1 < 3 * m := by omega
                _ < 3 * 3 ^ (m * (m - 1) / 2 - m - (m - 1) / 2) := by omega
                _ = 3 ^ (m * (m - 1) / 2 - m - (m - 1) / 2 + 1) := by rw [pow_succ']
                _ ≤ 3 ^ ((m + 1) * m / 2 - (m + 1) - m / 2) := Nat.pow_le_pow_right (by norm_num) hstep
        have ha_lt_3d : a < 3 ^ d := h3pow a ha5
        have hvn_le_d : multiplicity q n ≤ d := by
          by_contra hgt
          have hd1 : d + 1 ≤ multiplicity q n := by omega
          have hpow_ge : q ^ (d + 1) ≤ q ^ multiplicity q n := Nat.pow_le_pow_right hq.pos hd1
          have h3_le_q : 3 ^ d ≤ q ^ d := Nat.pow_le_pow_left hq3 d
          have hbig : (a + 1) * q ≤ q ^ (d + 1) := by
            rw [pow_succ]
            exact Nat.mul_le_mul_right q (by omega)
          omega
        have hsum_le : a + (a - 1) / 2 ≤ a * (a - 1) / 2 := by
          have hdiv : 2 * ((a - 1) / 2) ≤ a - 1 := Nat.mul_div_le (a - 1) 2
          have hquad : 2 * a + (a - 1) ≤ a * (a - 1) := by
            zify [show 1 ≤ a by omega]; nlinarith
          omega
        have htri_split : a + (a - 1) / 2 + d = a * (a - 1) / 2 := by omega
        omega
      · -- Subcase 3: q ≤ a ≤ 4, q ≥ 3 odd ⇒ q = 3, a ∈ {3, 4}, n ∈ {10, 12, 14}
        have hq_eq : q = 3 := by
          rcases hq.odd_of_ne_two hodd with ⟨r, hr⟩
          omega
        subst hq_eq
        have hn_cases : n = 10 ∨ n = 12 ∨ n = 14 := by
          have hdiv : 3 * a + n % 3 = n := Nat.div_add_mod n 3
          have hmod : n % 3 < 3 := Nat.mod_lt n (by norm_num)
          rcases heven with ⟨k, rfl⟩
          omega
        have hbound_N : ∀ m N, 10 ≤ m → 2 ≤ N → N ≤ m - 1 →
            (m - 2 * N + 2) / 3 ≤ fVal 3 m N := by
          intro m N hm hN2 hNm
          have hlin := linear_lower_bound_fVal (by decide : Nat.Prime 3) (by omega) (by omega : N ≤ m)
          omega
        rcases hn_cases with rfl | rfl | rfl
        · have hf2 : 2 ≤ fVal 3 10 2 := hbound_N 10 2 (by norm_num) (by norm_num) (by norm_num)
          have hf3 : 2 ≤ fVal 3 10 3 := hbound_N 10 3 (by norm_num) (by norm_num) (by norm_num)
          have hf4 : 1 ≤ fVal 3 10 4 := hbound_N 10 4 (by norm_num) (by norm_num) (by norm_num)
          have hsub : ({2, 3, 4} : Finset ℕ) ⊆ Finset.Icc 2 9 := by decide
          have hsum_ge : fVal 3 10 2 + fVal 3 10 3 + fVal 3 10 4 ≤
              ∑ N ∈ Finset.Icc 2 9, fVal 3 10 N := by
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fVal 3 10) (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h1
            omega
          have hv1 : multiplicity 3 (Nat.factorial 10) = 4 := by
            rw [padicValNat_factorial (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num : 10 < 3 ^ 3))]
            decide
          have hv2 : multiplicity 3 10 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
          show multiplicity 3 (Nat.factorial 10) + multiplicity 3 10 ≤ ∑ N ∈ Finset.Icc 2 9, fVal 3 10 N
          omega
        · have hf2 : 3 ≤ fVal 3 12 2 := hbound_N 12 2 (by norm_num) (by norm_num) (by norm_num)
          have hf3 : 2 ≤ fVal 3 12 3 := hbound_N 12 3 (by norm_num) (by norm_num) (by norm_num)
          have hf4 : 2 ≤ fVal 3 12 4 := hbound_N 12 4 (by norm_num) (by norm_num) (by norm_num)
          have hf5 : 1 ≤ fVal 3 12 5 := hbound_N 12 5 (by norm_num) (by norm_num) (by norm_num)
          have hsub : ({2, 3, 4, 5} : Finset ℕ) ⊆ Finset.Icc 2 11 := by decide
          have hsum_ge : fVal 3 12 2 + fVal 3 12 3 + fVal 3 12 4 + fVal 3 12 5 ≤
              ∑ N ∈ Finset.Icc 2 11, fVal 3 12 N := by
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fVal 3 12) (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_singleton] at h1
            omega
          have hv1 : multiplicity 3 (Nat.factorial 12) = 5 := by
            rw [padicValNat_factorial (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num : 12 < 3 ^ 3))]
            decide
          have hv2 : multiplicity 3 12 = 1 := by
            have h12 : (12 : ℕ) = 3 * 4 := by norm_num
            rw [h12, padicValNat.mul (by norm_num) (by norm_num), padicValNat.self (by norm_num),
              padicValNat.eq_zero_of_not_dvd (by decide)]
          show multiplicity 3 (Nat.factorial 12) + multiplicity 3 12 ≤ ∑ N ∈ Finset.Icc 2 11, fVal 3 12 N
          omega
        · have hf2 : 4 ≤ fVal 3 14 2 := hbound_N 14 2 (by norm_num) (by norm_num) (by norm_num)
          have hf3 : 3 ≤ fVal 3 14 3 := hbound_N 14 3 (by norm_num) (by norm_num) (by norm_num)
          have hf4 : 2 ≤ fVal 3 14 4 := hbound_N 14 4 (by norm_num) (by norm_num) (by norm_num)
          have hf5 : 2 ≤ fVal 3 14 5 := hbound_N 14 5 (by norm_num) (by norm_num) (by norm_num)
          have hf6 : 1 ≤ fVal 3 14 6 := hbound_N 14 6 (by norm_num) (by norm_num) (by norm_num)
          have hsub : ({2, 3, 4, 5, 6} : Finset ℕ) ⊆ Finset.Icc 2 13 := by decide
          have hsum_ge : fVal 3 14 2 + fVal 3 14 3 + fVal 3 14 4 + fVal 3 14 5 + fVal 3 14 6 ≤
              ∑ N ∈ Finset.Icc 2 13, fVal 3 14 N := by
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fVal 3 14) (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_singleton] at h1
            omega
          have hv1 : multiplicity 3 (Nat.factorial 14) = 5 := by
            rw [padicValNat_factorial (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num : 14 < 3 ^ 3))]
            decide
          have hv2 : multiplicity 3 14 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
          show multiplicity 3 (Nat.factorial 14) + multiplicity 3 14 ≤ ∑ N ∈ Finset.Icc 2 13, fVal 3 14 N
          omega

/-! ### Exact DP evaluation of `f_2(n, N)` for small even orders -/

/-- Structurally recursive fuel-based `v_2(m!)` for fast kernel reduction. -/
def v2FactFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => m / 2 + v2FactFuel fuel (m / 2)

/-- Exact 2-adic valuation of `m!`. -/
def v2Fact (m : ℕ) : ℕ := v2FactFuel m m

private lemma v2FactFuel_eq (fuel m : ℕ) (h : m ≤ fuel) :
    v2FactFuel fuel m = multiplicity 2 m.factorial := by
  induction fuel generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp [v2FactFuel]
  | succ k ih =>
    rw [v2FactFuel, padicValNat_factorial_rec Nat.prime_two m]
    congr 1
    exact ih (m / 2) (by omega)

lemma v2Fact_eq_padicValNat (m : ℕ) : v2Fact m = multiplicity 2 m.factorial :=
  v2FactFuel_eq m m (le_refl m)

/-- Exact DP table for `f_2(s, N)` returning a list of length `n + 1` (indexed by `s = 0..n`). -/
def f2DPRow (n : ℕ) : ℕ → List ℕ
  | 0 => 0 :: List.replicate n (n + 1)
  | N + 1 =>
    let prev := f2DPRow n N
    (List.range (n + 1)).map fun s =>
      ((List.range s).map fun t => prev.getD t (n + 1) + v2Fact (s - t)).foldl min (n + 1)

def f2DP (n N : ℕ) : ℕ := (f2DPRow n N).getD n (n + 1)

private lemma foldl_min_le_init (l : List ℕ) (a : ℕ) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact le_refl a
  | cons x xs ih => exact le_trans (ih (min a x)) (min_le_left a x)

private lemma foldl_min_le_mem (l : List ℕ) (a : ℕ) {x : ℕ} (hx : x ∈ l) :
    l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (foldl_min_le_init ys (min a x)) (min_le_right a x)
    · exact ih (min a y) hx

private lemma exists_foldl_min (l : List ℕ) (a : ℕ) :
    l.foldl min a = a ∨ ∃ x ∈ l, l.foldl min a = x := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    change ys.foldl min (min a y) = a ∨ ∃ x ∈ y :: ys, ys.foldl min (min a y) = x
    rcases ih (min a y) with h | ⟨x, hx, h⟩
    · rcases min_cases a y with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl (by rw [h, hm])
      · exact Or.inr ⟨y, List.mem_cons_self, by rw [h, hm]⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, h⟩

/-- Exactness of `f2DP` for every `1 ≤ N ≤ n`: `fVal 2 n N = f2DP n N`. -/
lemma fVal_two_eq_f2DP {n N : ℕ} (hN1 : 1 ≤ N) (hNn : N ≤ n) :
    fVal 2 n N = f2DP n N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrow : ∀ k : ℕ, ∀ s ≤ n,
      (∀ m : Fin k → ℕ, (∀ i, 0 < m i) → (∑ i, m i = s) →
        (f2DPRow n k).getD s (n + 1) ≤ multiplicity 2 (∏ i, (m i).factorial)) ∧
      ((k = 0 ∧ s = 0) ∨ (1 ≤ k ∧ k ≤ s) →
        ∃ m : Fin k → ℕ, (∀ i, 0 < m i) ∧ (∑ i, m i = s) ∧
          multiplicity 2 (∏ i, (m i).factorial) = (f2DPRow n k).getD s (n + 1)) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      constructor
      · intro m _ hsum
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
        subst hsum; simp [f2DPRow]
      · rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp, by simp [f2DPRow]⟩
        · omega
    | succ k ih =>
      intro s hs
      have hget : (f2DPRow n (k + 1)).getD s (n + 1) =
          ((List.range s).map fun t => (f2DPRow n k).getD t (n + 1) + v2Fact (s - t)).foldl min (n + 1) := by
        simp [f2DPRow, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (Nat.lt_succ_of_le hs)]
      constructor
      · intro m hpos hsum
        rw [hget]
        let t := ∑ i : Fin k, m i.castSucc
        have hlast : m (Fin.last k) = s - t := by
          have := Fin.sum_univ_castSucc m
          omega
        have ht_lt : t < s := by
          have := hpos (Fin.last k)
          omega
        have hmem : (f2DPRow n k).getD t (n + 1) + v2Fact (s - t) ∈
            (List.range s).map (fun t => (f2DPRow n k).getD t (n + 1) + v2Fact (s - t)) :=
          List.mem_map.mpr ⟨t, List.mem_range.mpr ht_lt, rfl⟩
        have hle1 := foldl_min_le_mem _ (n + 1) hmem
        have hih := (ih t (by omega)).1 (fun i => m i.castSucc) (fun i => hpos i.castSucc) rfl
        have hprod : multiplicity 2 (∏ i : Fin (k + 1), (m i).factorial) =
            multiplicity 2 (∏ i : Fin k, (m i.castSucc).factorial) +
            multiplicity 2 (m (Fin.last k)).factorial := by
          rw [Fin.prod_univ_castSucc, padicValNat.mul
            (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)
            (Nat.factorial_ne_zero _)]
        rw [hprod, hlast, ← v2Fact_eq_padicValNat]
        omega
      · rintro (⟨h0, _⟩ | ⟨_, hks⟩)
        · omega
        · rw [hget]
          set L := (List.range s).map fun t => (f2DPRow n k).getD t (n + 1) + v2Fact (s - t)
          have hvalid_ex : ∃ t < s, (f2DPRow n k).getD t (n + 1) + v2Fact (s - t) ≤ n := by
            refine ⟨k, by omega, ?_⟩
            have hcond : (k = 0 ∧ k = 0) ∨ (1 ≤ k ∧ k ≤ k) := by
              by_cases hk0 : k = 0
              · exact Or.inl ⟨hk0, hk0⟩
              · exact Or.inr ⟨by omega, le_refl k⟩
            obtain ⟨m0, hpos0, hsum0, heq0⟩ := (ih k (by omega)).2 hcond
            have hv0 : multiplicity 2 (∏ i : Fin k, (m0 i).factorial) ≤ k := by
              rw [padicValNat_finset_prod Finset.univ (fun i => (m0 i).factorial)
                (fun i _ => Nat.factorial_ne_zero _)]
              calc ∑ i : Fin k, multiplicity 2 (m0 i).factorial
                  ≤ ∑ i : Fin k, m0 i := Finset.sum_le_sum fun i _ => by
                    have := padicValNat_factorial_mul_le Nat.prime_two (m0 i); omega
                _ = k := hsum0
            have hv1 : v2Fact (s - k) ≤ s - k := by
              rw [v2Fact_eq_padicValNat]
              have := padicValNat_factorial_mul_le Nat.prime_two (s - k); omega
            omega
          obtain ⟨t0, ht0_lt, ht0_le⟩ := hvalid_ex
          have hmin_le : L.foldl min (n + 1) ≤ n :=
            le_trans (foldl_min_le_mem L (n + 1) (List.mem_map.mpr ⟨t0, List.mem_range.mpr ht0_lt, rfl⟩)) ht0_le
          rcases exists_foldl_min L (n + 1) with hbad | ⟨x, hx, hmin_eq⟩
          · omega
          · rcases List.mem_map.mp hx with ⟨t, ht_mem, rfl⟩
            have ht_lt : t < s := List.mem_range.mp ht_mem
            have hget_lt : (f2DPRow n k).getD t (n + 1) ≤ n := by omega
            have ht_valid : (k = 0 ∧ t = 0) ∨ (1 ≤ k ∧ k ≤ t) := by
              have hbad_ge : ∀ r : ℕ, ∀ u ≤ n,
                  ¬ ((r = 0 ∧ u = 0) ∨ (1 ≤ r ∧ r ≤ u)) → (f2DPRow n r).getD u (n + 1) = n + 1 := by
                intro r
                induction r with
                | zero =>
                  intro u hu hnot
                  have hu0 : u ≠ 0 := fun h => hnot (Or.inl ⟨rfl, h⟩)
                  cases u with
                  | zero => exact absurd rfl hu0
                  | succ u' =>
                    have hu'lt : u' < n := by omega
                    simp [f2DPRow, List.getD_eq_getElem?_getD, hu'lt]
                | succ r ihr =>
                  intro u hu hnot
                  have hur : u < r + 1 := by omega
                  have hget' : (f2DPRow n (r + 1)).getD u (n + 1) =
                      ((List.range u).map fun w => (f2DPRow n r).getD w (n + 1) + v2Fact (u - w)).foldl min (n + 1) := by
                    simp [f2DPRow, List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_range (Nat.lt_succ_of_le hu)]
                  rw [hget']
                  rcases exists_foldl_min _ (n + 1) with heq | ⟨y, hy, heq⟩
                  · exact heq
                  · rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
                    have hw_lt : w < u := List.mem_range.mp hw
                    have hw_bad : ¬ ((r = 0 ∧ w = 0) ∨ (1 ≤ r ∧ r ≤ w)) := by omega
                    have hprev_eq := ihr w (by omega) hw_bad
                    have hle := foldl_min_le_init
                      ((List.range u).map fun w => (f2DPRow n r).getD w (n + 1) + v2Fact (u - w)) (n + 1)
                    omega
              by_contra hnot
              have := hbad_ge k t (by omega) hnot
              omega
            obtain ⟨m0, hpos0, hsum0, heq0⟩ := (ih t (by omega)).2 ht_valid
            let m : Fin (k + 1) → ℕ := Fin.snoc m0 (s - t)
            refine ⟨m, ?_, ?_, ?_⟩
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · simp [m]; omega
              · intro j; simp [m, hpos0 j]
            · rw [Fin.sum_univ_castSucc]
              simp only [m, Fin.snoc_castSucc, Fin.snoc_last, hsum0]
              omega
            · rw [Fin.prod_univ_castSucc]
              simp only [m, Fin.snoc_castSucc, Fin.snoc_last]
              rw [padicValNat.mul (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)
                (Nat.factorial_ne_zero _), heq0, ← v2Fact_eq_padicValNat, ← hmin_eq]
  apply le_antisymm
  · obtain ⟨m, hpos, hsum, heq⟩ := (hrow N n (le_refl n)).2 (Or.inr ⟨hN1, hNn⟩)
    change fVal 2 n N ≤ (f2DPRow n N).getD n (n + 1)
    rw [← heq]
    exact fVal_le_of_comp m hpos hsum
  · exact le_fVal_of_forall hN1 hNn (hrow N n (le_refl n)).1

/-- Concrete DP evaluations of `∑_{N=1}^{n-1} f_2(n, N)` at `n = 2, 4, 6, 8, 10, 26`. -/
lemma sum_fVal_two_small :
    (∑ N ∈ Finset.Icc 1 1, fVal 2 2 N = 1) ∧
    (∑ N ∈ Finset.Icc 1 3, fVal 2 4 N = 5) ∧
    (∑ N ∈ Finset.Icc 1 5, fVal 2 6 N = 10) ∧
    (∑ N ∈ Finset.Icc 1 7, fVal 2 8 N = 20) ∧
    (∑ N ∈ Finset.Icc 1 9, fVal 2 10 N = 30) ∧
    (∑ N ∈ Finset.Icc 1 25, fVal 2 26 N = 204) := by
  have heval : ∀ n : ℕ, (∑ N ∈ Finset.Icc 1 (n - 1), fVal 2 n N) =
      ∑ N ∈ Finset.Icc 1 (n - 1), f2DP n N := fun n =>
    Finset.sum_congr rfl fun N hN => by
      simp only [Finset.mem_Icc] at hN
      exact fVal_two_eq_f2DP hN.1 (by omega)
  rw [heval 2, heval 4, heval 6, heval 8, heval 10, heval 26]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Theorem 4.1, Corollary 4.2, and `n = 3q - 1` (hypothesis-parametrized on Section 3) -/

/-- Theorem 4.1 proved from Propositions 3.5 and 3.6. -/
theorem thm_4_1_quadratic_of
    (h_ind : ∀ {V : Type} [Fintype V] [DecidableEq V] (H : Multidigraph V) (n q : ℕ),
      IsRegular H n → 1 ≤ Fintype.card V → (∀ u v : V, 1 ≤ adjMatrix H u v) → q.Prime →
      qVal q (circuitEval (adjMatrix H) n) ≥
        (∑ N' ∈ Finset.Icc 1 (Fintype.card V), fVal q n N' : ℕ∞))
    (h_id : ∀ n : ℕ, Even n → 2 ≤ n →
      delta n = (-1 : ℤ) ^ (n / 2 + 1) * ((n - 1).factorial : ℤ) *
        circuitEval (allOnesMatrix (Fin (n - 1)) + (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℕ)) n)
    (n : ℕ) (heven : Even n) (hn : 2 ≤ n) :
    (∀ q : ℕ, q.Prime →
      qVal q (delta n) ≥
        (multiplicity q (n - 1).factorial : ℕ∞) +
          (∑ N ∈ Finset.Icc 1 (n - 1), fVal q n N : ℕ∞)) ∧
    (qVal 2 (delta n) ≥
      (multiplicity 2 (n - 1).factorial : ℕ∞) + ((n ^ 2 / 4 : ℕ) : ℕ∞)) ∧
    (∀ q : ℕ, q.Prime →
      ((q = 2 ∧ 8 ≤ n) ∨ (q ≠ 2 ∧ 3 * q ≤ n)) →
        qVal q (delta n) ≥ (3 * multiplicity q n.factorial : ℕ∞) ∧
        (naturalModulus q n : ℤ) ∣ reducedDelta n) := by
  have hpartA : ∀ q : ℕ, q.Prime →
      qVal q (delta n) ≥
        (multiplicity q (n - 1).factorial : ℕ∞) +
          (∑ N ∈ Finset.Icc 1 (n - 1), fVal q n N : ℕ∞) := by
    intro q hq
    let M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℕ :=
      allOnesMatrix (Fin (n - 1)) + (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℕ)
    let H := ofMatrix M
    have hM_eq : adjMatrix H = M := by
      ext u v
      change (Finset.univ.filter fun a : H.Arc => H.tail a = u ∧ H.head a = v).card = M u v
      have hbi : (Finset.univ.filter fun a : H.Arc => H.tail a = u ∧ H.head a = v).card =
          Fintype.card (Fin (M u v)) := by
        refine Finset.card_bij
          (fun a ha => by
            have h1 := (Finset.mem_filter.mp ha).2
            exact h1.1 ▸ h1.2 ▸ a.2.2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ ha₁ a₂ ha₂ heq
          rcases a₁ with ⟨u₁, v₁, k₁⟩
          rcases a₂ with ⟨u₂, v₂, k₂⟩
          have h1 := (Finset.mem_filter.mp ha₁).2
          have h2 := (Finset.mem_filter.mp ha₂).2
          dsimp [H, ofMatrix] at h1 h2 heq
          rcases h1 with ⟨rfl, rfl⟩
          rcases h2 with ⟨rfl, rfl⟩
          have hk : k₁ = k₂ := heq
          rw [hk]
        · intro k _
          exact ⟨⟨u, v, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩
      rw [hbi, Fintype.card_fin]
    have hreg : IsRegular H n := by
      have hcard_in : ∀ v : Fin (n - 1),
          (Finset.univ.filter fun a : H.Arc => H.head a = v).card = ∑ u : Fin (n - 1), M u v := by
        intro v
        have hpart : (Finset.univ.filter fun a : H.Arc => H.head a = v).card =
            ∑ u : Fin (n - 1), (Finset.univ.filter fun a : H.Arc => H.tail a = u ∧ H.head a = v).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext a; simp
          · intro u₁ _ u₂ _ hne
            exact Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
              hne ((Finset.mem_filter.mp ha₁).2.1.symm.trans (Finset.mem_filter.mp ha₂).2.1)
        rw [hpart]
        refine Finset.sum_congr rfl fun u _ => ?_
        exact congrFun (congrFun hM_eq u) v
      have hcard_out : ∀ u : Fin (n - 1),
          (Finset.univ.filter fun a : H.Arc => H.tail a = u).card = ∑ v : Fin (n - 1), M u v := by
        intro u
        have hpart : (Finset.univ.filter fun a : H.Arc => H.tail a = u).card =
            ∑ v : Fin (n - 1), (Finset.univ.filter fun a : H.Arc => H.tail a = u ∧ H.head a = v).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext a; simp
          · intro v₁ _ v₂ _ hne
            exact Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
              hne ((Finset.mem_filter.mp ha₁).2.2.symm.trans (Finset.mem_filter.mp ha₂).2.2)
        rw [hpart]
        refine Finset.sum_congr rfl fun v _ => ?_
        exact congrFun (congrFun hM_eq u) v
      refine ⟨fun v => ?_, fun u => ?_⟩
      · rw [hcard_in v]
        simp only [M, Matrix.add_apply, allOnesMatrix, Matrix.of_apply, Matrix.one_apply,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        omega
      · rw [hcard_out u]
        simp only [M, Matrix.add_apply, allOnesMatrix, Matrix.of_apply, Matrix.one_apply,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        omega
    have hpos : ∀ u v : Fin (n - 1), 1 ≤ adjMatrix H u v := by
      intro u v; rw [hM_eq]; simp [M, allOnesMatrix]
    have hV : 1 ≤ Fintype.card (Fin (n - 1)) := by rw [Fintype.card_fin]; omega
    have hj := h_ind H n q hreg hV hpos hq
    rw [hM_eq, Fintype.card_fin] at hj
    rw [h_id n heven hn, mul_assoc, qVal_neg_one_pow_mul hq, qVal_mul hq,
      qVal_natCast (Nat.factorial_ne_zero (n - 1))]
    exact add_le_add (le_refl _) hj
  have hpartB : qVal 2 (delta n) ≥
      (multiplicity 2 (n - 1).factorial : ℕ∞) + ((n ^ 2 / 4 : ℕ) : ℕ∞) := by
    have hA := hpartA 2 Nat.prime_two
    have hsum : n ^ 2 / 4 ≤ ∑ N ∈ Finset.Icc 1 (n - 1), fVal 2 n N := by
      rw [← sum_ceil_half_eq_sq_div_four heven]
      exact Finset.sum_le_sum fun N hN => by
        simp only [Finset.mem_Icc] at hN
        exact fVal_two_ge hN.1 (by omega)
    have hle : ((n ^ 2 / 4 : ℕ) : ℕ∞) ≤ ∑ N ∈ Finset.Icc 1 (n - 1), (fVal 2 n N : ℕ∞) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hsum
    exact le_trans (add_le_add (le_refl _) hle) hA
  have hpartC : ∀ q : ℕ, q.Prime →
      ((q = 2 ∧ 8 ≤ n) ∨ (q ≠ 2 ∧ 3 * q ≤ n)) →
        qVal q (delta n) ≥ (3 * multiplicity q n.factorial : ℕ∞) ∧
        (naturalModulus q n : ℤ) ∣ reducedDelta n := by
    intro q hq hcase
    have : Fact q.Prime := ⟨hq⟩
    have hA := hpartA q hq
    have hsplit : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum_split : ∑ N ∈ Finset.Icc 1 (n - 1), fVal q n N =
        multiplicity q n.factorial + ∑ N ∈ Finset.Icc 2 (n - 1), fVal q n N := by
      rw [hsplit, Finset.sum_insert (by simp), fVal_one (by omega)]
    have hQ := sum_fVal_tail_ge_natMod_exp heven hq hcase
    have hv_pred : multiplicity q n.factorial = multiplicity q n + multiplicity q (n - 1).factorial := by
      have h1 : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      rw [h1, padicValNat.mul (by omega) (Nat.factorial_ne_zero (n - 1))]
    have hge_3 : 3 * multiplicity q n.factorial ≤
        multiplicity q (n - 1).factorial + ∑ N ∈ Finset.Icc 1 (n - 1), fVal q n N := by
      rw [hsum_split]; omega
    have hdelta_ge : ((3 * multiplicity q n.factorial : ℕ) : ℕ∞) ≤ qVal q (delta n) := by
      have hcast : ((multiplicity q (n - 1).factorial + ∑ N ∈ Finset.Icc 1 (n - 1), fVal q n N : ℕ) : ℕ∞) =
          (multiplicity q (n - 1).factorial : ℕ∞) + ∑ N ∈ Finset.Icc 1 (n - 1), (fVal q n N : ℕ∞) := by
        rw [Nat.cast_add, Nat.cast_sum]
      exact le_trans (Nat.cast_le.mpr hge_3) (hcast ▸ hA)
    have hdelta_ge' : (3 * multiplicity q n.factorial : ℕ∞) ≤ qVal q (delta n) := by
      simpa [Nat.cast_mul] using hdelta_ge
    refine ⟨hdelta_ge', ?_⟩
    have hdvd : (q : ℤ) ^ (3 * multiplicity q n.factorial) ∣ delta n :=
      (natCast_le_qVal_iff_dvd hq _ _).mp hdelta_ge
    rw [eq_normal_proved n heven] at hdvd
    have hprod_val : multiplicity q (n.factorial * (n - 1).factorial) =
        multiplicity q n.factorial + multiplicity q (n - 1).factorial :=
      padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero (n - 1))
    set e := multiplicity q n.factorial + multiplicity q (n - 1).factorial
    have he_dvd : q ^ e ∣ n.factorial * (n - 1).factorial := by
      rw [← hprod_val]; exact crowdsharp_pow_multiplicity_dvd
    rcases he_dvd with ⟨k, hk⟩
    have hndvd_k : ¬ (q ∣ k) := by
      rintro ⟨m, rfl⟩
      have hd1 : q ^ (e + 1) ∣ n.factorial * (n - 1).factorial := ⟨m, by rw [hk]; ring⟩
      have hle := (padicValNat_dvd_iff_le
        (Nat.mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero (n - 1)))).mp hd1
      omega
    have hexp_eq : 3 * multiplicity q n.factorial = e + (multiplicity q n.factorial + multiplicity q n) := by
      omega
    rw [hexp_eq, pow_add, hk] at hdvd
    push_cast at hdvd
    rcases hdvd with ⟨m, hm⟩
    have hqe_ne : ((q : ℤ) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hq.ne_zero)
    have hd_k : (q : ℤ) ^ (multiplicity q n.factorial + multiplicity q n) ∣ (k : ℤ) * reducedDelta n := by
      refine ⟨m, ?_⟩
      apply mul_left_cancel₀ hqe_ne
      calc (q : ℤ) ^ e * ((k : ℤ) * reducedDelta n)
          = (q : ℤ) ^ e * (k : ℤ) * reducedDelta n := by ring
        _ = (q : ℤ) ^ e * (q : ℤ) ^ (multiplicity q n.factorial + multiplicity q n) * m := hm
        _ = (q : ℤ) ^ e * ((q : ℤ) ^ (multiplicity q n.factorial + multiplicity q n) * m) := by ring
    have hcop : IsCoprime ((q : ℤ) ^ (multiplicity q n.factorial + multiplicity q n)) (k : ℤ) := by
      have hcop1 : Nat.Coprime (q ^ (multiplicity q n.factorial + multiplicity q n)) k :=
        (hq.coprime_iff_not_dvd.mpr hndvd_k).pow_left _
      exact_mod_cast hcop1.isCoprime
    unfold naturalModulus
    push_cast
    exact hcop.dvd_of_dvd_mul_left hd_k
  exact ⟨hpartA, hpartB, hpartC⟩

/-- Corollary 4.2 proved from Theorem 4.1(a). -/
theorem cor_4_2_floor_of
    (h_4_1a : ∀ n q : ℕ, Even n → 2 ≤ n → q.Prime →
      qVal q (delta n) ≥
        (multiplicity q (n - 1).factorial : ℕ∞) +
          (∑ N ∈ Finset.Icc 1 (n - 1), fVal q n N : ℕ∞))
    (n q : ℕ) (heven : Even n) (hq : q.Prime) :
    qVal q (delta n) ≥
      (multiplicity q (n.factorial * (n - 1).factorial) : ℕ∞) +
        (((n / q) * (n / q - 1) / 2 : ℕ) : ℕ∞) := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hn0 : n = 0
  · subst hn0; simp [multiplicity_one_right]
  · have hn2 : 2 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
    have hA := h_4_1a n q heven hn2 hq
    have hsplit : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum_split : ∑ N ∈ Finset.Icc 1 (n - 1), fVal q n N =
        multiplicity q n.factorial + ∑ N ∈ Finset.Icc 2 (n - 1), fVal q n N := by
      rw [hsplit, Finset.sum_insert (by simp), fVal_one (by omega)]
    have htri : (n / q) * (n / q - 1) / 2 ≤ ∑ N ∈ Finset.Icc 2 (n - 1), fVal q n N :=
      sum_fVal_tail_ge_triangular hq
    have hmul : multiplicity q (n.factorial * (n - 1).factorial) =
        multiplicity q n.factorial + multiplicity q (n - 1).factorial :=
      padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero (n - 1))
    have hle : multiplicity q (n.factorial * (n - 1).factorial) + (n / q) * (n / q - 1) / 2 ≤
        multiplicity q (n - 1).factorial + ∑ N ∈ Finset.Icc 1 (n - 1), fVal q n N := by
      rw [hmul, hsum_split]; omega
    have hcast : ((multiplicity q (n - 1).factorial + ∑ N ∈ Finset.Icc 1 (n - 1), fVal q n N : ℕ) : ℕ∞) =
        (multiplicity q (n - 1).factorial : ℕ∞) + ∑ N ∈ Finset.Icc 1 (n - 1), (fVal q n N : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_sum]
    have hcast2 : ((multiplicity q (n.factorial * (n - 1).factorial) + (n / q) * (n / q - 1) / 2 : ℕ) : ℕ∞) =
        (multiplicity q (n.factorial * (n - 1).factorial) : ℕ∞) + (((n / q) * (n / q - 1) / 2 : ℕ) : ℕ∞) :=
      Nat.cast_add _ _
    exact le_trans (hcast2 ▸ Nat.cast_le.mpr hle) (hcast ▸ hA)

/-- Section 5 boundary case `n = 3q - 1`: `v_q(Δ_{3q - 1}) ≥ 7`. -/
theorem sec5_three_q_minus_one_of
    (h_4_1a : ∀ n q : ℕ, Even n → 2 ≤ n → q.Prime →
      qVal q (delta n) ≥
        (multiplicity q (n - 1).factorial : ℕ∞) +
          (∑ N ∈ Finset.Icc 1 (n - 1), fVal q n N : ℕ∞))
    (q : ℕ) (hq : q.Prime) (hodd : q ≠ 2) :
    (7 : ℕ∞) ≤ qVal q (delta (3 * q - 1)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have heven : Even (3 * q - 1) := by
    rcases hq.odd_of_ne_two hodd with ⟨k, rfl⟩
    exact ⟨3 * k + 1, by omega⟩
  have hA := h_4_1a (3 * q - 1) q heven (by omega) hq
  have hv_pred : 2 ≤ multiplicity q (3 * q - 1 - 1).factorial := by
    have := div_le_padicValNat_factorial hq (3 * q - 1 - 1)
    have h2 : 2 ≤ (3 * q - 1 - 1) / q := Nat.le_div_iff_mul_le hq.pos |>.mpr (by omega)
    omega
  have hf1 : 2 ≤ fVal q (3 * q - 1) 1 := by
    rw [fVal_one (by omega)]
    have := div_le_padicValNat_factorial hq (3 * q - 1)
    have h2 : 2 ≤ (3 * q - 1) / q := Nat.le_div_iff_mul_le hq.pos |>.mpr (by omega)
    omega
  have hf2 : 2 ≤ fVal q (3 * q - 1) 2 := by
    have hlin := linear_lower_bound_fVal hq (by norm_num : 1 ≤ 2) (by omega : 2 ≤ 3 * q - 1)
    have hstrict : q * 1 < q * fVal q (3 * q - 1) 2 := by omega
    have := Nat.lt_of_mul_lt_mul_left hstrict
    omega
  have hf3 : 1 ≤ fVal q (3 * q - 1) 3 := by
    have hlin := linear_lower_bound_fVal hq (by norm_num : 1 ≤ 3) (by omega : 3 ≤ 3 * q - 1)
    have hstrict : 0 < q * fVal q (3 * q - 1) 3 := by omega
    exact Nat.pos_of_mul_pos_left hstrict
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 (3 * q - 1 - 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]; omega
  have hsum5 : 5 ≤ ∑ N ∈ Finset.Icc 1 (3 * q - 1 - 1), fVal q (3 * q - 1) N := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fVal q (3 * q - 1))
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h1
    omega
  have h7 : ((7 : ℕ) : ℕ∞) ≤ (multiplicity q (3 * q - 1 - 1).factorial : ℕ∞) +
      ∑ N ∈ Finset.Icc 1 (3 * q - 1 - 1), (fVal q (3 * q - 1) N : ℕ∞) := by
    rw [← Nat.cast_sum, ← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  exact le_trans h7 hA

end AlonTarsi.Proofs

/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/









/-!
# Section 3: Circuit Partition Polynomial and Vertex Removal

This file proves all results of Section 3 (plus the general permutation cycle-count and
subset-contraction machinery reused in Section 5) directly from Lean's standard axioms:
- `permCycleCount_equivCongr`, `neg_one_pow_card_add_permCycleCount`, `permCycleCount_firstReturn`.
- `circuitPoly_eq_of_equiv`, `circuitPoly_eq_ofMatrix`, `circuitPoly_eval_eq_circuitEval`.
- `lem_3_1_quad_fact_proved`: `j(H; -d) = (-1)^(Nd) (∏ M_{uv}!) [x^M] det(X)^d`.
- `lem_3_2_quad_latin_proved`: `j(K_n^∘; -n) = [x^J] det(X)^n = (-1)^(n/2) Δ_n`.
- `lem_5_1_quad_split_proved`: general subset elimination `V = S ⊔ T`.
- `lem_3_3_quad_elim_proved`: single-vertex removal (regularity, (E), and (E')).
- `cor_3_4_quad_elim_proved`: `q`-adic valuation lower bound from single-vertex removal.
- `prop_3_5_quad_ind_proved`: inductive `q`-adic valuation bound `v_q(j(M)) ≥ ∑_{N'=1}^N f_q(n, N')`.
- `prop_3_6_identity_proved`: `Δ_n = (-1)^(n/2 + 1) (n - 1)! j(J_{n-1} + I_{n-1})`.
-/

namespace AlonTarsi.Proofs

open AlonTarsi
open scoped BigOperators Matrix

/-! ### Part 1: Permutation Cycle Count, Sign Identity, and First-Return Bijection -/

/-- Conjugation by an equivalence preserves `permCycleCount`. -/
lemma permCycleCount_equivCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : Equiv.Perm α) :
    permCycleCount (e.permCongr p) = permCycleCount p := by
  classical
  unfold permCycleCount
  refine Fintype.card_congr ?_
  have hrel : ∀ x y : α,
      (MulAction.orbitRel (Subgroup.zpowers (e.permCongr p)) β) (e x) (e y) ↔
      (MulAction.orbitRel (Subgroup.zpowers p) α) x y := by
    intro x y
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨g, hg⟩, hxy⟩
      rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
      refine ⟨⟨p ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
      change (p ^ k) y = x
      have h1 : ((Equiv.permCongrHom e p) ^ k) (e y) = e x := hxy
      rw [← map_zpow (Equiv.permCongrHom e) p k] at h1
      change e ((p ^ k) (e.symm (e y))) = e x at h1
      rw [e.symm_apply_apply] at h1
      exact e.injective h1
    · rintro ⟨⟨g, hg⟩, hxy⟩
      rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
      refine ⟨⟨(e.permCongr p) ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
      change ((Equiv.permCongrHom e p) ^ k) (e y) = e x
      rw [← map_zpow (Equiv.permCongrHom e) p k]
      change e ((p ^ k) (e.symm (e y))) = e x
      rw [e.symm_apply_apply]
      have h1 : (p ^ k) y = x := hxy
      rw [h1]
  refine
    { toFun := Quotient.lift (fun b => Quotient.mk _ (e.symm b)) fun b₁ b₂ h => by
        apply Quotient.sound
        have h' : (MulAction.orbitRel (Subgroup.zpowers (e.permCongr p)) β)
            (e (e.symm b₁)) (e (e.symm b₂)) := by simpa using h
        exact (hrel _ _).mp h'
      invFun := Quotient.lift (fun a => Quotient.mk _ (e a)) fun a₁ a₂ h => by
        apply Quotient.sound
        exact (hrel _ _).mpr h
      left_inv := fun q => Quotient.inductionOn q fun b => by simp
      right_inv := fun q => Quotient.inductionOn q fun a => by simp }

/-- In a finite type, every element `x` returns to `x` after finitely many positive steps of `p`. -/
lemma exists_pos_iterate_eq_self {α : Type*} [Fintype α] (p : Equiv.Perm α) (x : α) :
    ∃ k : ℕ, 0 < k ∧ p^[k] x = x := by
  have hfin : ¬ Function.Injective (fun n : ℕ => p^[n] x) := fun hinj => by
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  unfold Function.Injective at hfin
  push Not at hfin
  rcases hfin with ⟨i, j, hij, hne⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hne.symm (by omega)
  refine ⟨j - i, by omega, ?_⟩
  have h1 : p^[i] (p^[j - i] x) = p^[i] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hij]
  exact (p.injective.iterate i) h1

/-- Orbit equivalence in a finite type is witnessed by a nonnegative iterate. -/
lemma orbitRel_iff_exists_iterate {α : Type*} [Fintype α] (p : Equiv.Perm α) (x y : α) :
    (MulAction.orbitRel (Subgroup.zpowers p) α) x y ↔ ∃ k : ℕ, p^[k] y = x := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, hxy⟩
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨z, rfl⟩
    change (p ^ z) y = x at hxy
    obtain ⟨m, hmpos, hm⟩ := exists_pos_iterate_eq_self p y
    have hpow_m : (p ^ (m : ℤ)) y = y := by
      rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hm
    have hpow_mul : ∀ t : ℕ, (p ^ ((t * m : ℕ) : ℤ)) y = y := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_mul, Nat.cast_add, zpow_add, Equiv.Perm.mul_apply, hpow_m, ih]
    have hpos_ex : ∃ n : ℕ, (p ^ (n : ℤ)) y = x := by
      rcases le_or_gt 0 z with hz | hz
      · exact ⟨z.toNat, by rw [Int.toNat_of_nonneg hz]; exact hxy⟩
      · let t := (-z).toNat
        have htm : 0 ≤ z + ((t * m : ℕ) : ℤ) := by
          have ht : (t : ℤ) = -z := Int.toNat_of_nonneg (by omega)
          have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hmpos
          push_cast
          nlinarith
        refine ⟨(z + ((t * m : ℕ) : ℤ)).toNat, ?_⟩
        rw [Int.toNat_of_nonneg htm, zpow_add, Equiv.Perm.mul_apply, hpow_mul t, hxy]
    rcases hpos_ex with ⟨n, hn⟩
    exact ⟨n, by rwa [zpow_natCast, Equiv.Perm.coe_pow] at hn⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨p ^ (k : ℤ), Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), rfl⟩⟩, ?_⟩
    change (p ^ (k : ℤ)) y = x
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact hk

/-- Multiplying on the left by `Equiv.swap x y` when `x ≠ y` are in the same `p`-orbit
splits their cycle into two, increasing `permCycleCount` by `1`. -/
private lemma permCycleCount_swap_mul_of_same_orbit {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {x y : α} (hne : x ≠ y)
    (hsame : (MulAction.orbitRel (Subgroup.zpowers p) α) x y) :
    permCycleCount (Equiv.swap x y * p) = permCycleCount p + 1 := by
  classical
  set q : Equiv.Perm α := Equiv.swap x y * p
  have hy_ex : ∃ k : ℕ, p^[k] x = y := by
    have hsym := (MulAction.orbitRel (Subgroup.zpowers p) α).symm hsame
    exact (orbitRel_iff_exists_iterate p y x).mp hsym
  let m := Nat.find hy_ex
  have hm_eq : p^[m] x = y := Nat.find_spec hy_ex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_eq
    exact hne hm_eq
  have hm_min : ∀ i < m, p^[i] x ≠ y := fun i hi => Nat.find_min hy_ex hi
  have hx_ex := exists_pos_iterate_eq_self p x
  let k := Nat.find hx_ex
  have hk_spec := Nat.find_spec hx_ex
  have hk_pos : 0 < k := hk_spec.1
  have hk_eq : p^[k] x = x := hk_spec.2
  have hk_min : ∀ i, 0 < i → i < k → p^[i] x ≠ x := fun i hi0 hik h =>
    Nat.find_min hx_ex hik ⟨hi0, h⟩
  have hmk : m < k := by
    by_contra hge
    have hkm : k ≤ m := by omega
    have hlt : m - k < m := by omega
    have heq : p^[m - k] x = y := by
      have : p^[m - k] (p^[k] x) = p^[m] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkm]
      rw [hk_eq, hm_eq] at this
      exact this
    exact hm_min (m - k) hlt heq
  have hdistinct : ∀ i j, i < k → j < k → p^[i] x = p^[j] x → i = j := by
    intro i j hi hj hij
    wlog hle : i ≤ j generalizing i j
    · exact (this j i hj hi hij.symm (by omega)).symm
    by_cases heq : i = j
    · exact heq
    · exfalso
      have hdiff : p^[j - i] x = x := by
        apply p.injective.iterate i
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle, hij.symm]
      exact hk_min (j - i) (by omega) (by omega) hdiff
  have hq_A : ∀ i, i < m - 1 → q (p^[i] x) = p^[i + 1] x := by
    intro i hi
    change Equiv.swap x y (p (p^[i] x)) = p^[i + 1] x
    rw [← Function.iterate_succ_apply' p i x]
    have h1 : p^[i + 1] x ≠ x := hk_min (i + 1) (by omega) (by omega)
    have h2 : p^[i + 1] x ≠ y := hm_min (i + 1) (by omega)
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hq_A_end : q (p^[m - 1] x) = x := by
    change Equiv.swap x y (p (p^[m - 1] x)) = x
    rw [← Function.iterate_succ_apply' p (m - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos,
      hm_eq, Equiv.swap_apply_right]
  have hq_B : ∀ i, m ≤ i → i < k - 1 → q (p^[i] x) = p^[i + 1] x := by
    intro i him hi
    change Equiv.swap x y (p (p^[i] x)) = p^[i + 1] x
    rw [← Function.iterate_succ_apply' p i x]
    have h1 : p^[i + 1] x ≠ x := hk_min (i + 1) (by omega) (by omega)
    have h2 : p^[i + 1] x ≠ y := fun h => by
      have := hdistinct (i + 1) m (by omega) hmk (h.trans hm_eq.symm)
      omega
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hq_B_end : q (p^[k - 1] x) = y := by
    change Equiv.swap x y (p (p^[k - 1] x)) = y
    rw [← Function.iterate_succ_apply' p (k - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos,
      hk_eq, Equiv.swap_apply_left]
  have hq_iter_x : ∀ n : ℕ, q^[n] x = p^[n % m] x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hmod_lt : n % m < m := Nat.mod_lt n hm_pos
      by_cases hlast : n % m = m - 1
      · rw [hlast, hq_A_end]
        have hdiv : (n + 1) % m = 0 := by
          rw [Nat.add_mod, hlast]
          by_cases hm1 : m = 1
          · rw [hm1]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.sub_add_cancel hm_pos, Nat.mod_self]
        rw [hdiv]; rfl
      · rw [hq_A (n % m) (by omega)]
        have hmod1 : (n + 1) % m = n % m + 1 := by
          have h1 : (n + 1) % m = (n % m + 1 % m) % m := Nat.add_mod n 1 m
          have h2 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1]
  have hq_iter_y : ∀ n : ℕ, q^[n] y = p^[m + n % (k - m)] x := by
    intro n
    induction n with
    | zero => simp [hm_eq]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hkm_pos : 0 < k - m := by omega
      have hmod_lt : n % (k - m) < k - m := Nat.mod_lt n hkm_pos
      by_cases hlast : n % (k - m) = k - m - 1
      · have heq : m + n % (k - m) = k - 1 := by omega
        rw [heq, hq_B_end]
        have hdiv : (n + 1) % (k - m) = 0 := by
          rw [Nat.add_mod, hlast]
          by_cases hkm1 : k - m = 1
          · rw [hkm1]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < k - m), Nat.sub_add_cancel hkm_pos, Nat.mod_self]
        rw [hdiv, add_zero, hm_eq]
      · rw [hq_B (m + n % (k - m)) (by omega) (by omega)]
        have hmod1 : (n + 1) % (k - m) = n % (k - m) + 1 := by
          have h1 : (n + 1) % (k - m) = (n % (k - m) + 1 % (k - m)) % (k - m) :=
            Nat.add_mod n 1 (k - m)
          have h2 : 1 % (k - m) = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, add_assoc]
  have hxy_diff_q : ¬ (MulAction.orbitRel (Subgroup.zpowers q) α) y x := by
    rw [orbitRel_iff_exists_iterate]
    rintro ⟨n, hn⟩
    rw [hq_iter_x] at hn
    exact hm_min (n % m) (Nat.mod_lt n hm_pos) hn
  have horb_x_p : ∀ z : α, (MulAction.orbitRel (Subgroup.zpowers p) α) z x ↔
      ∃ i < k, p^[i] x = z := by
    intro z
    rw [orbitRel_iff_exists_iterate]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n % k, Nat.mod_lt n hk_pos, ?_⟩
      have hper : ∀ t : ℕ, p^[t * k] x = x := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Nat.succ_mul, Function.iterate_add_apply, hk_eq, ih]
      have hdiv : n = n % k + n / k * k := by
        have := Nat.div_add_mod n k; rw [mul_comm] at this; omega
      conv_rhs => rw [hdiv, Function.iterate_add_apply, hper (n / k)]
    · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
  have hq_outside : ∀ z : α, ¬ (MulAction.orbitRel (Subgroup.zpowers p) α) z x → q z = p z := by
    intro z hz
    change Equiv.swap x y (p z) = p z
    have h1 : p z ≠ x := by
      intro hpx
      apply hz
      have hsym : (MulAction.orbitRel (Subgroup.zpowers p) α) x z :=
        (orbitRel_iff_exists_iterate p x z).mpr ⟨1, hpx⟩
      exact (MulAction.orbitRel (Subgroup.zpowers p) α).symm hsym
    have h2 : p z ≠ y := by
      intro hpy
      apply hz
      have h1' : (MulAction.orbitRel (Subgroup.zpowers p) α) y z :=
        (orbitRel_iff_exists_iterate p y z).mpr ⟨1, hpy⟩
      have h2' := (MulAction.orbitRel (Subgroup.zpowers p) α).symm h1'
      have h3' := (MulAction.orbitRel (Subgroup.zpowers p) α).symm hsame
      exact (MulAction.orbitRel (Subgroup.zpowers p) α).trans h2' h3'
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hq_iter_outside : ∀ z : α, ¬ (MulAction.orbitRel (Subgroup.zpowers p) α) z x →
      ∀ n : ℕ, q^[n] z = p^[n] z := by
    intro z hz n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      apply hq_outside
      intro hmem
      apply hz
      have hstep : (MulAction.orbitRel (Subgroup.zpowers p) α) (p^[n] z) z :=
        (orbitRel_iff_exists_iterate p _ _).mpr ⟨n, rfl⟩
      exact (MulAction.orbitRel (Subgroup.zpowers p) α).trans
        ((MulAction.orbitRel (Subgroup.zpowers p) α).symm hstep) hmem
  have hq_sub_p : ∀ a b : α,
      (MulAction.orbitRel (Subgroup.zpowers q) α) a b →
      (MulAction.orbitRel (Subgroup.zpowers p) α) a b := by
    intro a b hab
    rw [orbitRel_iff_exists_iterate] at hab
    rcases hab with ⟨n, rfl⟩
    by_cases hb : (MulAction.orbitRel (Subgroup.zpowers p) α) b x
    · rcases (horb_x_p b).mp hb with ⟨i, hik, rfl⟩
      have hmem_a : (MulAction.orbitRel (Subgroup.zpowers p) α) (q^[n] (p^[i] x)) x := by
        by_cases him : i < m
        · have hi_eq : p^[i] x = q^[i] x := by rw [hq_iter_x, Nat.mod_eq_of_lt him]
          rw [hi_eq, ← Function.iterate_add_apply, hq_iter_x]
          exact (horb_x_p _).mpr ⟨(n + i) % m, lt_trans (Nat.mod_lt _ hm_pos) hmk, rfl⟩
        · have hi_eq : p^[i] x = q^[i - m] y := by
            rw [hq_iter_y, Nat.mod_eq_of_lt (by omega : i - m < k - m),
              Nat.add_sub_cancel' (by omega)]
          rw [hi_eq, ← Function.iterate_add_apply, hq_iter_y]
          exact (horb_x_p _).mpr
            ⟨m + (n + (i - m)) % (k - m),
              by have := Nat.mod_lt (n + (i - m)) (by omega : 0 < k - m); omega, rfl⟩
      exact (MulAction.orbitRel (Subgroup.zpowers p) α).trans hmem_a
        ((MulAction.orbitRel (Subgroup.zpowers p) α).symm hb)
    · rw [hq_iter_outside b hb n]
      exact (orbitRel_iff_exists_iterate p _ _).mpr ⟨n, rfl⟩
  let Qq := Quotient (MulAction.orbitRel (Subgroup.zpowers q) α)
  let Qp := Quotient (MulAction.orbitRel (Subgroup.zpowers p) α)
  let π : Qq → Qp := Quotient.lift (fun a => Quotient.mk _ a) fun a b h =>
    Quotient.sound (hq_sub_p a b h)
  let qy : Qq := Quotient.mk _ y
  have hbi : Fintype.card { u : Qq // u ≠ qy } = Fintype.card Qp := by
    refine Fintype.card_congr (Equiv.ofBijective (fun u : { u : Qq // u ≠ qy } => π u.1) ⟨?_, ?_⟩)
    · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
      apply Subtype.ext
      dsimp only at heq ⊢
      revert hu₁ hu₂ heq
      refine Quotient.inductionOn₂ u₁ u₂ fun a b hu₁ hu₂ hab => ?_
      have hab_p : (MulAction.orbitRel (Subgroup.zpowers p) α) a b := Quotient.exact hab
      by_cases ha : (MulAction.orbitRel (Subgroup.zpowers p) α) a x
      · have hb : (MulAction.orbitRel (Subgroup.zpowers p) α) b x :=
          (MulAction.orbitRel (Subgroup.zpowers p) α).trans
            ((MulAction.orbitRel (Subgroup.zpowers p) α).symm hab_p) ha
        have hax : (MulAction.orbitRel (Subgroup.zpowers q) α) a x := by
          rcases (horb_x_p a).mp ha with ⟨i, hik, rfl⟩
          by_cases him : i < m
          · exact (orbitRel_iff_exists_iterate q _ _).mpr
              ⟨i, by rw [hq_iter_x, Nat.mod_eq_of_lt him]⟩
          · exfalso
            apply hu₁
            apply Quotient.sound
            exact (orbitRel_iff_exists_iterate q _ _).mpr
              ⟨i - m, by rw [hq_iter_y, Nat.mod_eq_of_lt (by omega : i - m < k - m),
                Nat.add_sub_cancel' (by omega)]⟩
        have hbx : (MulAction.orbitRel (Subgroup.zpowers q) α) b x := by
          rcases (horb_x_p b).mp hb with ⟨i, hik, rfl⟩
          by_cases him : i < m
          · exact (orbitRel_iff_exists_iterate q _ _).mpr
              ⟨i, by rw [hq_iter_x, Nat.mod_eq_of_lt him]⟩
          · exfalso
            apply hu₂
            apply Quotient.sound
            exact (orbitRel_iff_exists_iterate q _ _).mpr
              ⟨i - m, by rw [hq_iter_y, Nat.mod_eq_of_lt (by omega : i - m < k - m),
                Nat.add_sub_cancel' (by omega)]⟩
        exact Quotient.sound ((MulAction.orbitRel (Subgroup.zpowers q) α).trans hax
          ((MulAction.orbitRel (Subgroup.zpowers q) α).symm hbx))
      · have hb : ¬ (MulAction.orbitRel (Subgroup.zpowers p) α) b x := fun hbx =>
          ha ((MulAction.orbitRel (Subgroup.zpowers p) α).trans hab_p hbx)
        rcases (orbitRel_iff_exists_iterate p a b).mp hab_p with ⟨n, rfl⟩
        apply Quotient.sound
        exact (orbitRel_iff_exists_iterate q _ _).mpr ⟨n, hq_iter_outside b hb n⟩
    · intro v
      refine Quotient.inductionOn v fun a => ?_
      by_cases ha : (MulAction.orbitRel (Subgroup.zpowers p) α) a x
      · refine ⟨⟨Quotient.mk _ x, ?_⟩, ?_⟩
        · intro heq
          exact hxy_diff_q ((MulAction.orbitRel (Subgroup.zpowers q) α).symm (Quotient.exact heq))
        · exact Quotient.sound ((MulAction.orbitRel (Subgroup.zpowers p) α).symm ha)
      · refine ⟨⟨Quotient.mk _ a, ?_⟩, rfl⟩
        intro heq
        have hay_q : (MulAction.orbitRel (Subgroup.zpowers q) α) a y := Quotient.exact heq
        have hay_p := hq_sub_p a y hay_q
        exact ha ((MulAction.orbitRel (Subgroup.zpowers p) α).trans hay_p
          ((MulAction.orbitRel (Subgroup.zpowers p) α).symm hsame))
  unfold permCycleCount
  have hcard : Fintype.card Qq = Fintype.card { u : Qq // u ≠ qy } + 1 := by
    have hcomp := Fintype.card_subtype_compl (fun u : Qq => u = qy)
    have h1 : Fintype.card { u : Qq // u = qy } = 1 := Fintype.card_unique
    have h2 : Fintype.card { u : Qq // ¬ u = qy } = Fintype.card { u : Qq // u ≠ qy } := rfl
    have hpos : 1 ≤ Fintype.card Qq := Fintype.card_pos_iff.mpr ⟨qy⟩
    omega
  rw [hcard, hbi]

/-- Multiplying on the left by `Equiv.swap x y` when `x, y` are in different `p`-orbits
merges their cycles into one, decreasing `permCycleCount` by `1`. -/
private lemma permCycleCount_swap_mul_of_diff_orbit {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {x y : α} (hne : x ≠ y)
    (hdiff : ¬ (MulAction.orbitRel (Subgroup.zpowers p) α) x y) :
    permCycleCount (Equiv.swap x y * p) + 1 = permCycleCount p := by
  classical
  set q : Equiv.Perm α := Equiv.swap x y * p
  have hx_ex := exists_pos_iterate_eq_self p x
  let k := Nat.find hx_ex
  have hk_pos : 0 < k := (Nat.find_spec hx_ex).1
  have hk_eq : p^[k] x = x := (Nat.find_spec hx_ex).2
  have hk_min : ∀ i, 0 < i → i < k → p^[i] x ≠ x := fun i hi0 hik h =>
    Nat.find_min hx_ex hik ⟨hi0, h⟩
  have hiter : ∀ i ≤ k - 1, q^[i] x = p^[i] x := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      change Equiv.swap x y (p (p^[i] x)) = p (p^[i] x)
      rw [← Function.iterate_succ_apply' p i x]
      have h1 : p^[i + 1] x ≠ x := hk_min (i + 1) (by omega) (by omega)
      have h2 : p^[i + 1] x ≠ y := by
        intro hy
        apply hdiff
        have hsym : (MulAction.orbitRel (Subgroup.zpowers p) α) y x :=
          (orbitRel_iff_exists_iterate p y x).mpr ⟨i + 1, hy⟩
        exact (MulAction.orbitRel (Subgroup.zpowers p) α).symm hsym
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hqk : q^[k] x = y := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, Function.iterate_succ_apply', hiter (k - 1) (le_refl _)]
    change Equiv.swap x y (p (p^[k - 1] x)) = y
    rw [← Function.iterate_succ_apply' p (k - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos,
      hk_eq, Equiv.swap_apply_left]
  have hsame_q : (MulAction.orbitRel (Subgroup.zpowers q) α) x y :=
    (MulAction.orbitRel (Subgroup.zpowers q) α).symm
      ((orbitRel_iff_exists_iterate q y x).mpr ⟨k, hqk⟩)
  have hsq : Equiv.swap x y * q = p := by
    simp [q, ← mul_assoc]
  have := permCycleCount_swap_mul_of_same_orbit q hne hsame_q
  rw [hsq] at this
  exact this.symm

/-- Fundamental parity relation: `(-1)^(card α + permCycleCount p) = sign p`. -/
lemma neg_one_pow_card_add_permCycleCount {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) :
    (-1 : ℤ) ^ (Fintype.card α + permCycleCount p) = (Equiv.Perm.sign p : ℤ) := by
  induction p using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : permCycleCount (1 : Equiv.Perm α) = Fintype.card α := by
      classical
      unfold permCycleCount
      refine Fintype.card_congr
        { toFun := Quotient.lift id fun a b h => by
            rcases (orbitRel_iff_exists_iterate (1 : Equiv.Perm α) a b).mp h with ⟨k, hk⟩
            simpa using hk.symm
          invFun := Quotient.mk _
          left_inv := fun q => Quotient.inductionOn q fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, map_one, Units.val_one, ← two_mul, pow_mul]
    norm_num
  | swap_mul p x y hne ih =>
    rw [map_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul, ← ih]
    by_cases hsame : (MulAction.orbitRel (Subgroup.zpowers p) α) x y
    · rw [permCycleCount_swap_mul_of_same_orbit p hne hsame, ← add_assoc, pow_succ]
      ring
    · have hdec := permCycleCount_swap_mul_of_diff_orbit p hne hsame
      rw [← hdec, ← add_assoc, pow_succ]
      ring

/-- Number of `p`-invariant colorings `α → Fin d` is `d ^ permCycleCount p`. -/
lemma card_invariant_colorings {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (d : ℕ) :
    (Finset.univ.filter fun c : α → Fin d => ∀ a, c (p a) = c a).card =
      d ^ permCycleCount p := by
  classical
  have hbi : Fintype.card { c : α → Fin d // ∀ a, c (p a) = c a } =
      Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers p) α) → Fin d) := by
    refine Fintype.card_congr
      { toFun := fun c => Quotient.lift c.1 fun a b hab => by
          rcases (orbitRel_iff_exists_iterate p a b).mp hab with ⟨k, rfl⟩
          have hiter : ∀ n : ℕ, c.1 (p^[n] b) = c.1 b := by
            intro n; induction n with
            | zero => rfl
            | succ n ih => rw [Function.iterate_succ_apply', c.2, ih]
          exact hiter k
        invFun := fun f => ⟨fun a => f (Quotient.mk _ a), fun a => by
          apply congrArg f
          apply Quotient.sound
          exact (orbitRel_iff_exists_iterate p (p a) a).mpr ⟨1, rfl⟩⟩
        left_inv := fun c => by ext a; rfl
        right_inv := fun f => by ext q; refine Quotient.inductionOn q fun _ => rfl }
  rw [← Fintype.card_subtype, hbi, Fintype.card_fun, Fintype.card_fin]
  rfl

/-- Cycle count of a permutation on a disjoint sum of two invariant sets equals the sum
of the cycle counts on each part. -/
lemma permCycleCount_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    (p : Equiv.Perm α) (q : Equiv.Perm β) :
    permCycleCount (Equiv.sumCongr p q) = permCycleCount p + permCycleCount q := by
  classical
  unfold permCycleCount
  rw [← Fintype.card_sum]
  have hiter : ∀ (n : ℕ) (x : α), (Equiv.sumCongr p q)^[n] (Sum.inl x) = Sum.inl (p^[n] x) := by
    intro n x; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
  have hiterR : ∀ (n : ℕ) (y : β), (Equiv.sumCongr p q)^[n] (Sum.inr y) = Sum.inr (q^[n] y) := by
    intro n y; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
  refine Fintype.card_congr
    { toFun := Quotient.lift
        (fun s : α ⊕ β => match s with
          | Sum.inl a => Sum.inl (Quotient.mk _ a)
          | Sum.inr b => Sum.inr (Quotient.mk _ b))
        (fun s₁ s₂ h => by
          rcases (orbitRel_iff_exists_iterate _ _ _).mp h with ⟨n, hn⟩
          cases s₁ <;> cases s₂
          · rw [hiter] at hn
            have hinj := Sum.inl.inj hn
            exact congrArg Sum.inl (Quotient.sound ((orbitRel_iff_exists_iterate p _ _).mpr ⟨n, hinj⟩))
          · rw [hiterR] at hn; cases hn
          · rw [hiter] at hn; cases hn
          · rw [hiterR] at hn
            have hinj := Sum.inr.inj hn
            exact congrArg Sum.inr (Quotient.sound ((orbitRel_iff_exists_iterate q _ _).mpr ⟨n, hinj⟩)))
      invFun := fun s => match s with
        | Sum.inl u => Quotient.lift (fun a => Quotient.mk _ (Sum.inl a))
            (fun a₁ a₂ h => by
              rcases (orbitRel_iff_exists_iterate p _ _).mp h with ⟨n, rfl⟩
              exact Quotient.sound ((orbitRel_iff_exists_iterate _ _ _).mpr ⟨n, hiter n a₂⟩)) u
        | Sum.inr v => Quotient.lift (fun b => Quotient.mk _ (Sum.inr b))
            (fun b₁ b₂ h => by
              rcases (orbitRel_iff_exists_iterate q _ _).mp h with ⟨n, rfl⟩
              exact Quotient.sound ((orbitRel_iff_exists_iterate _ _ _).mpr ⟨n, hiterR n b₂⟩)) v
      left_inv := fun u => Quotient.inductionOn u fun s => by cases s <;> rfl
      right_inv := fun s => by
        cases s with
        | inl u => refine Quotient.inductionOn u fun _ => rfl
        | inr v => refine Quotient.inductionOn v fun _ => rfl }

/-- First-return permutation cycle count: if `p : Equiv.Perm α` on a finite type and every orbit
meets `{x // P x}`, and `q : Equiv.Perm {x // P x}` is the first-return map of `p` on `{x // P x}`,
then `permCycleCount q = permCycleCount p`. -/
lemma permCycleCount_firstReturn {α : Type*} [Fintype α]
    (p : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (hmeet : ∀ x : α, ∃ k : ℕ, P (p^[k] x))
    (q : Equiv.Perm { x : α // P x })
    (hq : ∀ a : { x : α // P x }, ∃ r : ℕ, 0 < r ∧ (q a).1 = p^[r] a.1 ∧
      ∀ j, 0 < j → j < r → ¬ P (p^[j] a.1)) :
    permCycleCount q = permCycleCount p := by
  classical
  have hstep_p : ∀ a : { x : α // P x },
      (MulAction.orbitRel (Subgroup.zpowers p) α) (q a).1 a.1 := by
    intro a
    rcases hq a with ⟨r, _, hr, _⟩
    exact (orbitRel_iff_exists_iterate p _ _).mpr ⟨r, hr.symm⟩
  have hq_to_p : ∀ a b : { x : α // P x },
      (MulAction.orbitRel (Subgroup.zpowers q) _) a b →
      (MulAction.orbitRel (Subgroup.zpowers p) α) a.1 b.1 := by
    intro a b hab
    rcases (orbitRel_iff_exists_iterate q a b).mp hab with ⟨n, rfl⟩
    have hiter : ∀ k : ℕ, (MulAction.orbitRel (Subgroup.zpowers p) α) (q^[k] b).1 b.1 := by
      intro k
      induction k with
      | zero => exact (MulAction.orbitRel (Subgroup.zpowers p) α).refl b.1
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (MulAction.orbitRel (Subgroup.zpowers p) α).trans (hstep_p (q^[k] b)) ih
    exact hiter n
  have hp_to_q : ∀ (n : ℕ) (a b : { x : α // P x }),
      p^[n] b.1 = a.1 → (MulAction.orbitRel (Subgroup.zpowers q) _) a b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hn
      by_cases hn0 : n = 0
      · subst hn0
        have heq : b = a := Subtype.ext hn
        subst heq
        exact (MulAction.orbitRel (Subgroup.zpowers q) _).refl b
      · rcases hq b with ⟨r, hr0, hr_eq, hr_min⟩
        have hrle : r ≤ n := by
          by_contra hgt
          exact hr_min n (by omega) (by omega) (hn ▸ a.2)
        have hrem : p^[n - r] (q b).1 = a.1 := by
          rw [hr_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hrle, hn]
        have h1 := ih (n - r) (by omega) a (q b) hrem
        have h2 : (MulAction.orbitRel (Subgroup.zpowers q) _) (q b) b :=
          (orbitRel_iff_exists_iterate q _ _).mpr ⟨1, rfl⟩
        exact (MulAction.orbitRel (Subgroup.zpowers q) _).trans h1 h2
  let f : Quotient (MulAction.orbitRel (Subgroup.zpowers q) _) →
      Quotient (MulAction.orbitRel (Subgroup.zpowers p) α) :=
    Quotient.lift (fun a => Quotient.mk _ a.1) fun a b h => Quotient.sound (hq_to_p a b h)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u₁ u₂ heq
      refine Quotient.inductionOn₂ u₁ u₂ (fun a b h => ?_) heq
      rcases (orbitRel_iff_exists_iterate p a.1 b.1).mp (Quotient.exact h) with ⟨n, hn⟩
      exact Quotient.sound (hp_to_q n a b hn)
    · intro v
      refine Quotient.inductionOn v fun x => ?_
      rcases hmeet x with ⟨k, hk⟩
      refine ⟨Quotient.mk _ ⟨p^[k] x, hk⟩, ?_⟩
      exact Quotient.sound ((orbitRel_iff_exists_iterate p _ _).mpr ⟨k, rfl⟩)
  unfold permCycleCount
  exact Fintype.card_congr (Equiv.ofBijective f hf_bij)

/-! ### Part 2: Multidigraph Isomorphism & Regularity Basics -/

/-- Number of arcs of a `d`-regular multidigraph is `|V| * d`. -/
lemma card_arcs_of_isRegular {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (d : ℕ) (hreg : IsRegular H d) :
    Fintype.card H.Arc = Fintype.card V * d := by
  have hpart : (Finset.univ : Finset H.Arc).card =
      ∑ v : V, (Finset.univ.filter fun a : H.Arc => H.head a = v).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro u _ v _ hne
      exact Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
        hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  rw [← Finset.card_univ, hpart]
  simp_rw [hreg.1, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- An isomorphism of multidigraphs preserves the circuit partition polynomial. -/
lemma circuitPoly_eq_of_equiv {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    (H₁ : Multidigraph V₁) (H₂ : Multidigraph V₂)
    (eV : V₁ ≃ V₂) (eA : H₁.Arc ≃ H₂.Arc)
    (htail : ∀ a, H₂.tail (eA a) = eV (H₁.tail a))
    (hhead : ∀ a, H₂.head (eA a) = eV (H₁.head a)) :
    circuitPoly H₁ = circuitPoly H₂ := by
  classical
  let eTS : TransitionSystem H₁ ≃ TransitionSystem H₂ :=
    { toFun := fun π v₂ =>
        { toFun := fun b =>
            let a : inArcs H₁ (eV.symm v₂) := ⟨eA.symm b.1, by
              apply eV.injective; rw [← hhead, eA.apply_symm_apply, b.2, eV.apply_symm_apply]⟩
            ⟨eA (π (eV.symm v₂) a).1, by rw [htail, (π (eV.symm v₂) a).2, eV.apply_symm_apply]⟩
          invFun := fun b =>
            let a : outArcs H₁ (eV.symm v₂) := ⟨eA.symm b.1, by
              apply eV.injective; rw [← htail, eA.apply_symm_apply, b.2, eV.apply_symm_apply]⟩
            ⟨eA ((π (eV.symm v₂)).symm a).1, by
              rw [hhead, ((π (eV.symm v₂)).symm a).2, eV.apply_symm_apply]⟩
          left_inv := fun b => by apply Subtype.ext; simp
          right_inv := fun b => by apply Subtype.ext; simp }
      invFun := fun π₂ v₁ =>
        { toFun := fun a =>
            let b : inArcs H₂ (eV v₁) := ⟨eA a.1, by rw [hhead, a.2]⟩
            ⟨eA.symm (π₂ (eV v₁) b).1, by
              apply eV.injective; rw [← htail, eA.apply_symm_apply, (π₂ (eV v₁) b).2]⟩
          invFun := fun a =>
            let b : outArcs H₂ (eV v₁) := ⟨eA a.1, by rw [htail, a.2]⟩
            ⟨eA.symm ((π₂ (eV v₁)).symm b).1, by
              apply eV.injective; rw [← hhead, eA.apply_symm_apply, ((π₂ (eV v₁)).symm b).2]⟩
          left_inv := fun a => by apply Subtype.ext; simp
          right_inv := fun a => by apply Subtype.ext; simp }
      left_inv := fun π => by
        funext v₁; apply Equiv.ext; intro a; apply Subtype.ext
        have hsub : ∀ {u : V₁} (hu : eV.symm (eV v₁) = u) (ha : H₁.head a.1 = u),
            (π u ⟨a.1, ha⟩).1 = (π (eV.symm (eV v₁)) ⟨a.1, by rw [hu]; exact ha⟩).1 := by
          intro u hu ha; subst hu; rfl
        simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        exact (hsub (eV.symm_apply_apply v₁) a.2).symm
      right_inv := fun π₂ => by
        funext v₂; apply Equiv.ext; intro b; apply Subtype.ext
        have hsub : ∀ {u : V₂} (hu : eV (eV.symm v₂) = u) (hb : H₂.head b.1 = u),
            (π₂ u ⟨b.1, hb⟩).1 = (π₂ (eV (eV.symm v₂)) ⟨b.1, by rw [hu]; exact hb⟩).1 := by
          intro u hu hb; subst hu; rfl
        simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply]
        exact (hsub (eV.apply_symm_apply v₂) b.2).symm }
  have hcyc : ∀ π : TransitionSystem H₁, cycCount H₂ (eTS π) = cycCount H₁ π := by
    intro π
    unfold cycCount
    have hperm : arcPerm H₂ (eTS π) = eA.permCongr (arcPerm H₁ π) := by
      apply Equiv.ext; intro b
      change eA (π (eV.symm (H₂.head b)) ⟨eA.symm b, _⟩).1 =
        eA (π (H₁.head (eA.symm b)) ⟨eA.symm b, rfl⟩).1
      congr 1
      have hv : eV.symm (H₂.head b) = H₁.head (eA.symm b) := by
        apply eV.injective; rw [eV.apply_symm_apply, ← hhead, eA.apply_symm_apply]
      have hsub : ∀ {u : V₁} (hu : eV.symm (H₂.head b) = u) (hb' : H₁.head (eA.symm b) = u),
          (π (eV.symm (H₂.head b)) ⟨eA.symm b, by rw [hu]; exact hb'⟩).1 =
          (π u ⟨eA.symm b, hb'⟩).1 := by
        intro u hu hb'; subst hu; rfl
      exact hsub hv rfl
    rw [hperm, permCycleCount_equivCongr]
  unfold circuitPoly
  refine Fintype.sum_equiv eTS _ _ fun π => ?_
  rw [hcyc π]

/-- `ofMatrix M` has adjacency matrix `M`. -/
lemma adjMatrix_ofMatrix {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℕ) :
    adjMatrix (ofMatrix M) = M := by
  ext u v
  change (Finset.univ.filter fun a : (ofMatrix M).Arc =>
    (ofMatrix M).tail a = u ∧ (ofMatrix M).head a = v).card = M u v
  have hbi : (Finset.univ.filter fun a : (ofMatrix M).Arc =>
      (ofMatrix M).tail a = u ∧ (ofMatrix M).head a = v).card =
      Fintype.card (Fin (M u v)) := by
    refine Finset.card_bij
      (fun a ha => by
        have h1 := (Finset.mem_filter.mp ha).2
        exact h1.1 ▸ h1.2 ▸ a.2.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ heq
      rcases a₁ with ⟨u₁, v₁, k₁⟩
      rcases a₂ with ⟨u₂, v₂, k₂⟩
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      dsimp [ofMatrix] at h1 h2 heq
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      have hk : k₁ = k₂ := heq
      rw [hk]
    · intro k _
      exact ⟨⟨u, v, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩
  rw [hbi, Fintype.card_fin]

/-- Any multidigraph `H` is isomorphic to `ofMatrix (adjMatrix H)`, hence has the same
circuit partition polynomial. -/
lemma circuitPoly_eq_ofMatrix {V : Type} [Fintype V] [DecidableEq V] (H : Multidigraph V) :
    circuitPoly H = circuitPoly (ofMatrix (adjMatrix H)) := by
  classical
  have eFiber : ∀ u v : V, { a : H.Arc // H.tail a = u ∧ H.head a = v } ≃ Fin (adjMatrix H u v) :=
    fun u v => Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype]; rfl)
  let eA : H.Arc ≃ (ofMatrix (adjMatrix H)).Arc :=
    { toFun := fun a => ⟨H.tail a, H.head a, eFiber (H.tail a) (H.head a) ⟨a, rfl, rfl⟩⟩
      invFun := fun b => ((eFiber b.1 b.2.1).symm b.2.2).1
      left_inv := fun a => by
        dsimp
        exact congrArg Subtype.val ((eFiber (H.tail a) (H.head a)).symm_apply_apply ⟨a, rfl, rfl⟩)
      right_inv := fun ⟨u, v, k⟩ => by
        dsimp
        have hspec := ((eFiber u v).symm k).2
        have hsub : ∀ {u' v' : V} (hu : u' = u) (hv : v' = v)
            (a : { a : H.Arc // H.tail a = u' ∧ H.head a = v' }),
            (⟨u', v', eFiber u' v' a⟩ : (ofMatrix (adjMatrix H)).Arc) =
              ⟨u, v, eFiber u v ⟨a.1, hu ▸ a.2.1, hv ▸ a.2.2⟩⟩ := by
          intro u' v' hu hv a; subst hu; subst hv; rfl
        rw [hsub hspec.1 hspec.2 ⟨((eFiber u v).symm k).1, rfl, rfl⟩]
        exact congrArg (fun x => (⟨u, v, x⟩ : (ofMatrix (adjMatrix H)).Arc))
          ((eFiber u v).apply_symm_apply k) }
  exact circuitPoly_eq_of_equiv H (ofMatrix (adjMatrix H)) (Equiv.refl V) eA
    (fun _ => rfl) (fun _ => rfl)

/-- Unfolding `circuitPoly H` with any `Fintype (TransitionSystem H)` instance without `whnf` blowup. -/
lemma circuitPoly_eq_sum {V : Type} [Fintype V] (H : Multidigraph V)
    [Fintype (TransitionSystem H)] :
    circuitPoly H = ∑ π : TransitionSystem H, Polynomial.X ^ (cycCount H π) := by
  unfold circuitPoly
  convert rfl

/-- Evaluating `circuitPoly H` at `-d` equals `circuitEval (adjMatrix H) d`. -/
lemma circuitPoly_eval_eq_circuitEval {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (d : ℕ) :
    (circuitPoly H).eval (-(d : ℤ)) = circuitEval (adjMatrix H) d := by
  unfold circuitEval
  rw [circuitPoly_eq_ofMatrix]

/-- `IsRegular` depends only on the adjacency matrix (column sums and row sums equal `d`). -/
lemma isRegular_iff_adjMatrix {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (d : ℕ) :
    IsRegular H d ↔
      (∀ v : V, ∑ u : V, adjMatrix H u v = d) ∧ (∀ u : V, ∑ v : V, adjMatrix H u v = d) := by
  have hin : ∀ v : V, (Finset.univ.filter fun a : H.Arc => H.head a = v).card =
      ∑ u : V, adjMatrix H u v := by
    intro v
    simp only [adjMatrix, Matrix.of_apply]
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro u₁ _ u₂ _ hne
      exact Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
        hne ((Finset.mem_filter.mp ha₁).2.1.symm.trans (Finset.mem_filter.mp ha₂).2.1)
  have hout : ∀ u : V, (Finset.univ.filter fun a : H.Arc => H.tail a = u).card =
      ∑ v : V, adjMatrix H u v := by
    intro u
    simp only [adjMatrix, Matrix.of_apply]
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
        hne ((Finset.mem_filter.mp ha₁).2.2.symm.trans (Finset.mem_filter.mp ha₂).2.2)
  simp only [IsRegular, hin, hout]

/-! ### Part 3: Lemma 3.1 (`lem_3_1_quad_fact`) and Lemma 3.2 (`lem_3_2_quad_latin`) -/

/-- Monomial `(u, σ u) ↦ 1` corresponding to a permutation `σ : Equiv.Perm V`. -/
private noncomputable def permMonomial {V : Type} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) : (V × V) →₀ ℕ :=
  ∑ u : V, Finsupp.single (u, σ u) 1

private lemma permMonomial_apply {V : Type} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (u v : V) :
    permMonomial σ (u, v) = if σ u = v then 1 else 0 := by
  unfold permMonomial
  rw [Finsupp.finsetSum_apply]
  have h1 : ∀ u' : V, (Finsupp.single (u', σ u') 1 : (V × V) →₀ ℕ) (u, v) =
      if u' = u then (if σ u' = v then 1 else 0) else 0 := by
    intro u'
    rw [Finsupp.single_apply]
    by_cases hu : u' = u
    · subst hu
      by_cases hv : σ u' = v
      · subst hv; simp
      · have hne : (u', σ u') ≠ (u', v) := fun h => hv (Prod.mk.inj h).2
        simp [hne, hv]
    · have hne : (u', σ u') ≠ (u, v) := fun h => hu (Prod.mk.inj h).1
      simp [hne, hu]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

section
open Classical

/-- Explicit expansion of `detPowCoeff M d` as a signed sum over `d`-tuples of permutations
whose multiplicity matrix equals `M`. -/
lemma detPowCoeff_eq_sum {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℕ) (d : ℕ) :
    detPowCoeff M d =
      ∑ σ : Fin d → Equiv.Perm V,
        if (∀ u v : V, (Finset.univ.filter fun k : Fin d => σ k u = v).card = M u v)
        then ∏ k : Fin d, (Equiv.Perm.sign (σ k) : ℤ) else 0 := by
  classical
  unfold detPowCoeff
  have hdet : (genericMatrix V).det =
      ∑ τ : Equiv.Perm V,
        MvPolynomial.monomial (permMonomial τ) (Equiv.Perm.sign τ : ℤ) := by
    rw [Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm V)) _ _ fun τ => ?_
    have hsign : Equiv.Perm.sign τ⁻¹ = Equiv.Perm.sign τ := by
      rw [map_inv, Int.units_inv_eq_self]
    have hprod : (∏ u : V, (genericMatrix V) (τ u) u) =
        MvPolynomial.monomial (permMonomial τ⁻¹) (1 : ℤ) := by
      have hreindex : (∏ u : V, (genericMatrix V) (τ u) u) =
          ∏ u : V, MvPolynomial.monomial (Finsupp.single (u, τ⁻¹ u) 1) (1 : ℤ) := by
        refine Fintype.prod_equiv τ _ _ fun u => ?_
        simp [genericMatrix, MvPolynomial.X]
      rw [hreindex]
      have hmon_prod : ∀ (s : Finset V) (f : V → (V × V) →₀ ℕ),
          ∏ u ∈ s, MvPolynomial.monomial (f u) (1 : ℤ) =
            MvPolynomial.monomial (∑ u ∈ s, f u) (1 : ℤ) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, one_mul]
      exact hmon_prod Finset.univ (fun u => Finsupp.single (u, τ⁻¹ u) 1)
    change (Equiv.Perm.sign τ : ℤ) • (∏ u : V, (genericMatrix V) (τ u) u) =
      MvPolynomial.monomial (permMonomial τ⁻¹) (Equiv.Perm.sign τ⁻¹ : ℤ)
    rw [hprod, hsign, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hpow : (genericMatrix V).det ^ d =
      ∑ σ : Fin d → Equiv.Perm V,
        MvPolynomial.monomial (∑ k : Fin d, permMonomial (σ k))
          (∏ k : Fin d, (Equiv.Perm.sign (σ k) : ℤ)) := by
    have hprod_const : (genericMatrix V).det ^ d = ∏ _k : Fin d, (genericMatrix V).det := by
      simp
    rw [hprod_const, hdet, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hmon_prod : ∀ (s : Finset (Fin d)) (f : Fin d → (V × V) →₀ ℕ) (c : Fin d → ℤ),
        ∏ k ∈ s, MvPolynomial.monomial (f k) (c k) =
          MvPolynomial.monomial (∑ k ∈ s, f k) (∏ k ∈ s, c k) := by
      intro s f c
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
          MvPolynomial.monomial_mul]
    exact hmon_prod Finset.univ (fun k => permMonomial (σ k))
      (fun k => (Equiv.Perm.sign (σ k) : ℤ))
  rw [hpow, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MvPolynomial.coeff_monomial]
  have heq_iff : (∑ k : Fin d, permMonomial (σ k)) = matMonomial M ↔
      ∀ u v : V, (Finset.univ.filter fun k : Fin d => σ k u = v).card = M u v := by
    constructor
    · intro h u v
      have h1 := congrArg (fun f : (V × V) →₀ ℕ => f (u, v)) h
      rw [crowdsharp_finsupp_sum_apply] at h1
      simp_rw [permMonomial_apply] at h1
      rw [Finset.sum_boole] at h1
      simpa [matMonomial] using h1
    · intro h
      ext ⟨u, v⟩
      rw [crowdsharp_finsupp_sum_apply]
      simp_rw [permMonomial_apply]
      rw [Finset.sum_boole]
      simpa [matMonomial] using h u v
  by_cases hc : (∑ k : Fin d, permMonomial (σ k)) = matMonomial M
  · rw [if_pos hc, if_pos (heq_iff.mp hc)]
  · rw [if_neg hc, if_neg (fun h => hc (heq_iff.mpr h))]

end

/-- **Lemma 3.1**: For any `d`-regular multidigraph `H` on `V`,
`j(H; -d) = (-1)^(N d) (∏_{u, v} M_{uv}!) [x^M] det(X)^d`. -/
theorem lem_3_1_quad_fact_proved {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (d : ℕ) (hreg : IsRegular H d) :
    (circuitPoly H).eval (-(d : ℤ)) =
      (-1 : ℤ) ^ (Fintype.card V * d) *
        (∏ u : V, ∏ v : V, ((adjMatrix H u v).factorial : ℤ)) *
        detPowCoeff (adjMatrix H) d := by
  classical
  have hcards : Fintype.card H.Arc = Fintype.card V * d := card_arcs_of_isRegular H d hreg
  have hsign_sq : (-1 : ℤ) ^ (Fintype.card V * d) * (-1 : ℤ) ^ (Fintype.card V * d) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  -- Multiply both sides by (-1)^(N * d) and show equality
  suffices hmain :
      (-1 : ℤ) ^ (Fintype.card V * d) * (circuitPoly H).eval (-(d : ℤ)) =
        (∏ u : V, ∏ v : V, ((adjMatrix H u v).factorial : ℤ)) * detPowCoeff (adjMatrix H) d by
    calc (circuitPoly H).eval (-(d : ℤ))
        = ((-1 : ℤ) ^ (Fintype.card V * d) * (-1 : ℤ) ^ (Fintype.card V * d)) *
            (circuitPoly H).eval (-(d : ℤ)) := by rw [hsign_sq, one_mul]
      _ = (-1 : ℤ) ^ (Fintype.card V * d) *
            ((-1 : ℤ) ^ (Fintype.card V * d) * (circuitPoly H).eval (-(d : ℤ))) := by ring
      _ = (-1 : ℤ) ^ (Fintype.card V * d) *
            ((∏ u : V, ∏ v : V, ((adjMatrix H u v).factorial : ℤ)) *
              detPowCoeff (adjMatrix H) d) := by rw [hmain]
      _ = (-1 : ℤ) ^ (Fintype.card V * d) *
            (∏ u : V, ∏ v : V, ((adjMatrix H u v).factorial : ℤ)) *
            detPowCoeff (adjMatrix H) d := by ring
  -- Step 1: Expand LHS as double sum over (π, c) and swap sums
  have hLHS :
      (-1 : ℤ) ^ (Fintype.card V * d) * (circuitPoly H).eval (-(d : ℤ)) =
        ∑ c : H.Arc → Fin d,
          ∑ π : TransitionSystem H,
            if (∀ a : H.Arc, c (arcPerm H π a) = c a) then
              (Equiv.Perm.sign (arcPerm H π) : ℤ) else 0 := by
    rw [circuitPoly_eq_sum H, Polynomial.eval_finsetSum, Finset.mul_sum]
    have hterm : ∀ π : TransitionSystem H,
        (-1 : ℤ) ^ (Fintype.card V * d) * (Polynomial.X ^ cycCount H π).eval (-(d : ℤ)) =
          ∑ c : H.Arc → Fin d,
            if (∀ a : H.Arc, c (arcPerm H π a) = c a) then
              (Equiv.Perm.sign (arcPerm H π) : ℤ) else 0 := by
      intro π
      rw [Polynomial.eval_pow, Polynomial.eval_X,
        show -(d : ℤ) = (-1 : ℤ) * (d : ℤ) by ring, mul_pow, ← mul_assoc,
        ← pow_add, ← hcards, cycCount, neg_one_pow_card_add_permCycleCount]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_invariant_colorings (arcPerm H π) d, Nat.cast_pow, mul_comm]
    rw [Finset.sum_congr rfl fun π _ => hterm π]
    exact Finset.sum_comm
  rw [hLHS]
  -- Step 2: Define proper colorings (every vertex has exactly 1 in-arc and 1 out-arc of each color)
  let IsProper (c : H.Arc → Fin d) : Prop :=
    ∀ v : V, ∀ k : Fin d,
      (Finset.univ.filter fun a : inArcs H v => c a.1 = k).card = 1 ∧
      (Finset.univ.filter fun a : outArcs H v => c a.1 = k).card = 1
  -- Step 3: Improper colorings cancel to 0 via transposition involution
  have himproper_zero : ∀ c : H.Arc → Fin d, ¬ IsProper c →
      (∑ π : TransitionSystem H,
        if (∀ a : H.Arc, c (arcPerm H π a) = c a) then
          (Equiv.Perm.sign (arcPerm H π) : ℤ) else 0) = 0 := by
    intro c hnot
    by_cases hex : ∃ π₀ : TransitionSystem H, ∀ a : H.Arc, c (arcPerm H π₀ a) = c a
    · rcases hex with ⟨π₀, hπ₀⟩
      have hcinv_iff : ∀ π : TransitionSystem H,
          (∀ a : H.Arc, c (arcPerm H π a) = c a) ↔
          (∀ (v : V) (e : inArcs H v), c (π v e).1 = c e.1) := by
        intro π
        constructor
        · intro h v ⟨a, ha⟩
          subst ha; exact h a
        · intro h a
          exact h (H.head a) ⟨a, rfl⟩
      have hcard_eq : ∀ (v : V) (k : Fin d),
          (Finset.univ.filter fun a : inArcs H v => c a.1 = k).card =
          (Finset.univ.filter fun a : outArcs H v => c a.1 = k).card := by
        intro v k
        refine Finset.card_bij (fun e _ => π₀ v e) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          rw [(hcinv_iff π₀).mp hπ₀ v e, he]
        · intro e₁ _ e₂ _ h; exact (π₀ v).injective h
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨(π₀ v).symm b, ?_, (π₀ v).apply_symm_apply b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := (hcinv_iff π₀).mp hπ₀ v ((π₀ v).symm b)
          rw [(π₀ v).apply_symm_apply, hb] at this
          exact this.symm
      -- Find (v₀, k₀) with at least 2 outgoing arcs of color k₀
      have hex_ge2 : ∃ v₀ : V, ∃ k₀ : Fin d,
          2 ≤ (Finset.univ.filter fun a : outArcs H v₀ => c a.1 = k₀).card := by
        by_contra hle1
        push_neg at hle1
        apply hnot
        intro v k
        have hsum_d : ∑ j : Fin d,
            (Finset.univ.filter fun a : outArcs H v => c a.1 = j).card = d := by
          have hpart : (Finset.univ : Finset (outArcs H v)).card =
              ∑ j : Fin d, (Finset.univ.filter fun a : outArcs H v => c a.1 = j).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext a; simp
            · intro j₁ _ j₂ _ hne
              exact Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
                hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
          rw [← hpart, Finset.card_univ, Fintype.card_subtype]
          exact hreg.2 v
        have hle_each : ∀ j : Fin d,
            (Finset.univ.filter fun a : outArcs H v => c a.1 = j).card ≤ 1 :=
          fun j => Nat.lt_succ_iff.mp (hle1 v j)
        have heq_one : (Finset.univ.filter fun a : outArcs H v => c a.1 = k).card = 1 := by
          by_contra hne1
          have h0 : (Finset.univ.filter fun a : outArcs H v => c a.1 = k).card = 0 := by
            have := hle_each k; omega
          have hsum_lt : ∑ j : Fin d,
              (Finset.univ.filter fun a : outArcs H v => c a.1 = j).card <
              ∑ _j : Fin d, 1 := by
            refine Finset.sum_lt_sum (fun j _ => hle_each j) ⟨k, Finset.mem_univ k, by omega⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at hsum_lt
          omega
        exact ⟨by rw [hcard_eq v k, heq_one], heq_one⟩
      rcases hex_ge2 with ⟨v₀, k₀, hge2⟩
      obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ :=
        Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) hge2)
      have hcb₁ : c b₁.1 = k₀ := (Finset.mem_filter.mp hb₁).2
      have hcb₂ : c b₂.1 = k₀ := (Finset.mem_filter.mp hb₂).2
      have hne_val : b₁.1 ≠ b₂.1 := fun h => hne (Subtype.ext h)
      let Φ : TransitionSystem H ≃ TransitionSystem H :=
        { toFun := fun π v => if hv : v = v₀ then (π v).trans (Equiv.swap (hv ▸ b₁) (hv ▸ b₂)) else π v
          invFun := fun π v => if hv : v = v₀ then (π v).trans (Equiv.swap (hv ▸ b₁) (hv ▸ b₂)) else π v
          left_inv := fun π => by
            funext v; by_cases hv : v = v₀
            · subst hv; apply Equiv.ext; intro e; simp
            · simp [hv]
          right_inv := fun π => by
            funext v; by_cases hv : v = v₀
            · subst hv; apply Equiv.ext; intro e; simp
            · simp [hv] }
      have hΦ_arc : ∀ π : TransitionSystem H,
          arcPerm H (Φ π) = Equiv.swap b₁.1 b₂.1 * arcPerm H π := by
        intro π
        apply Equiv.ext; intro a
        change ((if hv : H.head a = v₀ then
          (π (H.head a)).trans (Equiv.swap (hv ▸ b₁) (hv ▸ b₂)) else π (H.head a)) ⟨a, rfl⟩).1 =
          Equiv.swap b₁.1 b₂.1 (π (H.head a) ⟨a, rfl⟩).1
        by_cases hv : H.head a = v₀
        · subst hv
          simp only [↓reduceDIte, Equiv.trans_apply]
          have hswap_val : ∀ x : outArcs H (H.head a),
              (Equiv.swap b₁ b₂ x).1 = Equiv.swap b₁.1 b₂.1 x.1 := by
            intro x
            by_cases h1 : x = b₁
            · subst h1; simp
            · by_cases h2 : x = b₂
              · subst h2; simp
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne (fun h => h1 (Subtype.ext h))
                    (fun h => h2 (Subtype.ext h))]
          exact hswap_val (π (H.head a) ⟨a, rfl⟩)
        · simp only [hv, ↓reduceDIte]
          have h1 : (π (H.head a) ⟨a, rfl⟩).1 ≠ b₁.1 := fun h => by
            have := (π (H.head a) ⟨a, rfl⟩).2
            rw [h, b₁.2] at this; exact hv this.symm
          have h2 : (π (H.head a) ⟨a, rfl⟩).1 ≠ b₂.1 := fun h => by
            have := (π (H.head a) ⟨a, rfl⟩).2
            rw [h, b₂.2] at this; exact hv this.symm
          exact (Equiv.swap_apply_of_ne_of_ne h1 h2).symm
      have hΦ_inv : ∀ π : TransitionSystem H,
          (∀ a, c (arcPerm H (Φ π) a) = c a) ↔ (∀ a, c (arcPerm H π a) = c a) := by
        intro π
        have hswap_c : ∀ x : H.Arc, c (Equiv.swap b₁.1 b₂.1 x) = c x := by
          intro x
          by_cases h1 : x = b₁.1
          · subst h1; simp [hcb₁, hcb₂]
          · by_cases h2 : x = b₂.1
            · subst h2; simp [hcb₁, hcb₂]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp_rw [hΦ_arc, Equiv.Perm.mul_apply, hswap_c]
      set S := ∑ π : TransitionSystem H,
        if (∀ a : H.Arc, c (arcPerm H π a) = c a) then
          (Equiv.Perm.sign (arcPerm H π) : ℤ) else 0
      have hneg : S = -S := by
        calc S = ∑ π : TransitionSystem H,
              if (∀ a : H.Arc, c (arcPerm H (Φ π) a) = c a) then
                (Equiv.Perm.sign (arcPerm H (Φ π)) : ℤ) else 0 :=
              (Fintype.sum_equiv Φ _ _ (fun _ => rfl)).symm
          _ = ∑ π : TransitionSystem H,
              -(if (∀ a : H.Arc, c (arcPerm H π a) = c a) then
                (Equiv.Perm.sign (arcPerm H π) : ℤ) else 0) := by
              refine Finset.sum_congr rfl fun π _ => ?_
              by_cases hc : ∀ a : H.Arc, c (arcPerm H π a) = c a
              · rw [if_pos ((hΦ_inv π).mpr hc), if_pos hc, hΦ_arc, map_mul,
                  Equiv.Perm.sign_swap hne_val]
                simp
              · rw [if_neg (fun h => hc ((hΦ_inv π).mp h)), if_neg hc]
                simp
          _ = -S := by rw [Finset.sum_neg_distrib]
      omega
    · push_neg at hex
      exact Finset.sum_eq_zero fun π _ => if_neg (fun h => by
        rcases hex π with ⟨a, ha⟩; exact ha (h a))
  -- Step 4: Collapse the sum over c to proper colorings
  have hproper_sum :
      (∑ c : H.Arc → Fin d,
        ∑ π : TransitionSystem H,
          if (∀ a : H.Arc, c (arcPerm H π a) = c a) then
            (Equiv.Perm.sign (arcPerm H π) : ℤ) else 0) =
      ∑ c : { c : H.Arc → Fin d // IsProper c },
        ∑ π : TransitionSystem H,
          if (∀ a : H.Arc, c.1 (arcPerm H π a) = c.1 a) then
            (Equiv.Perm.sign (arcPerm H π) : ℤ) else 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype IsProper]
    have hzero : (∑ c : { c : H.Arc → Fin d // ¬ IsProper c },
        ∑ π : TransitionSystem H,
          if (∀ a : H.Arc, c.1 (arcPerm H π a) = c.1 a) then
            (Equiv.Perm.sign (arcPerm H π) : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => himproper_zero c.1 c.2
    rw [hzero, add_zero]
  rw [hproper_sum]
  -- Step 5: For each proper coloring c, extract unique π_c and tuple of permutations σ_c
  have hunique_out : ∀ (c : { c : H.Arc → Fin d // IsProper c }) (v : V) (k : Fin d),
      ∃! a : outArcs H v, c.1 a.1 = k := by
    intro c v k
    rcases Finset.card_eq_one.mp (c.2 v k).2 with ⟨a, ha⟩
    refine ⟨a, ?_, fun b hb => ?_⟩
    · have : a ∈ Finset.univ.filter (fun x : outArcs H v => c.1 x.1 = k) := by rw [ha]; simp
      exact (Finset.mem_filter.mp this).2
    · have : b ∈ ({a} : Finset (outArcs H v)) := by
        rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      exact Finset.mem_singleton.mp this
  have hunique_in : ∀ (c : { c : H.Arc → Fin d // IsProper c }) (v : V) (k : Fin d),
      ∃! a : inArcs H v, c.1 a.1 = k := by
    intro c v k
    rcases Finset.card_eq_one.mp (c.2 v k).1 with ⟨a, ha⟩
    refine ⟨a, ?_, fun b hb => ?_⟩
    · have : a ∈ Finset.univ.filter (fun x : inArcs H v => c.1 x.1 = k) := by rw [ha]; simp
      exact (Finset.mem_filter.mp this).2
    · have : b ∈ ({a} : Finset (inArcs H v)) := by
        rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      exact Finset.mem_singleton.mp this
  let outOf (c : { c : H.Arc → Fin d // IsProper c }) (v : V) (k : Fin d) : outArcs H v :=
    (hunique_out c v k).choose
  have houtOf_c : ∀ (c : { c : H.Arc → Fin d // IsProper c }) v k, c.1 (outOf c v k).1 = k :=
    fun c v k => (hunique_out c v k).choose_spec.1
  have houtOf_uniq : ∀ (c : { c : H.Arc → Fin d // IsProper c }) v k (a : outArcs H v),
      c.1 a.1 = k → a = outOf c v k := fun c v k a ha =>
    (hunique_out c v k).choose_spec.2 a ha
  let inOf (c : { c : H.Arc → Fin d // IsProper c }) (v : V) (k : Fin d) : inArcs H v :=
    (hunique_in c v k).choose
  have hinOf_c : ∀ (c : { c : H.Arc → Fin d // IsProper c }) v k, c.1 (inOf c v k).1 = k :=
    fun c v k => (hunique_in c v k).choose_spec.1
  have hinOf_uniq : ∀ (c : { c : H.Arc → Fin d // IsProper c }) v k (a : inArcs H v),
      c.1 a.1 = k → a = inOf c v k := fun c v k a ha =>
    (hunique_in c v k).choose_spec.2 a ha
  let σOf (c : { c : H.Arc → Fin d // IsProper c }) (k : Fin d) : Equiv.Perm V :=
    { toFun := fun u => H.head (outOf c u k).1
      invFun := fun v => H.tail (inOf c v k).1
      left_inv := fun u => by
        dsimp only
        have h1 : (⟨(outOf c u k).1, rfl⟩ : inArcs H (H.head (outOf c u k).1)) =
            inOf c (H.head (outOf c u k).1) k :=
          hinOf_uniq c (H.head (outOf c u k).1) k ⟨(outOf c u k).1, rfl⟩ (houtOf_c c u k)
        rw [← congrArg Subtype.val h1]
        exact (outOf c u k).2
      right_inv := fun v => by
        dsimp only
        have h1 : (⟨(inOf c v k).1, rfl⟩ : outArcs H (H.tail (inOf c v k).1)) =
            outOf c (H.tail (inOf c v k).1) k :=
          houtOf_uniq c (H.tail (inOf c v k).1) k ⟨(inOf c v k).1, rfl⟩ (hinOf_c c v k)
        rw [← congrArg Subtype.val h1]
        exact (inOf c v k).2 }
  have hinner_proper : ∀ c : { c : H.Arc → Fin d // IsProper c },
      (∑ π : TransitionSystem H,
        if (∀ a : H.Arc, c.1 (arcPerm H π a) = c.1 a) then
          (Equiv.Perm.sign (arcPerm H π) : ℤ) else 0) =
      ∏ k : Fin d, (Equiv.Perm.sign (σOf c k) : ℤ) := by
    intro c
    let πc : TransitionSystem H := fun v =>
      { toFun := fun e => outOf c v (c.1 e.1)
        invFun := fun b => inOf c v (c.1 b.1)
        left_inv := fun e => by
          dsimp only; rw [houtOf_c]; exact (hinOf_uniq c v (c.1 e.1) e rfl).symm
        right_inv := fun b => by
          dsimp only; rw [hinOf_c]; exact (houtOf_uniq c v (c.1 b.1) b rfl).symm }
    have hπc_inv : ∀ a : H.Arc, c.1 (arcPerm H πc a) = c.1 a := fun a =>
      houtOf_c c (H.head a) (c.1 a)
    have hπc_uniq : ∀ π : TransitionSystem H,
        (∀ a : H.Arc, c.1 (arcPerm H π a) = c.1 a) → π = πc := by
      intro π hπ
      funext v; apply Equiv.ext; intro e
      have h1 : c.1 (π v e).1 = c.1 e.1 := by
        rcases e with ⟨a, rfl⟩; exact hπ a
      exact houtOf_uniq c v (c.1 e.1) (π v e) h1
    have hsum1 :
        (∑ π : TransitionSystem H,
          if (∀ a : H.Arc, c.1 (arcPerm H π a) = c.1 a) then
            (Equiv.Perm.sign (arcPerm H π) : ℤ) else 0) =
        (Equiv.Perm.sign (arcPerm H πc) : ℤ) := by
      rw [Finset.sum_eq_single πc]
      · exact if_pos hπc_inv
      · intro π _ hne
        exact if_neg (fun h => hne (hπc_uniq π h))
      · intro h; exact absurd (Finset.mem_univ πc) h
    rw [hsum1]
    -- Conjugate arcPerm H πc to fiberwise (k, u) ↦ (k, σOf c k u) via a ↦ (c a, tail a)
    let eArc : H.Arc ≃ Fin d × V :=
      { toFun := fun a => (c.1 a, H.tail a)
        invFun := fun p => (outOf c p.2 p.1).1
        left_inv := fun a => by
          have := houtOf_uniq c (H.tail a) (c.1 a) ⟨a, rfl⟩ rfl
          exact (congrArg Subtype.val this).symm
        right_inv := fun ⟨k, u⟩ => Prod.ext (houtOf_c c u k) (outOf c u k).2 }
    let fiberP : Equiv.Perm (Fin d × V) :=
      { toFun := fun p => (p.1, σOf c p.1 p.2)
        invFun := fun p => (p.1, (σOf c p.1).symm p.2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp }
    have hconj : eArc.permCongr (arcPerm H πc) = fiberP := by
      apply Equiv.ext; rintro ⟨k, u⟩
      apply Prod.ext
      · change c.1 (arcPerm H πc (outOf c u k).1) = k
        rw [hπc_inv, houtOf_c]
      · change H.tail (arcPerm H πc (outOf c u k).1) = H.head (outOf c u k).1
        exact (outOf c (H.head (outOf c u k).1) (c.1 (outOf c u k).1)).2
    have hsign_eq : Equiv.Perm.sign (arcPerm H πc) = Equiv.Perm.sign fiberP := by
      rw [← hconj, Equiv.Perm.sign_permCongr]
    rw [hsign_eq, sign_fiberwise (σOf c)]
    push_cast; rfl
  simp_rw [hinner_proper]
  -- Step 6: Group proper colorings by σOf c and count each fiber = ∏ u v, (M u v)!
  rw [detPowCoeff_eq_sum (adjMatrix H) d, Finset.mul_sum]
  let IsValidTuple (σ : Fin d → Equiv.Perm V) : Prop :=
    ∀ u v : V, (Finset.univ.filter fun k : Fin d => σ k u = v).card = adjMatrix H u v
  have hσ_valid : ∀ c : { c : H.Arc → Fin d // IsProper c }, IsValidTuple (σOf c) := by
    intro c u v
    refine Finset.card_bij (fun k _ => (outOf c u k).1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨(outOf c u k).2, hk⟩
    · intro k₁ _ k₂ _ heq
      have h1 := houtOf_c c u k₁
      have h2 := houtOf_c c u k₂
      rw [heq] at h1; exact h1.symm.trans h2
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨c.1 a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (⟨a, ha.1⟩ : outArcs H u) = outOf c u (c.1 a) :=
          houtOf_uniq c u (c.1 a) ⟨a, ha.1⟩ rfl
        change H.head (outOf c u (c.1 a)).1 = v
        rw [← congrArg Subtype.val h1]; exact ha.2
      · have h1 : (⟨a, ha.1⟩ : outArcs H u) = outOf c u (c.1 a) :=
          houtOf_uniq c u (c.1 a) ⟨a, ha.1⟩ rfl
        exact (congrArg Subtype.val h1).symm
  have hfiber_card : ∀ σ : Fin d → Equiv.Perm V, IsValidTuple σ →
      (Finset.univ.filter fun c : { c : H.Arc → Fin d // IsProper c } => σOf c = σ).card =
        ∏ u : V, ∏ v : V, (adjMatrix H u v).factorial := by
    intro σ hσ
    -- Bijection with ∀ u v, {a // tail a = u ∧ head a = v} ≃ {k // σ k u = v}
    let Fiber := ∀ u v : V,
      { a : H.Arc // H.tail a = u ∧ H.head a = v } ≃ { k : Fin d // σ k u = v }
    have hcard_F : Fintype.card Fiber = ∏ u : V, ∏ v : V, (adjMatrix H u v).factorial := by
      simp only [Fiber, Fintype.card_pi]
      refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
      have h1 : Fintype.card { a : H.Arc // H.tail a = u ∧ H.head a = v } = adjMatrix H u v := by
        rw [Fintype.card_subtype]; rfl
      have h2 : Fintype.card { k : Fin d // σ k u = v } = adjMatrix H u v := by
        rw [Fintype.card_subtype]; exact hσ u v
      have e1 := Fintype.equivFinOfCardEq h1
      have e2 := Fintype.equivFinOfCardEq h2
      have hcard_equiv : Fintype.card
          ({ a : H.Arc // H.tail a = u ∧ H.head a = v } ≃ { k : Fin d // σ k u = v }) =
          Fintype.card (Equiv.Perm (Fin (adjMatrix H u v))) :=
        Fintype.card_congr (Equiv.equivCongr e1 e2)
      rw [hcard_equiv, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard_F, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ u v =>
          { toFun := fun a => ⟨c.1 a.1, by
              have h1 : (⟨a.1, a.2.1⟩ : outArcs H u) = outOf c u (c.1 a.1) :=
                houtOf_uniq c u (c.1 a.1) ⟨a.1, a.2.1⟩ rfl
              rw [← hc]
              change H.head (outOf c u (c.1 a.1)).1 = v
              rw [← congrArg Subtype.val h1]; exact a.2.2⟩
            invFun := fun k => ⟨(outOf c u k.1).1, (outOf c u k.1).2, by
              have : H.head (outOf c u k.1).1 = σOf c k.1 u := rfl
              rw [this, hc]; exact k.2⟩
            left_inv := fun a => by
              apply Subtype.ext
              exact (congrArg Subtype.val (houtOf_uniq c u (c.1 a.1) ⟨a.1, a.2.1⟩ rfl)).symm
            right_inv := fun k => by apply Subtype.ext; exact houtOf_c c u k.1 }
        invFun := fun f =>
          let cfun : H.Arc → Fin d := fun a => (f (H.tail a) (H.head a) ⟨a, rfl, rfl⟩).1
          have hprop : IsProper cfun := by
            intro v k
            constructor
            · rw [Finset.card_eq_one]
              let u := (σ k).symm v
              let a0 := (f u v).symm ⟨k, (σ k).apply_symm_apply v⟩
              refine ⟨⟨a0.1, a0.2.2⟩, ?_⟩
              ext ⟨a, ha⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hca
                have hu : H.tail a = u := by
                  have hspec := (f (H.tail a) v ⟨a, rfl, ha⟩).2
                  have h1 : σ k (H.tail a) = v := by
                    have hck : (f (H.tail a) v ⟨a, rfl, ha⟩).1 = k := by
                      have hsub : ∀ {v' : V} (hv' : H.head a = v'),
                          (f (H.tail a) v' ⟨a, rfl, hv'⟩).1 = cfun a := by
                        intro v' hv'; subst hv'; rfl
                      rw [hsub ha]; exact hca
                    rw [← hck]; exact hspec
                  exact (σ k).injective (h1.trans ((σ k).apply_symm_apply v).symm)
                apply Subtype.ext
                have h2 : (⟨a, hu, ha⟩ : { a : H.Arc // H.tail a = u ∧ H.head a = v }) = a0 := by
                  apply (f u v).injective
                  rw [(f u v).apply_symm_apply]
                  apply Subtype.ext
                  have hsub : ∀ {u' v' : V} (hu' : H.tail a = u') (hv' : H.head a = v'),
                      (f u' v' ⟨a, hu', hv'⟩).1 = cfun a := by
                    intro u' v' hu' hv'; subst hu'; subst hv'; rfl
                  rw [hsub hu ha]; exact hca
                exact congrArg (fun x : { a : H.Arc // H.tail a = u ∧ H.head a = v } => x.1) h2
              · intro heq
                have hval : a = a0.1 := congrArg Subtype.val heq
                subst hval
                have hsub : ∀ {u' v' : V} (hu' : H.tail a0.1 = u') (hv' : H.head a0.1 = v'),
                    (f u' v' ⟨a0.1, hu', hv'⟩).1 = cfun a0.1 := by
                  intro u' v' hu' hv'; subst hu'; subst hv'; rfl
                rw [← hsub a0.2.1 a0.2.2]
                exact congrArg Subtype.val ((f u v).apply_symm_apply ⟨k, (σ k).apply_symm_apply v⟩)
            · rw [Finset.card_eq_one]
              let w := σ k v
              let a0 := (f v w).symm ⟨k, rfl⟩
              refine ⟨⟨a0.1, a0.2.1⟩, ?_⟩
              ext ⟨a, ha⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hca
                have hw : H.head a = w := by
                  have hspec := (f v (H.head a) ⟨a, ha, rfl⟩).2
                  have hck : (f v (H.head a) ⟨a, ha, rfl⟩).1 = k := by
                    have hsub : ∀ {u' : V} (hu' : H.tail a = u'),
                        (f u' (H.head a) ⟨a, hu', rfl⟩).1 = cfun a := by
                      intro u' hu'; subst hu'; rfl
                    rw [hsub ha]; exact hca
                  exact hspec.symm.trans (congrArg (fun j => σ j v) hck)
                apply Subtype.ext
                have h2 : (⟨a, ha, hw⟩ : { a : H.Arc // H.tail a = v ∧ H.head a = w }) = a0 := by
                  apply (f v w).injective
                  rw [(f v w).apply_symm_apply]
                  apply Subtype.ext
                  have hsub : ∀ {u' v' : V} (hu' : H.tail a = u') (hv' : H.head a = v'),
                      (f u' v' ⟨a, hu', hv'⟩).1 = cfun a := by
                    intro u' v' hu' hv'; subst hu'; subst hv'; rfl
                  rw [hsub ha hw]; exact hca
                exact congrArg (fun x : { a : H.Arc // H.tail a = v ∧ H.head a = w } => x.1) h2
              · intro heq
                have hval : a = a0.1 := congrArg Subtype.val heq
                subst hval
                have hsub : ∀ {u' v' : V} (hu' : H.tail a0.1 = u') (hv' : H.head a0.1 = v'),
                    (f u' v' ⟨a0.1, hu', hv'⟩).1 = cfun a0.1 := by
                  intro u' v' hu' hv'; subst hu'; subst hv'; rfl
                rw [← hsub a0.2.1 a0.2.2]
                exact congrArg Subtype.val ((f v w).apply_symm_apply ⟨k, rfl⟩)
          ⟨⟨cfun, hprop⟩, by
            funext k; apply Equiv.ext; intro u
            let a0 := (f u (σ k u)).symm ⟨k, rfl⟩
            have hca0 : cfun a0.1 = k := by
              have hsub : ∀ {u' v' : V} (hu' : H.tail a0.1 = u') (hv' : H.head a0.1 = v'),
                  (f u' v' ⟨a0.1, hu', hv'⟩).1 = cfun a0.1 := by
                intro u' v' hu' hv'; subst hu'; subst hv'; rfl
              rw [← hsub a0.2.1 a0.2.2]
              exact congrArg Subtype.val ((f u (σ k u)).apply_symm_apply ⟨k, rfl⟩)
            have h1 : (⟨a0.1, a0.2.1⟩ : outArcs H u) = outOf ⟨cfun, hprop⟩ u k :=
              houtOf_uniq ⟨cfun, hprop⟩ u k ⟨a0.1, a0.2.1⟩ hca0
            change H.head (outOf ⟨cfun, hprop⟩ u k).1 = σ k u
            rw [← congrArg Subtype.val h1]; exact a0.2.2⟩
        left_inv := fun ⟨⟨c, hprop⟩, hc⟩ => by
          apply Subtype.ext; apply Subtype.ext; funext a; rfl
        right_inv := fun f => by
          funext u v; apply Equiv.ext; intro a; apply Subtype.ext
          have hsub : ∀ {u' v' : V} (hu' : H.tail a.1 = u') (hv' : H.head a.1 = v'),
              (f u' v' ⟨a.1, hu', hv'⟩).1 = (f (H.tail a.1) (H.head a.1) ⟨a.1, rfl, rfl⟩).1 := by
            intro u' v' hu' hv'; subst hu'; subst hv'; rfl
          exact (hsub a.2.1 a.2.2).symm }
  rw [← Finset.sum_fiberwise_of_maps_to (g := σOf) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : IsValidTuple σ
  · rw [if_pos hσ]
    have hconst : ∑ c ∈ Finset.univ.filter (fun c : { c : H.Arc → Fin d // IsProper c } => σOf c = σ),
        ∏ k : Fin d, (Equiv.Perm.sign (σOf c k) : ℤ) =
        ∑ _c ∈ Finset.univ.filter (fun c : { c : H.Arc → Fin d // IsProper c } => σOf c = σ),
          ∏ k : Fin d, (Equiv.Perm.sign (σ k) : ℤ) :=
      Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiber_card σ hσ]
    push_cast; rfl
  · rw [if_neg hσ, mul_zero]
    refine Finset.sum_eq_zero fun c hc => ?_
    exfalso
    have h1 := hσ_valid c
    rw [(Finset.mem_filter.mp hc).2] at h1
    exact hσ h1

/-- **Lemma 3.2**: For even `n`, `j(K_n^∘; -n) = [x^J] det(X)^n = (-1)^(n/2) Δ_n`. -/
theorem lem_3_2_quad_latin_proved (n : ℕ) (heven : Even n) :
    (circuitPoly (completeLoopDigraph n)).eval (-(n : ℤ)) =
      detPowCoeff (allOnesMatrix (Fin n)) n ∧
    detPowCoeff (allOnesMatrix (Fin n)) n = (-1 : ℤ) ^ (n / 2) * delta n := by
  classical
  have hM : adjMatrix (completeLoopDigraph n) = allOnesMatrix (Fin n) :=
    adjMatrix_ofMatrix (allOnesMatrix (Fin n))
  have hreg : IsRegular (completeLoopDigraph n) n := by
    rw [isRegular_iff_adjMatrix, hM]
    simp [allOnesMatrix]
  have hpart1 : (circuitPoly (completeLoopDigraph n)).eval (-(n : ℤ)) =
      detPowCoeff (allOnesMatrix (Fin n)) n := by
    have h1 := lem_3_1_quad_fact_proved (completeLoopDigraph n) n hreg
    rw [hM, Fintype.card_fin] at h1
    have hsign : (-1 : ℤ) ^ (n * n) = 1 := by
      rcases heven with ⟨k, rfl⟩
      have : (k + k) * (k + k) = 2 * (2 * k * k) := by ring
      rw [this, pow_mul]; norm_num
    have hprod : (∏ u : Fin n, ∏ v : Fin n, ((allOnesMatrix (Fin n) u v).factorial : ℤ)) = 1 := by
      simp [allOnesMatrix]
    rw [h1, hsign, hprod, mul_one, one_mul]
  refine ⟨hpart1, ?_⟩
  rw [detPowCoeff_eq_sum (allOnesMatrix (Fin n)) n, delta_eq_sum]
  -- Bijection between LatinSquare n and valid n-tuples σ : Fin n → Equiv.Perm (Fin n)
  let IsValid (σ : Fin n → Equiv.Perm (Fin n)) : Prop :=
    ∀ u v : Fin n, (Finset.univ.filter fun k : Fin n => σ k u = v).card = 1
  trans (∑ σ : { σ : Fin n → Equiv.Perm (Fin n) // IsValid σ },
      ∏ k : Fin n, (Equiv.Perm.sign (σ.1 k) : ℤ))
  · have hfilt_eq :
        (∑ σ : Fin n → Equiv.Perm (Fin n),
          if (∀ u v : Fin n, (Finset.univ.filter fun k : Fin n => σ k u = v).card =
              allOnesMatrix (Fin n) u v)
          then ∏ k : Fin n, (Equiv.Perm.sign (σ k) : ℤ) else 0) =
        ∑ σ ∈ Finset.univ.filter IsValid, ∏ k : Fin n, (Equiv.Perm.sign (σ k) : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : IsValid σ
      · have h' : ∀ u v : Fin n, (Finset.univ.filter fun k : Fin n => σ k u = v).card =
            allOnesMatrix (Fin n) u v := h
        rw [if_pos h', if_pos h]
      · have h' : ¬ (∀ u v : Fin n, (Finset.univ.filter fun k : Fin n => σ k u = v).card =
            allOnesMatrix (Fin n) u v) := h
        rw [if_neg h', if_neg h]
    trans (∑ σ ∈ Finset.univ.filter IsValid, ∏ k : Fin n, (Equiv.Perm.sign (σ k) : ℤ))
    · convert hfilt_eq
    · exact Finset.sum_subtype (Finset.univ.filter IsValid) (fun _ => by simp)
        (fun σ => ∏ k : Fin n, (Equiv.Perm.sign (σ k) : ℤ))
  have huniq : ∀ (σ : { σ : Fin n → Equiv.Perm (Fin n) // IsValid σ }) (u v : Fin n),
      ∃! k : Fin n, σ.1 k u = v := by
    intro σ u v
    rcases Finset.card_eq_one.mp (σ.2 u v) with ⟨k, hk⟩
    refine ⟨k, ?_, fun k' hk' => ?_⟩
    · have : k ∈ Finset.univ.filter (fun j : Fin n => σ.1 j u = v) := by rw [hk]; simp
      exact (Finset.mem_filter.mp this).2
    · have : k' ∈ ({k} : Finset (Fin n)) := by
        rw [← hk]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩
      exact Finset.mem_singleton.mp this
  let eLS : LatinSquare n ≃ { σ : Fin n → Equiv.Perm (Fin n) // IsValid σ } :=
    { toFun := fun L => ⟨symPerm L, fun u v => by
        rw [Finset.card_eq_one]
        refine ⟨L.entry u v, ?_⟩
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          have h1 : L.entry u (symPerm L k u) = k := (rowPerm L u).apply_symm_apply k
          rw [hk] at h1; exact h1.symm
        · rintro rfl
          exact (rowPerm L u).symm_apply_apply v⟩
      invFun := fun σ =>
        { entry := fun u v => (huniq σ u v).choose
          row_bijective := fun u => by
            refine Finite.injective_iff_bijective.mp fun v₁ v₂ hv => ?_
            have h1 := (huniq σ u v₁).choose_spec.1
            have h2 := (huniq σ u v₂).choose_spec.1
            rw [hv] at h1; exact h1.symm.trans h2
          col_bijective := fun v => by
            refine Finite.injective_iff_bijective.mp fun u₁ u₂ hu => ?_
            have h1 := (huniq σ u₁ v).choose_spec.1
            have h2 := (huniq σ u₂ v).choose_spec.1
            rw [hu] at h1; exact (σ.1 _).injective (h1.trans h2.symm) }
      left_inv := fun L => by
        apply LatinSquare.ext; funext u v
        exact ((huniq ⟨symPerm L, _⟩ u v).choose_spec.2 (L.entry u v)
          ((rowPerm L u).symm_apply_apply v)).symm
      right_inv := fun σ => by
        apply Subtype.ext; funext k; apply Equiv.ext; intro u
        let Lσ : LatinSquare n :=
          { entry := fun u v => (huniq σ u v).choose
            row_bijective := fun u => by
              refine Finite.injective_iff_bijective.mp fun v₁ v₂ hv => ?_
              have h1' := (huniq σ u v₁).choose_spec.1
              have h2' := (huniq σ u v₂).choose_spec.1
              rw [hv] at h1'; exact h1'.symm.trans h2'
            col_bijective := fun v => by
              refine Finite.injective_iff_bijective.mp fun u₁ u₂ hu => ?_
              have h1' := (huniq σ u₁ v).choose_spec.1
              have h2' := (huniq σ u₂ v).choose_spec.1
              rw [hu] at h1'; exact (σ.1 _).injective (h1'.trans h2'.symm) }
        have h1 : (huniq σ u (σ.1 k u)).choose = k :=
          ((huniq σ u (σ.1 k u)).choose_spec.2 k rfl).symm
        change (rowPerm Lσ u).symm k = σ.1 k u
        apply (rowPerm Lσ u).injective
        rw [(rowPerm Lσ u).apply_symm_apply]
        exact h1.symm }
  rw [← Fintype.sum_equiv eLS (fun L => ∏ k : Fin n, (Equiv.Perm.sign ((eLS L).1 k) : ℤ))
    (fun σ => ∏ k : Fin n, (Equiv.Perm.sign (σ.1 k) : ℤ)) (fun _ => rfl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hprod_sym : (∏ k : Fin n, (Equiv.Perm.sign ((eLS L).1 k) : ℤ)) = (symSign L : ℤ) := by
    change (∏ k : Fin n, (Equiv.Perm.sign (symPerm L k) : ℤ)) = (symSign L : ℤ)
    unfold symSign; push_cast; rfl
  have hjan := eq_janssen_proved n L
  have hsq : squareSign L * squareSign L = 1 := by
    rcases Int.units_eq_one_or (squareSign L) with h | h <;> simp [h]
  have hsym : symSign L = (-1 : ℤˣ) ^ (n * (n - 1) / 2) * squareSign L := by
    unfold squareSign at hsq ⊢
    calc symSign L = (rowSign L * colSign L) * (rowSign L * colSign L * symSign L) := by
            have : (rowSign L * colSign L) * (rowSign L * colSign L) = 1 := hsq
            calc symSign L = 1 * symSign L := (one_mul _).symm
              _ = ((rowSign L * colSign L) * (rowSign L * colSign L)) * symSign L := by rw [this]
              _ = (rowSign L * colSign L) * (rowSign L * colSign L * symSign L) := by ac_rfl
      _ = (rowSign L * colSign L) * (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by rw [hjan]
      _ = (-1 : ℤˣ) ^ (n * (n - 1) / 2) * (rowSign L * colSign L) := by ac_rfl
  have hpar : (-1 : ℤ) ^ (n * (n - 1) / 2) = (-1 : ℤ) ^ (n / 2) := by
    rcases heven with ⟨k, rfl⟩
    cases k with
    | zero => simp
    | succ m =>
      have h1 : (m + 1 + (m + 1)) * (m + 1 + (m + 1) - 1) / 2 = (m + 1) * (2 * m + 1) := by
        have hsub : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hsub]
        have : (m + 1 + (m + 1)) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      have h2 : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
      rw [h1, h2]
      have h3 : (m + 1) * (2 * m + 1) = (m + 1) + 2 * (m * (m + 1)) := by ring
      rw [h3, pow_add, pow_mul]; norm_num
  have hsymZ : (symSign L : ℤ) = (-1 : ℤ) ^ (n / 2) * (squareSign L : ℤ) := by
    rw [hsym, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hpar]
  have h1 : eLS.symm (eLS L) = L := eLS.symm_apply_apply L
  simpa [hprod_sym, hsymZ, eLS] using (hprod_sym.trans hsymZ)

/-! ### Part 4: Lemma 5.1 (`lem_5_1_quad_split`) — General Subset Elimination -/

/-- For a `d`-regular digraph `H` and subset `S`, `walkEnd` induces a bijection from exit arcs
(`S → T`) to entry arcs (`T → S`). -/
lemma walkEnd_bijective {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (d : ℕ) (hreg : IsRegular H d) (S : Finset V)
    (πT : PartialTransition H S) :
    let Ex := { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S }
    let En := { a : H.Arc // H.tail a ∉ S ∧ H.head a ∈ S }
    ∃ f : Ex ≃ En, ∀ e : Ex, (f e).1 = (walkEnd H S πT e).1 := by
  classical
  let Ex := { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S }
  let En := { a : H.Arc // H.tail a ∉ S ∧ H.head a ∈ S }
  have hwalk_tail : ∀ e : Ex, H.tail (walkEnd H S πT e).1 ∉ S := by
    intro e
    unfold walkEnd
    dsimp only
    set k := Nat.find (exit_reaches_S H S πT e.1 e.2.1 e.2.2)
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hspec : H.head ((partialStep H S πT)^[k] e.1) ∈ S :=
        Nat.find_spec (exit_reaches_S H S πT e.1 e.2.1 e.2.2)
      rw [hk0] at hspec
      exact e.2.2 hspec
    have hprev : H.head ((partialStep H S πT)^[k - 1] e.1) ∉ S :=
      Nat.find_min (exit_reaches_S H S πT e.1 e.2.1 e.2.2) (by omega)
    have hstep : (partialStep H S πT)^[k] e.1 =
        partialStep H S πT ((partialStep H S πT)^[k - 1] e.1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, Function.iterate_succ_apply']
    change H.tail ((partialStep H S πT)^[k] e.1) ∉ S
    rw [hstep]
    simp only [partialStep, dif_pos hprev]
    have ht := (πT ⟨H.head ((partialStep H S πT)^[k - 1] e.1), hprev⟩
      ⟨(partialStep H S πT)^[k - 1] e.1, rfl⟩).2
    rw [ht]; exact hprev
  let toEn : Ex → En := fun e => ⟨(walkEnd H S πT e).1, hwalk_tail e, (walkEnd H S πT e).2⟩
  have hinj : Function.Injective toEn := by
    intro e₁ e₂ heq
    have hval : (walkEnd H S πT e₁).1 = (walkEnd H S πT e₂).1 :=
      congrArg (fun x : En => x.1) heq
    unfold walkEnd at hval
    dsimp only at hval
    set k₁ := Nat.find (exit_reaches_S H S πT e₁.1 e₁.2.1 e₁.2.2)
    set k₂ := Nat.find (exit_reaches_S H S πT e₂.1 e₂.2.1 e₂.2.2)
    have hmin₁ : ∀ i < k₁, H.head ((partialStep H S πT)^[i] e₁.1) ∉ S := fun i hi =>
      Nat.find_min (exit_reaches_S H S πT e₁.1 e₁.2.1 e₁.2.2) hi
    have hmin₂ : ∀ i < k₂, H.head ((partialStep H S πT)^[i] e₂.1) ∉ S := fun i hi =>
      Nat.find_min (exit_reaches_S H S πT e₂.1 e₂.2.1 e₂.2.2) hi
    have hback : ∀ t, t ≤ k₁ → t ≤ k₂ →
        (partialStep H S πT)^[k₁ - t] e₁.1 = (partialStep H S πT)^[k₂ - t] e₂.1 := by
      intro t
      induction t with
      | zero => intro _ _; simpa using hval
      | succ t ih =>
        intro ht₁ ht₂
        have hprev := ih (by omega) (by omega)
        have h1 : k₁ - t = (k₁ - (t + 1)) + 1 := by omega
        have h2 : k₂ - t = (k₂ - (t + 1)) + 1 := by omega
        rw [h1, h2, Function.iterate_succ_apply', Function.iterate_succ_apply'] at hprev
        exact partialStep_inj_on_outside H S πT (hmin₁ _ (by omega)) (hmin₂ _ (by omega)) hprev
    have hno_lt : ∀ (a b : Ex) (ka kb : ℕ),
        (∀ i < kb, H.head ((partialStep H S πT)^[i] b.1) ∉ S) →
        (partialStep H S πT)^[0] a.1 = (partialStep H S πT)^[kb - ka] b.1 →
        ka < kb → False := by
      intro a b ka kb hminb h0 hlt
      have hpos : 0 < kb - ka := by omega
      have hprev_out : H.head ((partialStep H S πT)^[kb - ka - 1] b.1) ∉ S :=
        hminb (kb - ka - 1) (by omega)
      have hstep : (partialStep H S πT)^[kb - ka] b.1 =
          partialStep H S πT ((partialStep H S πT)^[kb - ka - 1] b.1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, Function.iterate_succ_apply']
      rw [hstep, Function.iterate_zero_apply, partialStep, dif_pos hprev_out] at h0
      have ht : H.tail ((πT ⟨H.head ((partialStep H S πT)^[kb - ka - 1] b.1), hprev_out⟩
        ⟨(partialStep H S πT)^[kb - ka - 1] b.1, rfl⟩).1) =
        H.head ((partialStep H S πT)^[kb - ka - 1] b.1) :=
        (πT ⟨H.head ((partialStep H S πT)^[kb - ka - 1] b.1), hprev_out⟩
          ⟨(partialStep H S πT)^[kb - ka - 1] b.1, rfl⟩).2
      rw [← h0] at ht
      exact hprev_out (by rw [← ht]; exact a.2.1)
    have hk_eq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | heq' | hgt
      · exfalso
        have h0 := hback k₁ (le_refl k₁) (le_of_lt hlt)
        rw [Nat.sub_self] at h0
        exact hno_lt e₁ e₂ k₁ k₂ hmin₂ h0 hlt
      · exact heq'
      · exfalso
        have h0 := (hback k₂ (le_of_lt hgt) (le_refl k₂)).symm
        rw [Nat.sub_self] at h0
        exact hno_lt e₂ e₁ k₂ k₁ hmin₁ h0 hgt
    have h0 := hback k₁ (le_refl k₁) (hk_eq ▸ le_refl k₁)
    rw [Nat.sub_self, ← hk_eq, Nat.sub_self] at h0
    exact Subtype.ext h0
  -- Compare cardinalities of Ex and En using d-regularity
  have hcard_eq : Fintype.card Ex = Fintype.card En := by
    have h1 : ∑ v ∈ S, (Finset.univ.filter fun a : H.Arc => H.tail a = v).card =
        (Finset.univ.filter fun a : H.Arc => H.tail a ∈ S ∧ H.head a ∈ S).card +
        (Finset.univ.filter fun a : H.Arc => H.tail a ∈ S ∧ H.head a ∉ S).card := by
      have hbi : (Finset.univ.filter fun a : H.Arc => H.tail a ∈ S).card =
          ∑ v ∈ S, (Finset.univ.filter fun a : H.Arc => H.tail a = v).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext a; simp
        · intro u _ v _ hne
          exact Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
            hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
      rw [← hbi, ← Finset.card_union_of_disjoint]
      · congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        tauto
      · exact Finset.disjoint_filter.mpr fun a _ h₁ h₂ => h₂.2 h₁.2
    have h2 : ∑ v ∈ S, (Finset.univ.filter fun a : H.Arc => H.head a = v).card =
        (Finset.univ.filter fun a : H.Arc => H.tail a ∈ S ∧ H.head a ∈ S).card +
        (Finset.univ.filter fun a : H.Arc => H.tail a ∉ S ∧ H.head a ∈ S).card := by
      have hbi : (Finset.univ.filter fun a : H.Arc => H.head a ∈ S).card =
          ∑ v ∈ S, (Finset.univ.filter fun a : H.Arc => H.head a = v).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext a; simp
        · intro u _ v _ hne
          exact Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
            hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
      rw [← hbi, ← Finset.card_union_of_disjoint]
      · congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        tauto
      · exact Finset.disjoint_filter.mpr fun a _ h₁ h₂ => h₂.1 h₁.1
    simp_rw [hreg.2, Finset.sum_const, smul_eq_mul] at h1
    simp_rw [hreg.1, Finset.sum_const, smul_eq_mul] at h2
    rw [Fintype.card_subtype, Fintype.card_subtype]
    omega
  exact ⟨Equiv.ofBijective toEn ((Fintype.bijective_iff_injective_and_card toEn).mpr ⟨hinj, hcard_eq⟩),
    fun _ => rfl⟩

/-- **Lemma 5.1**: Subset elimination `V = S ⊔ T` (`S ≠ ∅`):
`j(H; x) = ∑_{π_T} x^{cyc_T} j(H_{π_T}; x)`, and each `H_{π_T}` is `d`-regular on `S`
with matrix `M_S + R` whose row/column sums equal exit/entry counts. -/
theorem lem_5_1_quad_split_proved {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (d : ℕ) (hreg : IsRegular H d) (S : Finset V) (_hS : S.Nonempty) :
    circuitPoly H =
      ∑ πT : PartialTransition H S,
        Polynomial.X ^ cycInsideT H S πT * circuitPoly (splitDigraph H S πT) ∧
    ∀ πT : PartialTransition H S,
      IsRegular (splitDigraph H S πT) d ∧
      ∃ R : Matrix { v : V // v ∈ S } { v : V // v ∈ S } ℕ,
        adjMatrix (splitDigraph H S πT) =
          Matrix.of (fun u v => adjMatrix H u.1 v.1) + R ∧
        (∀ u : { v : V // v ∈ S },
          ∑ v, R u v = (Finset.univ.filter fun a : H.Arc => H.tail a = u.1 ∧ H.head a ∉ S).card) ∧
        (∀ v : { v : V // v ∈ S },
          ∑ u, R u v = (Finset.univ.filter fun a : H.Arc => H.tail a ∉ S ∧ H.head a = v.1).card) := by
  classical
  -- Helper: for any πT, construct in/out bijections between splitDigraph H S πT and H at each v ∈ S
  let fWalkOf (πT : PartialTransition H S) :
      { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S } ≃ { a : H.Arc // H.tail a ∉ S ∧ H.head a ∈ S } :=
    (walkEnd_bijective H d hreg S πT).choose
  have hfWalkOf : ∀ (πT : PartialTransition H S) (e : { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S }),
      (fWalkOf πT e).1 = (walkEnd H S πT e).1 :=
    fun πT => (walkEnd_bijective H d hreg S πT).choose_spec
  let eInOf (πT : PartialTransition H S) (v : { v : V // v ∈ S }) :
      inArcs (splitDigraph H S πT) v ≃ inArcs H v.1 :=
    { toFun := fun b => match b with
        | ⟨Sum.inl a, hb⟩ => ⟨a.1, congrArg Subtype.val hb⟩
        | ⟨Sum.inr e, hb⟩ => ⟨(fWalkOf πT e).1, by rw [hfWalkOf]; exact congrArg Subtype.val hb⟩
      invFun := fun a =>
        if ht : H.tail a.1 ∈ S then
          ⟨Sum.inl ⟨a.1, ht, a.2.symm ▸ v.2⟩, Subtype.ext a.2⟩
        else
          let e := (fWalkOf πT).symm ⟨a.1, ht, a.2.symm ▸ v.2⟩
          ⟨Sum.inr e, Subtype.ext (by
            change H.head (walkEnd H S πT e).1 = v.1
            have h1 : (walkEnd H S πT e).1 = a.1 := by
              rw [← hfWalkOf πT e, (fWalkOf πT).apply_symm_apply]
            rw [h1]; exact a.2)⟩
      left_inv := fun b => by
        rcases b with ⟨⟨a, ha1, ha2⟩ | e, hb⟩
        · apply Subtype.ext; dsimp only; rw [dif_pos ha1]
        · apply Subtype.ext; dsimp only
          have hnt : H.tail (fWalkOf πT e).1 ∉ S := (fWalkOf πT e).2.1
          rw [dif_neg hnt]
          exact congrArg Sum.inr ((fWalkOf πT).symm_apply_apply e)
      right_inv := fun a => by
        apply Subtype.ext; dsimp only
        by_cases ht : H.tail a.1 ∈ S
        · rw [dif_pos ht]
        · rw [dif_neg ht]
          change (fWalkOf πT ((fWalkOf πT).symm ⟨a.1, ht, a.2.symm ▸ v.2⟩)).1 = a.1
          exact congrArg Subtype.val ((fWalkOf πT).apply_symm_apply ⟨a.1, ht, a.2.symm ▸ v.2⟩) }
  let eOutOf (πT : PartialTransition H S) (v : { v : V // v ∈ S }) :
      outArcs (splitDigraph H S πT) v ≃ outArcs H v.1 :=
    { toFun := fun b => match b with
        | ⟨Sum.inl a, hb⟩ => ⟨a.1, congrArg Subtype.val hb⟩
        | ⟨Sum.inr e, hb⟩ => ⟨e.1, congrArg Subtype.val hb⟩
      invFun := fun a =>
        if hh : H.head a.1 ∈ S then
          ⟨Sum.inl ⟨a.1, a.2.symm ▸ v.2, hh⟩, Subtype.ext a.2⟩
        else
          ⟨Sum.inr ⟨a.1, a.2.symm ▸ v.2, hh⟩, Subtype.ext a.2⟩
      left_inv := fun b => by
        rcases b with ⟨⟨a, ha1, ha2⟩ | ⟨e, he1, he2⟩, hb⟩
        · apply Subtype.ext; dsimp only; rw [dif_pos ha2]
        · apply Subtype.ext; dsimp only; rw [dif_neg he2]
      right_inv := fun a => by
        apply Subtype.ext; dsimp only
        by_cases hh : H.head a.1 ∈ S
        · rw [dif_pos hh]
        · rw [dif_neg hh] }
  have hsplit_prop : ∀ πT : PartialTransition H S,
      IsRegular (splitDigraph H S πT) d ∧
      ∃ R : Matrix { v : V // v ∈ S } { v : V // v ∈ S } ℕ,
        adjMatrix (splitDigraph H S πT) =
          Matrix.of (fun u v => adjMatrix H u.1 v.1) + R ∧
        (∀ u : { v : V // v ∈ S },
          ∑ v, R u v = (Finset.univ.filter fun a : H.Arc => H.tail a = u.1 ∧ H.head a ∉ S).card) ∧
        (∀ v : { v : V // v ∈ S },
          ∑ u, R u v = (Finset.univ.filter fun a : H.Arc => H.tail a ∉ S ∧ H.head a = v.1).card) := by
    intro πT
    let fWalk := fWalkOf πT
    have hfWalk := hfWalkOf πT
    let eIn := eInOf πT
    let eOut := eOutOf πT
    have hregS : IsRegular (splitDigraph H S πT) d := by
      constructor
      · intro v
        rw [← Fintype.card_subtype, Fintype.card_congr (eIn v), Fintype.card_subtype]
        exact hreg.1 v.1
      · intro v
        rw [← Fintype.card_subtype, Fintype.card_congr (eOut v), Fintype.card_subtype]
        exact hreg.2 v.1
    let R : Matrix { v : V // v ∈ S } { v : V // v ∈ S } ℕ :=
      Matrix.of fun u v =>
        (Finset.univ.filter fun e : { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S } =>
          H.tail e.1 = u.1 ∧ H.head (walkEnd H S πT e).1 = v.1).card
    have hM_eq : adjMatrix (splitDigraph H S πT) =
        Matrix.of (fun u v => adjMatrix H u.1 v.1) + R := by
      ext u v
      change (Finset.univ.filter fun b : (splitDigraph H S πT).Arc =>
        (splitDigraph H S πT).tail b = u ∧ (splitDigraph H S πT).head b = v).card =
        adjMatrix H u.1 v.1 + R u v
      let A1 := Finset.univ.filter fun a : { a : H.Arc // H.tail a ∈ S ∧ H.head a ∈ S } =>
        H.tail a.1 = u.1 ∧ H.head a.1 = v.1
      let A2 := Finset.univ.filter fun e : { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S } =>
        H.tail e.1 = u.1 ∧ H.head (walkEnd H S πT e).1 = v.1
      have hcard_sum :
          (Finset.univ.filter fun b : (splitDigraph H S πT).Arc =>
            (splitDigraph H S πT).tail b = u ∧ (splitDigraph H S πT).head b = v).card =
          A1.card + A2.card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
          ← Fintype.card_sum]
        refine Fintype.card_congr
          { toFun := fun b => match b with
              | ⟨Sum.inl a, hb⟩ => Sum.inl ⟨a, congrArg Subtype.val hb.1, congrArg Subtype.val hb.2⟩
              | ⟨Sum.inr e, hb⟩ => Sum.inr ⟨e, congrArg Subtype.val hb.1, congrArg Subtype.val hb.2⟩
            invFun := fun s => match s with
              | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, Subtype.ext ha.1, Subtype.ext ha.2⟩
              | Sum.inr ⟨e, he⟩ => ⟨Sum.inr e, Subtype.ext he.1, Subtype.ext he.2⟩
            left_inv := fun b => by rcases b with ⟨_ | _, _⟩ <;> rfl
            right_inv := fun s => by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
      rw [hcard_sum]
      congr 1
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨⟨a, ha.1.symm ▸ u.2, ha.2.symm ▸ v.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    have hrowR : ∀ u : { v : V // v ∈ S },
        ∑ v, R u v = (Finset.univ.filter fun a : H.Arc => H.tail a = u.1 ∧ H.head a ∉ S).card := by
      intro u
      have h1 : ∑ v : { v : V // v ∈ S }, R u v =
          (Finset.univ.filter fun e : { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S } =>
            H.tail e.1 = u.1).card := by
        simp only [R, Matrix.of_apply]
        rw [← Finset.card_biUnion]
        · congr 1; ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨⟨H.head (walkEnd H S πT e).1, (walkEnd H S πT e).2⟩, h, rfl⟩⟩
        · intro v₁ _ v₂ _ hne
          exact Finset.disjoint_left.mpr fun e he₁ he₂ =>
            hne (Subtype.ext ((Finset.mem_filter.mp he₁).2.2.symm.trans (Finset.mem_filter.mp he₂).2.2))
      rw [h1]
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2, e.2.2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨⟨a, ha.1.symm ▸ u.2, ha.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩, rfl⟩
    have hcolR : ∀ v : { v : V // v ∈ S },
        ∑ u, R u v = (Finset.univ.filter fun a : H.Arc => H.tail a ∉ S ∧ H.head a = v.1).card := by
      intro v
      have h1 : ∑ u : { v : V // v ∈ S }, R u v =
          (Finset.univ.filter fun e : { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S } =>
            H.head (walkEnd H S πT e).1 = v.1).card := by
        simp only [R, Matrix.of_apply]
        rw [← Finset.card_biUnion]
        · congr 1; ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨⟨H.tail e.1, e.2.1⟩, rfl, h⟩⟩
        · intro u₁ _ u₂ _ hne
          exact Finset.disjoint_left.mpr fun e he₁ he₂ =>
            hne (Subtype.ext ((Finset.mem_filter.mp he₁).2.1.symm.trans (Finset.mem_filter.mp he₂).2.1))
      rw [h1]
      refine Finset.card_bij (fun e _ => (fWalk e).1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨(fWalk e).2.1, by rw [hfWalk]; exact he⟩
      · intro e₁ _ e₂ _ h; exact fWalk.injective (Subtype.ext h)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        let e := fWalk.symm ⟨a, ha.1, ha.2.symm ▸ v.2⟩
        refine ⟨e, ?_, congrArg Subtype.val (fWalk.apply_symm_apply ⟨a, ha.1, ha.2.symm ▸ v.2⟩)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1' : (walkEnd H S πT e).1 = a := by
          rw [← hfWalk, fWalk.apply_symm_apply]
        rw [h1']; exact ha.2
    exact ⟨hregS, R, hM_eq, hrowR, hcolR⟩
  refine ⟨?_, hsplit_prop⟩
  -- Now prove the polynomial identity j(H; x) = ∑ πT, X^(cyc_T πT) * j(H_{πT}; x)
  let eSplit : TransitionSystem H ≃ Σ πT : PartialTransition H S, TransitionSystem (splitDigraph H S πT) :=
    { toFun := fun π =>
        let πT : PartialTransition H S := fun w => π w.1
        ⟨πT, fun v => ((eInOf πT v).trans (π v.1)).trans (eOutOf πT v).symm⟩
      invFun := fun ⟨πT, πS⟩ v =>
        if hv : v ∈ S then
          ((eInOf πT ⟨v, hv⟩).symm.trans (πS ⟨v, hv⟩)).trans (eOutOf πT ⟨v, hv⟩)
        else πT ⟨v, hv⟩
      left_inv := fun π => by
        funext v; by_cases hv : v ∈ S
        · simp only [hv, ↓reduceDIte]
          apply Equiv.ext; intro a; simp
        · simp only [hv, ↓reduceDIte]
      right_inv := fun ⟨πT, πS⟩ => by
        have hT : (fun w : { v : V // v ∉ S } =>
            if hv : w.1 ∈ S then
              (((eInOf πT ⟨w.1, hv⟩).symm.trans (πS ⟨w.1, hv⟩)).trans (eOutOf πT ⟨w.1, hv⟩))
            else πT ⟨w.1, hv⟩) = πT := by
          funext w; simp [w.2]
        refine Sigma.ext hT ?_
        have h1 : ∀ {πT' : PartialTransition H S} (h : πT' = πT),
            HEq (fun v : { v : V // v ∈ S } => ((eInOf πT' v).trans
              (if hv : v.1 ∈ S then
                (((eInOf πT ⟨v.1, hv⟩).symm.trans (πS ⟨v.1, hv⟩)).trans (eOutOf πT ⟨v.1, hv⟩))
              else πT ⟨v.1, hv⟩)).trans (eOutOf πT' v).symm) πS := by
          intro πT' h; subst h
          apply heq_of_eq
          funext v; apply Equiv.ext; intro a; simp [v.2]
        exact h1 hT }
  -- Core cycle count identity: cycCount H (eSplit.symm ⟨πT, πS⟩) = cycInsideT H S πT + cycCount (splitDigraph H S πT) πS
  have hcyc_split : ∀ (πT : PartialTransition H S) (πS : TransitionSystem (splitDigraph H S πT)),
      cycCount H (eSplit.symm ⟨πT, πS⟩) =
        cycInsideT H S πT + cycCount (splitDigraph H S πT) πS := by
    intro πT πS
    let π := eSplit.symm ⟨πT, πS⟩
    let p := arcPerm H π
    let CPred (a : H.Arc) : Prop := ∀ n : ℕ, H.head ((partialStep H S πT)^[n] a) ∉ S
    -- Action of p on arcs with head ∉ S agrees with partialStep
    have hp_out : ∀ a : H.Arc, H.head a ∉ S → p a = partialStep H S πT a := by
      intro a ha
      change (π (H.head a) ⟨a, rfl⟩).1 = partialStep H S πT a
      rw [partialStep, dif_pos ha]
      simp only [π, eSplit, Equiv.coe_fn_symm_mk, dif_neg ha]
    -- Action of p on arcs with head ∈ S
    have hp_in_tail : ∀ a : H.Arc, H.head a ∈ S → H.tail (p a) ∈ S := by
      intro a ha
      have : H.tail (p a) = H.head a := (π (H.head a) ⟨a, rfl⟩).2
      rw [this]; exact ha
    -- Any arc with tail ∈ S satisfies ¬ CPred
    have hnotC_of_tail : ∀ a : H.Arc, H.tail a ∈ S → ¬ CPred a := by
      intro a hta hC
      have hha : H.head a ∉ S := hC 0
      rcases exit_reaches_S H S πT a hta hha with ⟨k, hk⟩
      exact hC k hk
    -- CPred is p-invariant
    have hC_inv : ∀ a : H.Arc, CPred (p a) ↔ CPred a := by
      intro a
      constructor
      · intro hpa
        by_cases hha : H.head a ∈ S
        · exfalso; exact hnotC_of_tail (p a) (hp_in_tail a hha) hpa
        · intro n
          cases n with
          | zero => exact hha
          | succ n =>
            have h1 := hpa n
            rwa [hp_out a hha, ← Function.iterate_succ_apply] at h1
      · intro ha n
        have hha : H.head a ∉ S := ha 0
        rw [hp_out a hha, ← Function.iterate_succ_apply]
        exact ha (n + 1)
    -- Split p into pC on {a // CPred a} = closedTArcs and pU on U = {a // ¬ CPred a}
    let U := { a : H.Arc // ¬ CPred a }
    let pU : Equiv.Perm U :=
      { toFun := fun a => ⟨p a.1, fun h => a.2 ((hC_inv a.1).mp h)⟩
        invFun := fun a => ⟨p.symm a.1, fun h => a.2 (by
          have := (hC_inv (p.symm a.1)).mpr h; simpa using this)⟩
        left_inv := fun a => by apply Subtype.ext; simp
        right_inv := fun a => by apply Subtype.ext; simp }
    let eSum : closedTArcs H S πT ⊕ U ≃ H.Arc :=
      { toFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr a => a.1
        invFun := fun a => if h : CPred a then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, h⟩
        left_inv := fun s => by
          rcases s with ⟨a, ha⟩ | ⟨a, ha⟩
          · dsimp only; rw [dif_pos ha]
          · dsimp only; rw [dif_neg ha]
        right_inv := fun a => by
          dsimp only; by_cases h : CPred a
          · rw [dif_pos h]
          · rw [dif_neg h] }
    have hconj_sum : eSum.permCongr (Equiv.sumCongr (closedTPerm H S πT) pU) = p := by
      apply Equiv.ext; intro a
      by_cases h : CPred a
      · simp only [Equiv.permCongr_apply, eSum, Equiv.coe_fn_symm_mk, h, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_mk]
        exact (hp_out a (h 0)).symm
      · simp only [Equiv.permCongr_apply, eSum, Equiv.coe_fn_symm_mk, h, ↓reduceDIte,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_fn_mk, pU]
    have hsplit_cyc : permCycleCount p = permCycleCount (closedTPerm H S πT) + permCycleCount pU := by
      rw [← hconj_sum, permCycleCount_equivCongr, permCycleCount_sumCongr]
    -- Now relate pU to arcPerm (splitDigraph H S πT) πS via first-return on A_S = {u : U // tail u ∈ S}
    let PS (u : U) : Prop := H.tail u.1 ∈ S
    have hpU_iter : ∀ (k : ℕ) (u : U), (pU^[k] u).1 = p^[k] u.1 := by
      intro k u; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
    have hmeet : ∀ u : U, ∃ k : ℕ, PS (pU^[k] u) := by
      intro u
      have hex : ∃ n : ℕ, H.head ((partialStep H S πT)^[n] u.1) ∈ S := by
        have := u.2; simp only [CPred, not_forall, Classical.not_not] at this; exact this
      let m := Nat.find hex
      have hm_in : H.head ((partialStep H S πT)^[m] u.1) ∈ S := Nat.find_spec hex
      have hagree : ∀ i ≤ m, p^[i] u.1 = (partialStep H S πT)^[i] u.1 := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
          exact hp_out _ (Nat.find_min hex (by omega))
      refine ⟨m + 1, ?_⟩
      change H.tail (pU^[m + 1] u).1 ∈ S
      rw [hpU_iter, Function.iterate_succ_apply', hagree m (le_refl m)]
      exact hp_in_tail _ hm_in
    -- Bijection eAS : { u : U // PS u } ≃ (splitDigraph H S πT).Arc
    let eAS : { u : U // PS u } ≃ (splitDigraph H S πT).Arc :=
      { toFun := fun u =>
          if hh : H.head u.1.1 ∈ S then Sum.inl ⟨u.1.1, u.2, hh⟩
          else Sum.inr ⟨u.1.1, u.2, hh⟩
        invFun := fun b => match b with
          | Sum.inl a => ⟨⟨a.1, hnotC_of_tail a.1 a.2.1⟩, a.2.1⟩
          | Sum.inr e => ⟨⟨e.1, hnotC_of_tail e.1 e.2.1⟩, e.2.1⟩
        left_inv := fun ⟨⟨a, ha⟩, hta⟩ => by
          apply Subtype.ext; apply Subtype.ext; dsimp only
          by_cases hh : H.head a ∈ S
          · simp only [hh, ↓reduceDIte]
          · simp only [hh, ↓reduceDIte]
        right_inv := fun b => by
          rcases b with ⟨a, ha1, ha2⟩ | ⟨e, he1, he2⟩
          · dsimp only; exact dif_pos ha2
          · dsimp only; exact dif_neg he2 }
    let qS : Equiv.Perm { u : U // PS u } := eAS.symm.permCongr (arcPerm (splitDigraph H S πT) πS)
    have hqS_first : ∀ a : { u : U // PS u }, ∃ r : ℕ, 0 < r ∧ (qS a).1 = pU^[r] a.1 ∧
        ∀ j, 0 < j → j < r → ¬ PS (pU^[j] a.1) := by
      intro a
      by_cases hh : H.head a.1.1 ∈ S
      · refine ⟨1, by omega, ?_, fun j hj1 hj2 => by omega⟩
        apply Subtype.ext
        rw [hpU_iter, Function.iterate_one]
        change (eAS.symm (arcPerm (splitDigraph H S πT) πS (eAS a))).1.1 = p a.1.1
        have hstep_S : ∀ b : (splitDigraph H S πT).Arc, (eAS.symm b).1.1 =
            (eOutOf πT ((splitDigraph H S πT).tail b) ⟨b, rfl⟩).1 := by
          intro b; rcases b with x | x <;> rfl
        rw [hstep_S]
        have hhead_b : (splitDigraph H S πT).head (eAS a) = ⟨H.head a.1.1, hh⟩ := by
          have heAS_a : eAS a = Sum.inl ⟨a.1.1, a.2, hh⟩ := by
            change (if h : H.head a.1.1 ∈ S then _ else _) = _; exact dif_pos hh
          rw [heAS_a]; rfl
        have htail_res : (splitDigraph H S πT).tail (arcPerm (splitDigraph H S πT) πS (eAS a)) =
            ⟨H.head a.1.1, hh⟩ := by
          have := (πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).2
          simpa [arcPerm, hhead_b] using this
        have h1 : (eOutOf πT ((splitDigraph H S πT).tail
            (arcPerm (splitDigraph H S πT) πS (eAS a)))
            ⟨arcPerm (splitDigraph H S πT) πS (eAS a), rfl⟩).1 =
            (eOutOf πT ⟨H.head a.1.1, hh⟩
              (πS ⟨H.head a.1.1, hh⟩ ⟨eAS a, hhead_b⟩)).1 := by
          have hsub : ∀ {v : { v : V // v ∈ S }} (hv : (splitDigraph H S πT).head (eAS a) = v),
              (eOutOf πT ((splitDigraph H S πT).tail
                (πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1)
                ⟨(πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1, rfl⟩).1 =
              (eOutOf πT v (πS v ⟨eAS a, hv⟩)).1 := by
            intro v hv; subst hv
            have hsub2 : ∀ {w : { v : V // v ∈ S }}
                (hw : (splitDigraph H S πT).tail (πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1 = w),
                (eOutOf πT ((splitDigraph H S πT).tail
                  (πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1)
                  ⟨(πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1, rfl⟩).1 =
                (eOutOf πT w ⟨(πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1, hw⟩).1 := by
              intro w hw; subst hw; rfl
            exact hsub2 (πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).2
          exact hsub hhead_b
        rw [h1]
        have h2 : eInOf πT ⟨H.head a.1.1, hh⟩ ⟨eAS a, hhead_b⟩ = ⟨a.1.1, rfl⟩ := by
          apply Subtype.ext; simp [eAS, hh, eInOf]
        change (eOutOf πT ⟨H.head a.1.1, hh⟩ (πS ⟨H.head a.1.1, hh⟩ ⟨eAS a, hhead_b⟩)).1 =
          (π (H.head a.1.1) ⟨a.1.1, rfl⟩).1
        simp only [π, eSplit, Equiv.coe_fn_symm_mk, hh, ↓reduceDIte, Equiv.trans_apply]
        rw [← h2, Equiv.symm_apply_apply]
      · -- Exit arc: walk through T takes k = Nat.find (exit_reaches_S ...) steps to walkEnd, then 1 step into S!
        let e : { b : H.Arc // H.tail b ∈ S ∧ H.head b ∉ S } := ⟨a.1.1, a.2, hh⟩
        let k := Nat.find (exit_reaches_S H S πT e.1 e.2.1 e.2.2)
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          have hspec : H.head ((partialStep H S πT)^[k] e.1) ∈ S :=
            Nat.find_spec (exit_reaches_S H S πT e.1 e.2.1 e.2.2)
          rw [hk0] at hspec; exact hh hspec
        have hagree : ∀ j ≤ k, p^[j] a.1.1 = (partialStep H S πT)^[j] a.1.1 := by
          intro j hj
          induction j with
          | zero => rfl
          | succ j ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
            exact hp_out _ (Nat.find_min (exit_reaches_S H S πT e.1 e.2.1 e.2.2) (by omega))
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · apply Subtype.ext
          rw [hpU_iter, Function.iterate_succ_apply', hagree k (le_refl k)]
          have hwe_eq : (partialStep H S πT)^[k] a.1.1 = (walkEnd H S πT e).1 := rfl
          rw [hwe_eq]
          let w := walkEnd H S πT e
          have hstep_S : ∀ b : (splitDigraph H S πT).Arc, (eAS.symm b).1.1 =
              (eOutOf πT ((splitDigraph H S πT).tail b) ⟨b, rfl⟩).1 := by
            intro b; rcases b with x | x <;> rfl
          change (eAS.symm (arcPerm (splitDigraph H S πT) πS (eAS a))).1.1 = p w.1
          rw [hstep_S]
          have hhead_b : (splitDigraph H S πT).head (eAS a) = ⟨H.head w.1, w.2⟩ := by
            have heAS_a : eAS a = Sum.inr e := by
              change (if h : H.head a.1.1 ∈ S then _ else _) = _; exact dif_neg hh
            rw [heAS_a]; rfl
          have h1 : (eOutOf πT ((splitDigraph H S πT).tail
              (arcPerm (splitDigraph H S πT) πS (eAS a)))
              ⟨arcPerm (splitDigraph H S πT) πS (eAS a), rfl⟩).1 =
              (eOutOf πT ⟨H.head w.1, w.2⟩
                (πS ⟨H.head w.1, w.2⟩ ⟨eAS a, hhead_b⟩)).1 := by
            have hsub : ∀ {v : { v : V // v ∈ S }} (hv : (splitDigraph H S πT).head (eAS a) = v),
                (eOutOf πT ((splitDigraph H S πT).tail
                  (πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1)
                  ⟨(πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1, rfl⟩).1 =
                (eOutOf πT v (πS v ⟨eAS a, hv⟩)).1 := by
              intro v hv; subst hv
              have hsub2 : ∀ {v' : { v : V // v ∈ S }}
                  (hv' : (splitDigraph H S πT).tail (πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1 = v'),
                  (eOutOf πT ((splitDigraph H S πT).tail
                    (πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1)
                    ⟨(πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1, rfl⟩).1 =
                  (eOutOf πT v' ⟨(πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).1, hv'⟩).1 := by
                intro v' hv'; subst hv'; rfl
              exact hsub2 (πS ((splitDigraph H S πT).head (eAS a)) ⟨eAS a, rfl⟩).2
            exact hsub hhead_b
          rw [h1]
          have h2 : eInOf πT ⟨H.head w.1, w.2⟩ ⟨eAS a, hhead_b⟩ = ⟨w.1, rfl⟩ := by
            apply Subtype.ext
            have heAS_a : eAS a = Sum.inr e := by
              change (if h : H.head a.1.1 ∈ S then _ else _) = _; exact dif_neg hh
            have hsub_e : (eInOf πT ⟨H.head w.1, w.2⟩ ⟨eAS a, hhead_b⟩).1 =
                (eInOf πT ⟨H.head w.1, w.2⟩ ⟨Sum.inr e, by rwa [← heAS_a]⟩).1 :=
              congrArg (fun x => (eInOf πT ⟨H.head w.1, w.2⟩ x).1) (Subtype.ext heAS_a)
            rw [hsub_e]
            exact hfWalkOf πT e
          change (eOutOf πT ⟨H.head w.1, w.2⟩ (πS ⟨H.head w.1, w.2⟩ ⟨eAS a, hhead_b⟩)).1 =
            (π (H.head w.1) ⟨w.1, rfl⟩).1
          simp only [π, eSplit, Equiv.coe_fn_symm_mk, w.2, ↓reduceDIte, Equiv.trans_apply]
          rw [← h2, Equiv.symm_apply_apply]
        · intro j hj1 hj2
          change H.tail (pU^[j] a.1).1 ∉ S
          rw [hpU_iter, hagree j (by omega)]
          have hjm : j - 1 < k := by omega
          have hprev : H.head ((partialStep H S πT)^[j - 1] a.1.1) ∉ S :=
            Nat.find_min (exit_reaches_S H S πT e.1 e.2.1 e.2.2) hjm
          have hstep : (partialStep H S πT)^[j] a.1.1 =
              partialStep H S πT ((partialStep H S πT)^[j - 1] a.1.1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hj1, Function.iterate_succ_apply']
          rw [hstep, partialStep, dif_pos hprev]
          have ht := (πT ⟨H.head ((partialStep H S πT)^[j - 1] a.1.1), hprev⟩
            ⟨(partialStep H S πT)^[j - 1] a.1.1, rfl⟩).2
          rw [ht]; exact hprev
    have hfirst := permCycleCount_firstReturn pU PS hmeet qS hqS_first
    have hqS_cyc : permCycleCount qS = permCycleCount (arcPerm (splitDigraph H S πT) πS) :=
      permCycleCount_equivCongr eAS.symm (arcPerm (splitDigraph H S πT) πS)
    unfold cycCount cycInsideT
    rw [hsplit_cyc, ← hfirst, hqS_cyc]
  rw [circuitPoly_eq_sum H]
  rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun πT _ => ?_
  rw [circuitPoly_eq_sum (splitDigraph H S πT), Finset.mul_sum]
  refine Finset.sum_congr rfl fun πS _ => ?_
  rw [hcyc_split πT πS, pow_add]

/-! ### Part 5: Loop Insertion & Single-Vertex Removal (Lemma 3.3, Cor 3.4, Prop 3.5, Prop 3.6) -/

section
open scoped Classical

private def loopStep {α β : Type} {k : ℕ} (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k))
    (x : α ⊕ Fin k) : α ⊕ Fin k :=
  match π x with | Sum.inl _ => x | Sum.inr l => Sum.inr l

private lemma loopStrand_fin {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
    (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) (a : α) :
    ∃ n : ℕ, (π ((loopStep π)^[n] (Sum.inl a))).isLeft := by
  by_contra hno
  push Not at hno
  have hval : ∀ n, ∃ l : Fin k, π ((loopStep π)^[n] (Sum.inl a)) = Sum.inr l := by
    intro n
    cases h : π ((loopStep π)^[n] (Sum.inl a)) with
    | inl b => exact absurd (by simp [h]) (hno n)
    | inr l => exact ⟨l, rfl⟩
  have hstep_of_inr : ∀ (x : α ⊕ Fin k) (l : Fin k), π x = Sum.inr l →
      loopStep π x = Sum.inr l := fun x l hx => by dsimp only [loopStep]; rw [hx]
  have hstep_inr : ∀ n, (loopStep π)^[n + 1] (Sum.inl a) = Sum.inr (hval n).choose := by
    intro n
    rw [Function.iterate_succ_apply']
    exact hstep_of_inr _ _ (hval n).choose_spec
  have hinj : Function.Injective (fun n : ℕ => (loopStep π)^[n] (Sum.inl a)) := by
    intro i j hij
    dsimp only at hij
    wlog hle : i ≤ j generalizing i j
    · exact (this hij.symm (by omega)).symm
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        rw [Function.iterate_zero_apply, hstep_inr j] at hij
        cases hij
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        rw [hstep_inr i, hstep_inr j] at hij
        have hch : (hval i).choose = (hval j).choose := Sum.inr.inj hij
        have hπeq : π ((loopStep π)^[i] (Sum.inl a)) = π ((loopStep π)^[j] (Sum.inl a)) := by
          rw [(hval i).choose_spec, (hval j).choose_spec, hch]
        exact congrArg Nat.succ (ih (π.injective hπeq) (by omega))
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

private noncomputable def loopStrandEnd {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
    (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) (a : α) : β :=
  match h : π ((loopStep π)^[Nat.find (loopStrand_fin π a)] (Sum.inl a)) with
  | Sum.inl b => b
  | Sum.inr _ => False.elim (by have := Nat.find_spec (loopStrand_fin π a); rw [h] at this; cases this)

private lemma loopStrandEnd_eq_of {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
    (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) (a : α) (n : ℕ) (b : β)
    (hreach : π ((loopStep π)^[n] (Sum.inl a)) = Sum.inl b)
    (hmin : ∀ j < n, (π ((loopStep π)^[j] (Sum.inl a))).isRight) :
    loopStrandEnd π a = b := by
  have hfind : Nat.find (loopStrand_fin π a) = n := by
    refine le_antisymm (Nat.find_min' (loopStrand_fin π a) (by rw [hreach]; rfl)) ?_
    by_contra hlt
    have hspec := Nat.find_spec (loopStrand_fin π a)
    have hr := hmin (Nat.find (loopStrand_fin π a)) (by omega)
    cases h : π ((loopStep π)^[Nat.find (loopStrand_fin π a)] (Sum.inl a)) with
    | inl _ => rw [h] at hr; cases hr
    | inr _ => rw [h] at hspec; cases hspec
  have hval : π ((loopStep π)^[Nat.find (loopStrand_fin π a)] (Sum.inl a)) = Sum.inl b := by
    rw [hfind]; exact hreach
  unfold loopStrandEnd
  split
  · rename_i b' hb'; exact Sum.inl.inj (hb'.symm.trans hval)
  · rename_i l hl; rw [hval] at hl; cases hl

private abbrev loopClosedSet {α β : Type} {k : ℕ} (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) :=
  { l : Fin k // ∀ n : ℕ, (π ((loopStep π)^[n] (Sum.inr l))).isRight }

private def loopClosedFun {α β : Type} {k : ℕ}
    (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) (l : loopClosedSet π) : loopClosedSet π :=
  match h : π (Sum.inr l.1) with
  | Sum.inr l' => ⟨l', fun n => by
      have h1 := l.2 (n + 1)
      have hst : loopStep π (Sum.inr l.1) = Sum.inr l' := by dsimp only [loopStep]; rw [h]
      rwa [Function.iterate_succ_apply, hst] at h1⟩
  | Sum.inl _ => False.elim (by have := l.2 0; rw [Function.iterate_zero_apply, h] at this; cases this)

private lemma loopClosedFun_spec {α β : Type} {k : ℕ}
    (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) (l : loopClosedSet π) :
    π (Sum.inr l.1) = Sum.inr (loopClosedFun π l).1 := by
  unfold loopClosedFun
  split
  · rename_i l' hl'; exact hl'
  · rename_i b hb; exfalso; have := l.2 0; rw [Function.iterate_zero_apply, hb] at this; cases this

private noncomputable def loopClosedPerm {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
    (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) : Equiv.Perm (loopClosedSet π) :=
  Equiv.ofBijective (loopClosedFun π) (Finite.injective_iff_bijective.mp fun l₁ l₂ heq => by
    have h1 := loopClosedFun_spec π l₁
    have h2 := loopClosedFun_spec π l₂
    rw [heq] at h1
    exact Subtype.ext (Sum.inr.inj (π.injective (h1.trans h2.symm))))

private lemma loopClosedPerm_spec {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
    (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) (l : loopClosedSet π) :
    π (Sum.inr l.1) = Sum.inr (loopClosedPerm π l).1 :=
  loopClosedFun_spec π l

private noncomputable def loopCycleCount {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
    (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) : ℕ :=
  permCycleCount (loopClosedPerm π)

set_option maxHeartbeats 800000 in
/-- Abstract strand-contraction and loop-insertion polynomial identity:
for finite `α, β` of size `m` and `k` loops (`Fin k`), for any fixed `σ : α ≃ β`,
the sum of `X^(loop cycles)` over all `π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)` whose induced strand
bijection is `σ` equals `∏_{i=0}^{k-1} (X + (m + i))`. -/
private lemma loop_insertion_poly {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (m : ℕ) (hα : Fintype.card α = m) (k : ℕ) :
    ∀ (σ : α ≃ β),
      (∑ π : (α ⊕ Fin k) ≃ (β ⊕ Fin k),
        @ite (Polynomial ℤ) (∀ a : α, loopStrandEnd π a = σ a) (Classical.propDecidable _)
          (Polynomial.X ^ (loopCycleCount π)) 0) =
      ∏ i ∈ Finset.range k, (Polynomial.X + Polynomial.C ((m + i : ℕ) : ℤ)) := by
  classical
  induction k with
  | zero =>
    intro σ
    rw [Finset.prod_range_zero]
    let π0 : (α ⊕ Fin 0) ≃ (β ⊕ Fin 0) := Equiv.sumCongr σ (Equiv.refl (Fin 0))
    have huniq : ∀ π : (α ⊕ Fin 0) ≃ (β ⊕ Fin 0),
        (∀ a : α, loopStrandEnd π a = σ a) → π = π0 := by
      intro π hπ
      apply Equiv.ext; rintro (a | l)
      · rcases h : π (Sum.inl a) with b | l
        · have heq : loopStrandEnd π a = b := loopStrandEnd_eq_of π a 0 b h (fun _ hj => by omega)
          have hb : b = σ a := heq.symm.trans (hπ a)
          simp [π0, hb]
        · exact Fin.elim0 l
      · exact Fin.elim0 l
    rw [Finset.sum_eq_single π0]
    · have hcond : ∀ a : α, loopStrandEnd π0 a = σ a := fun a =>
        loopStrandEnd_eq_of π0 a 0 (σ a) rfl (fun _ hj => by omega)
      rw [if_pos hcond]
      have hcyc0 : loopCycleCount π0 = 0 := by
        unfold loopCycleCount permCycleCount
        haveI : IsEmpty (loopClosedSet π0) := ⟨fun l => Fin.elim0 l.1⟩
        exact Fintype.card_eq_zero
      simp [hcyc0]
    · intro π _ hne
      exact if_neg (fun hcond => hne (huniq π hcond))
    · intro h; exact absurd (Finset.mem_univ π0) h
  | succ k ih =>
    intro σ
    rw [Finset.prod_range_succ, ← ih σ, mul_comm, add_mul, Finset.mul_sum, Finset.mul_sum]
    -- Split π' : (α ⊕ Fin (k+1)) ≃ (β ⊕ Fin (k+1)) by whether π' (inr last) = inr last or not!
    let last : Fin (k + 1) := Fin.last k
    let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
    let castIn : α ⊕ Fin k → α ⊕ Fin (k + 1) := Sum.map id Fin.castSucc
    let castOut : β ⊕ Fin k → β ⊕ Fin (k + 1) := Sum.map id Fin.castSucc
    have hcastIn_inj : Function.Injective castIn := fun x y h => by
      cases x <;> cases y <;> simp [castIn] at h ⊢ <;> exact h
    have hcastOut_inj : Function.Injective castOut := fun x y h => by
      cases x <;> cases y <;> simp [castOut] at h ⊢ <;> exact h
    have hcastIn_ne_last : ∀ x : α ⊕ Fin k, castIn x ≠ Sum.inr last := by
      rintro (a | l) h <;> simp [castIn, last] at h
    have hcastOut_ne_last : ∀ y : β ⊕ Fin k, castOut y ≠ Sum.inr last := by
      rintro (b | l) h <;> simp [castOut, last] at h
    -- Helper: lift/unlift Fin (k+1) ≠ last to Fin k
    let uncastIn (x : α ⊕ Fin (k + 1)) (hx : x ≠ Sum.inr last) : α ⊕ Fin k :=
      match x with
      | Sum.inl a => Sum.inl a
      | Sum.inr l => Sum.inr (l.castPred (fun h => hx (congrArg Sum.inr h)))
    let uncastOut (y : β ⊕ Fin (k + 1)) (hy : y ≠ Sum.inr last) : β ⊕ Fin k :=
      match y with
      | Sum.inl b => Sum.inl b
      | Sum.inr l => Sum.inr (l.castPred (fun h => hy (congrArg Sum.inr h)))
    have hcastIn_uncast : ∀ x hx, castIn (uncastIn x hx) = x := by
      rintro (a | l) hx
      · rfl
      · simp [castIn, uncastIn, Fin.castSucc_castPred]
    have huncastIn_cast : ∀ x, uncastIn (castIn x) (hcastIn_ne_last x) = x := by
      rintro (a | l)
      · rfl
      · simp [castIn, uncastIn]
    have hcastOut_uncast : ∀ y hy, castOut (uncastOut y hy) = y := by
      rintro (b | l) hy
      · rfl
      · simp [castOut, uncastOut, Fin.castSucc_castPred]
    have huncastOut_cast : ∀ y, uncastOut (castOut y) (hcastOut_ne_last y) = y := by
      rintro (b | l)
      · rfl
      · simp [castOut, uncastOut]
    -- Map 1 (self-loop): π ↦ insertSelfLoop π (maps inr last ↦ inr last)
    let insSelf (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) : (α ⊕ Fin (k + 1)) ≃ (β ⊕ Fin (k + 1)) :=
      { toFun := fun x => if hx : x = Sum.inr last then Sum.inr last else castOut (π (uncastIn x hx))
        invFun := fun y => if hy : y = Sum.inr last then Sum.inr last else castIn (π.symm (uncastOut y hy))
        left_inv := fun x => by
          by_cases hx : x = Sum.inr last
          · simp [hx]
          · simp [hx, hcastOut_ne_last, huncastOut_cast, hcastIn_uncast]
        right_inv := fun y => by
          by_cases hy : y = Sum.inr last
          · simp [hy]
          · simp [hy, hcastIn_ne_last, huncastIn_cast, hcastOut_uncast] }
    -- Map 2 (insert after x₀ ∈ α ⊕ Fin k): (π, x₀) ↦ insAfter π x₀
    let insAfter (π : (α ⊕ Fin k) ≃ (β ⊕ Fin k)) (x₀ : α ⊕ Fin k) :
        (α ⊕ Fin (k + 1)) ≃ (β ⊕ Fin (k + 1)) :=
      { toFun := fun x =>
          if hx : x = Sum.inr last then castOut (π x₀)
          else if uncastIn x hx = x₀ then Sum.inr last
          else castOut (π (uncastIn x hx))
        invFun := fun y =>
          if hy : y = Sum.inr last then castIn x₀
          else if π.symm (uncastOut y hy) = x₀ then Sum.inr last
          else castIn (π.symm (uncastOut y hy))
        left_inv := fun x => by
          dsimp only
          by_cases hx : x = Sum.inr last
          · subst hx
            simp [hcastOut_ne_last, huncastOut_cast]
          · by_cases hx0 : uncastIn x hx = x₀
            · rw [dif_neg hx, if_pos hx0, dif_pos rfl, ← hx0, hcastIn_uncast]
            · simp [hx, hx0, hcastOut_ne_last, huncastOut_cast, hcastIn_uncast]
        right_inv := fun y => by
          dsimp only
          by_cases hy : y = Sum.inr last
          · subst hy
            simp [hcastIn_ne_last, huncastIn_cast]
          · by_cases hy0 : π.symm (uncastOut y hy) = x₀
            · have hy_eq : uncastOut y hy = π x₀ := (Equiv.symm_apply_eq π).mp hy0
              rw [dif_neg hy, if_pos hy0, dif_pos rfl, ← hy_eq, hcastOut_uncast]
            · simp [hy, hy0, hcastIn_ne_last, huncastIn_cast, hcastOut_uncast] }
    -- Equivalence between ((α ⊕ Fin k) ≃ (β ⊕ Fin k)) ⊕ (((α ⊕ Fin k) ≃ (β ⊕ Fin k)) × (α ⊕ Fin k))
    -- and (α ⊕ Fin (k+1)) ≃ (β ⊕ Fin (k+1))
    let eIns : ((α ⊕ Fin k) ≃ (β ⊕ Fin k)) ⊕ (((α ⊕ Fin k) ≃ (β ⊕ Fin k)) × (α ⊕ Fin k)) ≃
        ((α ⊕ Fin (k + 1)) ≃ (β ⊕ Fin (k + 1))) :=
      { toFun := fun s => match s with
          | Sum.inl π => insSelf π
          | Sum.inr (π, x₀) => insAfter π x₀
        invFun := fun π' =>
          if hfix : π' (Sum.inr last) = Sum.inr last then
            Sum.inl
              { toFun := fun x => uncastOut (π' (castIn x)) (fun h =>
                  hcastIn_ne_last x (π'.injective (h.trans hfix.symm)))
                invFun := fun y => uncastIn (π'.symm (castOut y)) (fun h =>
                  hcastOut_ne_last y (by
                    have := congrArg π' h; rw [π'.apply_symm_apply, hfix] at this; exact this))
                left_inv := fun x => by simp [hcastOut_uncast, huncastIn_cast]
                right_inv := fun y => by simp [hcastIn_uncast, huncastOut_cast] }
          else
            let hne_symm : π'.symm (Sum.inr last) ≠ Sum.inr last := fun h =>
              hfix (by have := congrArg π' h; rw [π'.apply_symm_apply] at this; exact this.symm)
            let x₀ : α ⊕ Fin k := uncastIn (π'.symm (Sum.inr last)) hne_symm
            let y₀ : β ⊕ Fin k := uncastOut (π' (Sum.inr last)) hfix
            have hne_out : ∀ x : α ⊕ Fin k, x ≠ x₀ → π' (castIn x) ≠ Sum.inr last := fun x hx h => by
              apply hx
              have h1 : castIn x = π'.symm (Sum.inr last) :=
                π'.injective (h.trans (π'.apply_symm_apply _).symm)
              apply hcastIn_inj
              rw [h1, hcastIn_uncast]
            have hne_in : ∀ y : β ⊕ Fin k, y ≠ y₀ → π'.symm (castOut y) ≠ Sum.inr last := fun y hy h => by
              apply hy
              have h1 : castOut y = π' (Sum.inr last) := by
                have := congrArg π' h; rwa [π'.apply_symm_apply] at this
              apply hcastOut_inj
              rw [h1, hcastOut_uncast]
            Sum.inr (
              ({ toFun := fun (x : α ⊕ Fin k) =>
                  @dite _ (x = x₀) (Classical.propDecidable _) (fun _ => y₀)
                    (fun hx => uncastOut (π' (castIn x)) (hne_out x hx))
                 invFun := fun (y : β ⊕ Fin k) =>
                  @dite _ (y = y₀) (Classical.propDecidable _) (fun _ => x₀)
                    (fun hy => uncastIn (π'.symm (castOut y)) (hne_in y hy))
                 left_inv := fun x => by
                  by_cases hx : x = x₀
                  · subst hx; simp
                  · have hne : uncastOut (π' (castIn x)) (hne_out x hx) ≠ y₀ := by
                      intro heq
                      have h1 : π' (castIn x) = π' (Sum.inr last) := by
                        rw [← hcastOut_uncast (π' (castIn x)) (hne_out x hx), heq, hcastOut_uncast]
                      exact hcastIn_ne_last x (π'.injective h1)
                    simp [hx, hne, hcastOut_uncast, huncastIn_cast]
                 right_inv := fun y => by
                  by_cases hy : y = y₀
                  · subst hy; simp
                  · have hne : uncastIn (π'.symm (castOut y)) (hne_in y hy) ≠ x₀ := by
                      intro heq
                      have h1 : π'.symm (castOut y) = π'.symm (Sum.inr last) := by
                        rw [← hcastIn_uncast (π'.symm (castOut y)) (hne_in y hy), heq, hcastIn_uncast]
                      exact hcastOut_ne_last y (π'.symm.injective h1)
                    simp [hy, hne, hcastIn_uncast, huncastOut_cast] } : (α ⊕ Fin k) ≃ (β ⊕ Fin k)),
              x₀)
        left_inv := fun s => by
          rcases s with π | ⟨π, x₀⟩
          · have hfix : insSelf π (Sum.inr last) = Sum.inr last := by simp [insSelf]
            simp only [hfix, ↓reduceDIte, Sum.inl.injEq]
            apply Equiv.ext; intro x
            simp [insSelf, hcastIn_ne_last, huncastIn_cast, huncastOut_cast]
          · have hfix : insAfter π x₀ (Sum.inr last) ≠ Sum.inr last := by
              simp [insAfter, hcastOut_ne_last]
            have hx0_eq : uncastIn ((insAfter π x₀).symm (Sum.inr last)) (fun h =>
                hfix (by have := congrArg (insAfter π x₀) h; rw [(insAfter π x₀).apply_symm_apply] at this; exact this.symm)) = x₀ := by
              simp [insAfter, huncastIn_cast]
            simp only [hfix, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
            refine ⟨?_, hx0_eq⟩
            apply Equiv.ext; intro x
            dsimp only [Equiv.coe_fn_mk]
            by_cases hx : x = x₀
            · subst hx
              rw [dif_pos hx0_eq.symm]
              simp [insAfter, huncastOut_cast]
            · rw [dif_neg (by rw [hx0_eq]; exact hx)]
              simp [hx, insAfter, hcastIn_ne_last, huncastIn_cast, huncastOut_cast]
        right_inv := fun π' => by
          by_cases hfix : π' (Sum.inr last) = Sum.inr last
          · simp only [hfix, ↓reduceDIte]
            apply Equiv.ext; intro x
            by_cases hx : x = Sum.inr last
            · subst hx; simp [insSelf, hfix]
            · simp [insSelf, hx, hcastIn_uncast, hcastOut_uncast]
          · simp only [hfix, ↓reduceDIte]
            apply Equiv.ext; intro x
            by_cases hx : x = Sum.inr last
            · subst hx; simp [insAfter, hcastOut_uncast]
            · by_cases hx0 : uncastIn x hx = uncastIn (π'.symm (Sum.inr last))
                  (fun h => hfix (by rw [← h, Equiv.apply_symm_apply]))
              · have hx_eq : x = π'.symm (Sum.inr last) := by
                  rw [← hcastIn_uncast x hx, hx0, hcastIn_uncast]
                simp only [insAfter, Equiv.coe_fn_mk, hx, ↓reduceDIte, hx0, ↓reduceIte]
                rw [hx_eq, Equiv.apply_symm_apply]
              · simp [insAfter, hx, hx0, hcastIn_uncast, hcastOut_uncast] }
    -- Helper properties for insSelf and insAfter: strandEnd preserved, loopCycleCount shifts by +1 / +0!
    -- Let's prove both cleanly via step iteration and permCycleCount_firstReturn / permCycleCount_sumCongr!
    have hcard_dom : (Fintype.card (α ⊕ Fin k) : ℤ) = ((m + k : ℕ) : ℤ) := by
      rw [Fintype.card_sum, hα, Fintype.card_fin]
    rw [← Fintype.sum_equiv eIns _ _ (fun _ => rfl), Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · -- Self-loop branch: ∑ π, (if strandEnd (insSelf π) = σ then X^(cyc+1) else 0)
      refine Finset.sum_congr rfl fun π _ => ?_
      have hstep_self : ∀ (n : ℕ) (x : α ⊕ Fin k),
          (loopStep (insSelf π))^[n] (castIn x) = castIn ((loopStep π)^[n] x) := by
        intro n x
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          dsimp only [loopStep]
          simp only [insSelf, Equiv.coe_fn_mk, hcastIn_ne_last, ↓reduceDIte, huncastIn_cast]
          cases π ((loopStep π)^[n] x) <;> rfl
      have hstrand_self : ∀ a : α, loopStrandEnd (insSelf π) a = loopStrandEnd π a := by
        intro a
        set n0 := Nat.find (loopStrand_fin π a)
        have hspec0 := Nat.find_spec (loopStrand_fin π a)
        have hmin0 : ∀ j < n0, (π ((loopStep π)^[j] (Sum.inl a))).isRight := fun j hj => by
          have := Nat.find_min (loopStrand_fin π a) hj
          cases h : π ((loopStep π)^[j] (Sum.inl a)) with | inl _ => simp [h] at this | inr _ => simp
        rcases hπ0 : π ((loopStep π)^[n0] (Sum.inl a)) with b0 | l0
        · have hR : loopStrandEnd π a = b0 := loopStrandEnd_eq_of π a n0 b0 hπ0 hmin0
          rw [hR]
          refine loopStrandEnd_eq_of (insSelf π) a n0 b0 ?_ fun j hj => ?_
          · change insSelf π ((loopStep (insSelf π))^[n0] (castIn (Sum.inl a))) = Sum.inl b0
            rw [hstep_self, show insSelf π (castIn ((loopStep π)^[n0] (Sum.inl a))) =
              castOut (π ((loopStep π)^[n0] (Sum.inl a))) by
              simp only [insSelf, Equiv.coe_fn_mk, hcastIn_ne_last, ↓reduceDIte, huncastIn_cast]]
            rw [hπ0]; rfl
          · change (insSelf π ((loopStep (insSelf π))^[j] (castIn (Sum.inl a)))).isRight
            rw [hstep_self, show insSelf π (castIn ((loopStep π)^[j] (Sum.inl a))) =
              castOut (π ((loopStep π)^[j] (Sum.inl a))) by
              simp only [insSelf, Equiv.coe_fn_mk, hcastIn_ne_last, ↓reduceDIte, huncastIn_cast]]
            have hjr := hmin0 j hj
            cases h : π ((loopStep π)^[j] (Sum.inl a)) with
            | inl _ => rw [h] at hjr; cases hjr
            | inr _ => rfl
        · rw [hπ0] at hspec0; cases hspec0
      have hcyc_self : loopCycleCount (insSelf π) = loopCycleCount π + 1 := by
        unfold loopCycleCount
        have hlast_mem : ∀ n, (insSelf π ((loopStep (insSelf π))^[n] (Sum.inr last))).isRight := by
          intro n
          have hiter : (loopStep (insSelf π))^[n] (Sum.inr last) = Sum.inr last := by
            induction n with
            | zero => rfl
            | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [loopStep, insSelf]
          rw [hiter]; simp [insSelf]
        have hcast_iff : ∀ l : Fin k,
            (∀ n, (insSelf π ((loopStep (insSelf π))^[n] (Sum.inr l.castSucc))).isRight) ↔
            (∀ n, (π ((loopStep π)^[n] (Sum.inr l))).isRight) := by
          intro l
          refine forall_congr' fun n => ?_
          have h1 := hstep_self n (Sum.inr l)
          change (insSelf π ((loopStep (insSelf π))^[n] (castIn (Sum.inr l)))).isRight ↔ _
          rw [h1]
          simp only [insSelf, Equiv.coe_fn_mk, hcastIn_ne_last, ↓reduceDIte, huncastIn_cast]
          cases π ((loopStep π)^[n] (Sum.inr l)) <;> simp [castOut]
        let eC : loopClosedSet π ⊕ Unit ≃ loopClosedSet (insSelf π) :=
          { toFun := fun s => match s with
              | Sum.inl l => ⟨l.1.castSucc, (hcast_iff l.1).mpr l.2⟩
              | Sum.inr () => ⟨last, hlast_mem⟩
            invFun := fun l =>
              if hl : l.1 = last then Sum.inr ()
              else Sum.inl ⟨l.1.castPred hl, (hcast_iff _).mp (by simpa [Fin.castSucc_castPred] using l.2)⟩
            left_inv := fun s => by
              rcases s with ⟨l, hl⟩ | ⟨⟩
              · simp [last, Fin.castSucc_ne_last]
              · simp
            right_inv := fun ⟨l, hl⟩ => by
              by_cases h : l = last
              · subst h; simp
              · simp [h, Fin.castSucc_castPred] }
        have hconj : eC.permCongr (Equiv.sumCongr (loopClosedPerm π) (1 : Equiv.Perm Unit)) =
            loopClosedPerm (insSelf π) := by
          apply Equiv.ext; rintro ⟨l, hl⟩
          apply Subtype.ext
          by_cases h : l = last
          · subst h
            have h1 := loopClosedPerm_spec (insSelf π) ⟨last, hl⟩
            simp only [insSelf, Equiv.coe_fn_mk, ↓reduceDIte, Sum.inr.injEq] at h1
            simp only [Equiv.permCongr_apply, eC, Equiv.coe_fn_symm_mk, ↓reduceDIte,
              Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_fn_mk]
            exact h1
          · simp only [Equiv.permCongr_apply, eC, Equiv.coe_fn_symm_mk, h, ↓reduceDIte,
              Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_mk]
            have h1 := loopClosedPerm_spec (insSelf π) ⟨l, hl⟩
            have h2 := loopClosedPerm_spec π ⟨l.castPred h, (hcast_iff _).mp (by simpa [Fin.castSucc_castPred] using hl)⟩
            have hlne : (Sum.inr l : α ⊕ Fin (k + 1)) ≠ Sum.inr last := fun eq => h (Sum.inr.inj eq)
            simp only [insSelf, Equiv.coe_fn_mk, hlne, ↓reduceDIte, uncastIn] at h1
            rw [h2] at h1
            exact Sum.inr.inj h1
        rw [← hconj, permCycleCount_equivCongr, permCycleCount_sumCongr]
        have hunit : permCycleCount (1 : Equiv.Perm Unit) = 1 := by
          unfold permCycleCount
          exact Fintype.card_unique
        rw [hunit]
      dsimp only [eIns, Equiv.coe_fn_mk]
      simp_rw [hstrand_self]
      split_ifs with hcond
      · rw [hcyc_self, pow_succ, mul_comm]
      · simp
    · -- Non-self-loop branch: ∑ π, ∑ x₀, ... = ∑ π, C (m + k) * ...
      have hconst_one : ∀ p : Polynomial ℤ,
          Polynomial.C ((m + k : ℕ) : ℤ) * p = ∑ _x₀ : α ⊕ Fin k, p := fun p => by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_sum, hα, Fintype.card_fin]
        simp [Polynomial.C_eq_natCast]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [hconst_one]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      -- Show insAfter π x₀ has the exact same loopStrandEnd and loopCycleCount as π!
      let step0 := loopStep π
      let step1 := loopStep (insAfter π x₀)
      -- Clean simulation: for every x : α ⊕ Fin k, if (π ((step0)^[n] x)) reaches Sum.inl b at first n,
      -- then insAfter π x₀ reaches Sum.inl b at some n' with all intermediate steps inr!
      have hreach_inl : ∀ (n : ℕ) (x : α ⊕ Fin k) (b : β),
          π (step0^[n] x) = Sum.inl b →
          (∀ j < n, (π (step0^[j] x)).isRight) →
          ∃ n' : ℕ, insAfter π x₀ (step1^[n'] (castIn x)) = Sum.inl b ∧
            ∀ j < n', (insAfter π x₀ (step1^[j] (castIn x))).isRight := by
        intro n
        induction n with
        | zero =>
          intro x b hπx _
          rw [Function.iterate_zero_apply] at hπx
          by_cases hx : x = x₀
          · subst hx
            refine ⟨1, ?_, fun j hj => ?_⟩
            · have h1 : insAfter π x (castIn x) = Sum.inr last := by
                simp [insAfter, hcastIn_ne_last, huncastIn_cast]
              have h2 : step1 (castIn x) = Sum.inr last := by simp [step1, loopStep, h1]
              simp [h2, insAfter, hπx, castOut]
            · have hj0 : j = 0 := by omega
              subst hj0
              simp [insAfter, hcastIn_ne_last, huncastIn_cast]
          · refine ⟨0, ?_, fun j hj => by omega⟩
            simp [insAfter, hcastIn_ne_last, huncastIn_cast, hx, hπx, castOut]
        | succ n ih =>
          intro x b hπn hmin
          have h0_right := hmin 0 (by omega)
          rcases hπx : π x with b0 | l0
          · simp [hπx] at h0_right
          · have hst0 : step0 x = Sum.inr l0 := by simp [step0, loopStep, hπx]
            have hπn' : π (step0^[n] (Sum.inr l0)) = Sum.inl b := by
              rwa [← hst0, ← Function.iterate_succ_apply]
            have hmin' : ∀ j < n, (π (step0^[j] (Sum.inr l0))).isRight := fun j hj => by
              have := hmin (j + 1) (by omega)
              rwa [Function.iterate_succ_apply, hst0] at this
            obtain ⟨m', hm'_eq, hm'_min⟩ := ih (Sum.inr l0) b hπn' hmin'
            by_cases hx : x = x₀
            · subst hx
              have h1 : insAfter π x (castIn x) = Sum.inr last := by
                simp [insAfter, hcastIn_ne_last, huncastIn_cast]
              have hs1 : step1 (castIn x) = Sum.inr last := by simp [step1, loopStep, h1]
              have h2 : insAfter π x (Sum.inr last) = Sum.inr l0.castSucc := by
                simp [insAfter, hπx, castOut]
              have hs2 : step1 (Sum.inr last) = castIn (Sum.inr l0) := by
                simp [step1, loopStep, h2, castIn]
              refine ⟨m' + 2, ?_, fun j hj => ?_⟩
              · rw [show m' + 2 = m' + 1 + 1 from rfl, Function.iterate_succ_apply, hs1,
                  Function.iterate_succ_apply, hs2]
                exact hm'_eq
              · cases j with
                | zero => simp [h1]
                | succ j =>
                  cases j with
                  | zero => simp [hs1, h2]
                  | succ j =>
                    rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, hs2]
                    exact hm'_min j (by omega)
            · have h1 : insAfter π x₀ (castIn x) = Sum.inr l0.castSucc := by
                simp [insAfter, hcastIn_ne_last, huncastIn_cast, hx, hπx, castOut]
              have hs1 : step1 (castIn x) = castIn (Sum.inr l0) := by
                simp [step1, loopStep, h1, castIn]
              refine ⟨m' + 1, ?_, fun j hj => ?_⟩
              · rw [Function.iterate_succ_apply, hs1]; exact hm'_eq
              · cases j with
                | zero => simp [h1]
                | succ j => rw [Function.iterate_succ_apply, hs1]; exact hm'_min j (by omega)
      have hstrand_after : ∀ a : α, loopStrandEnd (insAfter π x₀) a = loopStrandEnd π a := by
        intro a
        set n0 := Nat.find (loopStrand_fin π a)
        have hspec0 := Nat.find_spec (loopStrand_fin π a)
        have hmin0 : ∀ j < n0, (π (step0^[j] (Sum.inl a))).isRight := fun j hj => by
          have hnot : ¬ (π (step0^[j] (Sum.inl a))).isLeft := Nat.find_min (loopStrand_fin π a) hj
          cases h : π (step0^[j] (Sum.inl a)) with
          | inl _ => rw [h] at hnot; exact absurd rfl hnot
          | inr _ => rfl
        rcases hπ0 : π (step0^[n0] (Sum.inl a)) with b0 | l0
        · have hR : loopStrandEnd π a = b0 := loopStrandEnd_eq_of π a n0 b0 hπ0 hmin0
          rw [hR]
          obtain ⟨n1, hn1_eq, hn1_min⟩ := hreach_inl n0 (Sum.inl a) b0 hπ0 hmin0
          exact loopStrandEnd_eq_of (insAfter π x₀) a n1 b0 hn1_eq hn1_min
        · rw [hπ0] at hspec0; cases hspec0
      -- Now prove loopCycleCount (insAfter π x₀) = loopCycleCount π via permCycleCount_firstReturn!
      have hcyc_after : loopCycleCount (insAfter π x₀) = loopCycleCount π := by
        unfold loopCycleCount
        set p1 := loopClosedPerm (insAfter π x₀)
        set p0 := loopClosedPerm π
        have hp1 : ∀ l, insAfter π x₀ (Sum.inr l.1) = Sum.inr (p1 l).1 := loopClosedPerm_spec _
        have hp0 : ∀ l, π (Sum.inr l.1) = Sum.inr (p0 l).1 := loopClosedPerm_spec _
        -- Show P1 (l.castSucc) ↔ P0 l for all l : Fin k
        have hP_iff : ∀ l : Fin k,
            (∀ n, (insAfter π x₀ (step1^[n] (Sum.inr l.castSucc))).isRight) ↔
            (∀ n, (π (step0^[n] (Sum.inr l))).isRight) := by
          intro l
          constructor
          · intro h1
            by_contra hnot
            push Not at hnot
            have hex : ∃ n, (π (step0^[n] (Sum.inr l))).isLeft := by
              rcases hnot with ⟨n, hn⟩
              exact ⟨n, by cases h : π (step0^[n] (Sum.inr l)) with | inl _ => rfl | inr _ => rw [h] at hn; exact absurd rfl hn⟩
            let m := Nat.find hex
            have hspec : (π (step0^[m] (Sum.inr l))).isLeft := Nat.find_spec hex
            have hmin : ∀ j < m, (π (step0^[j] (Sum.inr l))).isRight := fun j hj => by
              have := Nat.find_min hex hj
              cases h : π (step0^[j] (Sum.inr l)) with | inl _ => rw [h] at this; exact absurd rfl this | inr _ => rfl
            rcases hπm : π (step0^[m] (Sum.inr l)) with b | l'
            · obtain ⟨n1, hn1_eq, _⟩ := hreach_inl m (Sum.inr l) b hπm hmin
              have h1n : (insAfter π x₀ (step1^[n1] (castIn (Sum.inr l)))).isRight := h1 n1
              rw [hn1_eq] at h1n; cases h1n
            · rw [hπm] at hspec; cases hspec
          · intro h0
            -- All iterates from inr l stay in {inr l'.castSucc | P0 l'} ∪ {inr last}
            have hclosed_step : ∀ x : Fin k, (∀ n, (π (step0^[n] (Sum.inr x))).isRight) →
                ∃ y : Fin k, (∀ n, (π (step0^[n] (Sum.inr y))).isRight) ∧
                  π (Sum.inr x) = Sum.inr y := by
              intro x hx
              rcases h : π (Sum.inr x) with b | y
              · exfalso; have := hx 0; simp [h] at this
              · refine ⟨y, fun n => ?_, rfl⟩
                have h1 := hx (n + 1)
                have hst : step0 (Sum.inr x) = Sum.inr y := by simp [step0, loopStep, h]
                rwa [Function.iterate_succ_apply, hst] at h1
            have hinv : ∀ n : ℕ,
                (∃ y : Fin k, (∀ r, (π (step0^[r] (Sum.inr y))).isRight) ∧
                  step1^[n] (Sum.inr l.castSucc) = Sum.inr y.castSucc) ∨
                (step1^[n] (Sum.inr l.castSucc) = Sum.inr last ∧
                  ∃ y : Fin k, (∀ r, (π (step0^[r] (Sum.inr y))).isRight) ∧
                    insAfter π x₀ (Sum.inr last) = Sum.inr y.castSucc) := by
              intro n
              induction n with
              | zero => exact Or.inl ⟨l, h0, rfl⟩
              | succ n ih =>
                rw [Function.iterate_succ_apply']
                rcases ih with ⟨y, hy, heq⟩ | ⟨heq, y, hy, hlast⟩
                · rw [heq]
                  obtain ⟨y', hy', hπy⟩ := hclosed_step y hy
                  by_cases hyx : (Sum.inr y : α ⊕ Fin k) = x₀
                  · refine Or.inr ⟨?_, y', hy', ?_⟩
                    · have h1 : insAfter π x₀ (Sum.inr y.castSucc) = Sum.inr last := by
                        change insAfter π x₀ (castIn (Sum.inr y)) = Sum.inr last
                        simp [insAfter, hcastIn_ne_last, huncastIn_cast, hyx]
                      simp [step1, loopStep, h1]
                    · simp [insAfter, ← hyx, hπy, castOut]
                  · refine Or.inl ⟨y', hy', ?_⟩
                    have h1 : insAfter π x₀ (Sum.inr y.castSucc) = Sum.inr y'.castSucc := by
                      change insAfter π x₀ (castIn (Sum.inr y)) = Sum.inr y'.castSucc
                      simp [insAfter, hcastIn_ne_last, huncastIn_cast, hyx, hπy, castOut]
                    simp [step1, loopStep, h1]
                · rw [heq]
                  refine Or.inl ⟨y, hy, ?_⟩
                  simp [step1, loopStep, hlast]
            intro n
            rcases hinv n with ⟨y, hy, heq⟩ | ⟨heq, y, _, hlast⟩
            · rw [heq]
              obtain ⟨y', _, hπy⟩ := hclosed_step y hy
              by_cases hyx : (Sum.inr y : α ⊕ Fin k) = x₀
              · have h1 : insAfter π x₀ (Sum.inr y.castSucc) = Sum.inr last := by
                  change insAfter π x₀ (castIn (Sum.inr y)) = Sum.inr last
                  simp [insAfter, hcastIn_ne_last, huncastIn_cast, hyx]
                simp [h1]
              · have h1 : insAfter π x₀ (Sum.inr y.castSucc) = Sum.inr y'.castSucc := by
                  change insAfter π x₀ (castIn (Sum.inr y)) = Sum.inr y'.castSucc
                  simp [insAfter, hcastIn_ne_last, huncastIn_cast, hyx, hπy, castOut]
                simp [h1]
            · rw [heq, hlast]; simp
        -- Apply permCycleCount_firstReturn to p1 with predicate Q l := l.1 ≠ last!
        let Q (l : loopClosedSet (insAfter π x₀)) : Prop := l.1 ≠ last
        have hmeetQ : ∀ l : loopClosedSet (insAfter π x₀), ∃ r : ℕ, Q (p1^[r] l) := by
          intro l
          by_cases hl : l.1 = last
          · refine ⟨1, ?_⟩
            change (p1 l).1 ≠ last
            intro heq
            have h1 := hp1 l
            rw [hl, heq] at h1
            exact hcastOut_ne_last (π x₀) (by simpa [insAfter] using h1)
          · exact ⟨0, hl⟩
        let eQ : { l : loopClosedSet (insAfter π x₀) // Q l } ≃ loopClosedSet π :=
          { toFun := fun l => ⟨l.1.1.castPred l.2, (hP_iff _).mp (by simpa [Fin.castSucc_castPred] using l.1.2)⟩
            invFun := fun l => ⟨⟨l.1.castSucc, (hP_iff l.1).mpr l.2⟩, Fin.castSucc_ne_last l.1⟩
            left_inv := fun ⟨⟨l, hl⟩, hne⟩ => by apply Subtype.ext; apply Subtype.ext; simp [Fin.castSucc_castPred]
            right_inv := fun ⟨l, hl⟩ => by apply Subtype.ext; simp }
        let q0 : Equiv.Perm { l : loopClosedSet (insAfter π x₀) // Q l } := eQ.symm.permCongr p0
        have hq0_first : ∀ a : { l : loopClosedSet (insAfter π x₀) // Q l },
            ∃ r : ℕ, 0 < r ∧ (q0 a).1 = p1^[r] a.1 ∧ ∀ j, 0 < j → j < r → ¬ Q (p1^[j] a.1) := by
          intro ⟨⟨l, hl⟩, hne⟩
          let x : Fin k := l.castPred hne
          have hx_cast : x.castSucc = l := Fin.castSucc_castPred l hne
          have hx_mem : ∀ n, (π (step0^[n] (Sum.inr x))).isRight :=
            (hP_iff x).mp (by simpa [hx_cast] using hl)
          have h0 := hp0 ⟨x, hx_mem⟩
          by_cases hx0 : (Sum.inr x : α ⊕ Fin k) = x₀
          · -- Takes 2 steps: l ↦ last ↦ (p0 x).castSucc
            refine ⟨2, by omega, ?_, fun j hj1 hj2 => ?_⟩
            · have hj_eq : (p1 ⟨l, hl⟩).1 = last := by
                have h1 := hp1 ⟨l, hl⟩
                have h2 : insAfter π x₀ (Sum.inr l) = Sum.inr last := by
                  rw [← hx_cast]
                  change insAfter π x₀ (castIn (Sum.inr x)) = Sum.inr last
                  simp [insAfter, hcastIn_ne_last, huncastIn_cast, hx0]
                rw [h2] at h1; exact (Sum.inr.inj h1).symm
              have hstep2 : (p1 (p1 ⟨l, hl⟩)).1 = (p0 ⟨x, hx_mem⟩).1.castSucc := by
                have h1 := hp1 (p1 ⟨l, hl⟩)
                rw [hj_eq] at h1
                have h2 : insAfter π x₀ (Sum.inr last) = Sum.inr (p0 ⟨x, hx_mem⟩).1.castSucc := by
                  simp [insAfter, ← hx0, h0, castOut]
                rw [h2] at h1; exact (Sum.inr.inj h1).symm
              apply Subtype.ext
              change (p0 ⟨x, hx_mem⟩).1.castSucc = (p1 (p1 ⟨l, hl⟩)).1
              exact hstep2.symm
            · have hj1' : j = 1 := by omega
              subst hj1'
              change ¬ ((p1 ⟨l, hl⟩).1 ≠ last)
              rw [not_not]
              have h1 := hp1 ⟨l, hl⟩
              have h2 : insAfter π x₀ (Sum.inr l) = Sum.inr last := by
                rw [← hx_cast]
                change insAfter π x₀ (castIn (Sum.inr x)) = Sum.inr last
                simp [insAfter, hcastIn_ne_last, huncastIn_cast, hx0]
              rw [h2] at h1; exact (Sum.inr.inj h1).symm
          · -- Takes 1 step: l ↦ (p0 x).castSucc
            refine ⟨1, by omega, ?_, fun j hj1 hj2 => by omega⟩
            apply Subtype.ext
            change (p0 ⟨x, hx_mem⟩).1.castSucc = (p1 ⟨l, hl⟩).1
            have h1 := hp1 ⟨l, hl⟩
            have h2 : insAfter π x₀ (Sum.inr l) = Sum.inr (p0 ⟨x, hx_mem⟩).1.castSucc := by
              rw [← hx_cast]
              change insAfter π x₀ (castIn (Sum.inr x)) = Sum.inr (p0 ⟨x, hx_mem⟩).1.castSucc
              simp [insAfter, hcastIn_ne_last, huncastIn_cast, hx0, h0, castOut]
            rw [h2] at h1; exact Sum.inr.inj h1
        have hfirst := permCycleCount_firstReturn p1 Q hmeetQ q0 hq0_first
        have hq0_cyc : permCycleCount q0 = permCycleCount p0 := permCycleCount_equivCongr eQ.symm p0
        rw [← hfirst, hq0_cyc]
      dsimp only [eIns, Equiv.coe_fn_mk]
      simp_rw [hstrand_after]
      split_ifs with hcond
      · rw [hcyc_after]
      · rfl

end

/-- Multinomial divisibility: if `∑ i ∈ s, f i = N`, then `∏ i ∈ s, (f i)! ∣ N!`. -/
lemma prod_factorial_dvd_factorial_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (f i).factorial) ∣ (∑ i ∈ s, f i).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul : (f a).factorial * (∑ i ∈ s, f i).factorial ∣ (f a + ∑ i ∈ s, f i).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add (f a) (∑ i ∈ s, f i)
    exact dvd_trans (Nat.mul_dvd_mul_left (f a).factorial ih) hmul

/-- **Lemma 3.3**: Single-vertex removal (regularity, polynomial identity (E), and (E')). -/
theorem lem_3_3_quad_elim_proved {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (d : ℕ) (hreg : IsRegular H d) (hV : 2 ≤ Fintype.card V) (w : V) :
    (∀ σ : nonLoopIn H w ≃ nonLoopOut H w, IsRegular (elimDigraph H w σ) d) ∧
    (circuitPoly H =
      (∏ i ∈ Finset.range (adjMatrix H w w),
        (Polynomial.X + Polynomial.C (((d - adjMatrix H w w + i : ℕ) : ℤ)))) *
      (∑ σ : nonLoopIn H w ≃ nonLoopOut H w, circuitPoly (elimDigraph H w σ))) ∧
    (let M := adjMatrix H
     circuitEval M d =
      (-1 : ℤ) ^ (M w w) * ((M w w).factorial : ℤ) *
        ∑ R : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R },
          (profileCount M w R.1 : ℤ) * circuitEval (subMatrix M w + R.1) d) := by
  classical
  -- Step 1: Apply Lemma 5.1 with S = Finset.univ.erase w (nonempty since |V| ≥ 2)
  let S : Finset V := Finset.univ.erase w
  have hS_ne : S.Nonempty := by
    have hcard : S.card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    exact Finset.card_pos.mp (by omega)
  have hsplit := lem_5_1_quad_split_proved H d hreg S hS_ne
  -- Note: {v : V // v ∈ S} ≃ {v : V // v ≠ w}, and {v : V // v ∉ S} ≃ Unit (just w!)
  have hmemS : ∀ v : V, v ∈ S ↔ v ≠ w := fun v => by simp [S]
  let eVS : { v : V // v ∈ S } ≃ { v : V // v ≠ w } :=
    Equiv.subtypeEquivRight hmemS
  -- Identify PartialTransition H S with inArcs H w ≃ outArcs H w
  let ePT : PartialTransition H S ≃ (inArcs H w ≃ outArcs H w) :=
    { toFun := fun πT => πT ⟨w, by simp [S]⟩
      invFun := fun πw u =>
        have hu : u.1 = w := by have := u.2; simp [S] at this; exact this
        hu ▸ πw
      left_inv := fun πT => by
        funext u
        have hu : u.1 = w := by have := u.2; simp [S] at this; exact this
        rcases u with ⟨v, hv⟩
        dsimp at hu; subst hu; rfl
      right_inv := fun πw => rfl }
  -- Identify inArcs H w ≃ nonLoopIn H w ⊕ Fin k and outArcs H w ≃ nonLoopOut H w ⊕ Fin k
  set k := adjMatrix H w w
  let Loops := { a : H.Arc // H.tail a = w ∧ H.head a = w }
  have hcard_loops : Fintype.card Loops = k := by
    rw [Fintype.card_subtype]; rfl
  let eL : Loops ≃ Fin k := Fintype.equivFinOfCardEq hcard_loops
  let eInW : inArcs H w ≃ nonLoopIn H w ⊕ Fin k :=
    { toFun := fun a =>
        if ht : H.tail a.1 = w then Sum.inr (eL ⟨a.1, ht, a.2⟩)
        else Sum.inl ⟨a.1, a.2, ht⟩
      invFun := fun s => match s with
        | Sum.inl a => ⟨a.1, a.2.1⟩
        | Sum.inr i => ⟨(eL.symm i).1, (eL.symm i).2.2⟩
      left_inv := fun a => by
        by_cases ht : H.tail a.1 = w
        · simp [ht]
        · simp [ht]
      right_inv := fun s => by
        rcases s with a | i
        · simp [a.2.2]
        · simp [(eL.symm i).2.1] }
  let eOutW : outArcs H w ≃ nonLoopOut H w ⊕ Fin k :=
    { toFun := fun a =>
        if hh : H.head a.1 = w then Sum.inr (eL ⟨a.1, a.2, hh⟩)
        else Sum.inl ⟨a.1, a.2, hh⟩
      invFun := fun s => match s with
        | Sum.inl a => ⟨a.1, a.2.1⟩
        | Sum.inr i => ⟨(eL.symm i).1, (eL.symm i).2.1⟩
      left_inv := fun a => by
        by_cases hh : H.head a.1 = w
        · simp [hh]
        · simp [hh]
      right_inv := fun s => by
        rcases s with a | i
        · simp [a.2.2]
        · simp [(eL.symm i).2.2] }
  have hcard_nli : Fintype.card (nonLoopIn H w) = d - k := by
    have h1 : Fintype.card (inArcs H w) = Fintype.card (nonLoopIn H w) + k := by
      rw [Fintype.card_congr eInW, Fintype.card_sum, Fintype.card_fin]
    have h2 : Fintype.card (inArcs H w) = d := by rw [Fintype.card_subtype]; exact hreg.1 w
    omega
  -- Check regularity of elimDigraph H w σ directly via in/out bijections
  have hreg_elim : ∀ σ : nonLoopIn H w ≃ nonLoopOut H w, IsRegular (elimDigraph H w σ) d := by
    intro σ
    constructor
    · intro v
      let eIn : inArcs (elimDigraph H w σ) v ≃ inArcs H v.1 :=
        { toFun := fun b => match b with
            | ⟨Sum.inl a, hb⟩ => ⟨a.1, congrArg Subtype.val hb⟩
            | ⟨Sum.inr e, hb⟩ => ⟨(σ e).1, congrArg Subtype.val hb⟩
          invFun := fun a =>
            if ht : H.tail a.1 = w then
              let e := σ.symm ⟨a.1, ht, a.2.symm ▸ v.2⟩
              ⟨Sum.inr e, Subtype.ext (by
                change H.head (σ e).1 = v.1
                have h1 : (σ e).1 = a.1 := congrArg Subtype.val (σ.apply_symm_apply _)
                rw [h1]; exact a.2)⟩
            else
              ⟨Sum.inl ⟨a.1, ht, a.2.symm ▸ v.2⟩, Subtype.ext a.2⟩
          left_inv := fun b => by
            rcases b with ⟨⟨a, ha1, ha2⟩ | e, hb⟩
            · apply Subtype.ext; dsimp only; rw [dif_neg ha1]
            · apply Subtype.ext; dsimp only; rw [dif_pos (σ e).2.1]
              exact congrArg Sum.inr (σ.symm_apply_apply e)
          right_inv := fun a => by
            apply Subtype.ext; dsimp only
            by_cases ht : H.tail a.1 = w
            · rw [dif_pos ht]
              change (σ (σ.symm ⟨a.1, ht, a.2.symm ▸ v.2⟩)).1 = a.1
              exact congrArg Subtype.val (σ.apply_symm_apply ⟨a.1, ht, a.2.symm ▸ v.2⟩)
            · rw [dif_neg ht] }
      rw [← Fintype.card_subtype, Fintype.card_congr eIn, Fintype.card_subtype]
      exact hreg.1 v.1
    · intro v
      let eOut : outArcs (elimDigraph H w σ) v ≃ outArcs H v.1 :=
        { toFun := fun b => match b with
            | ⟨Sum.inl a, hb⟩ => ⟨a.1, congrArg Subtype.val hb⟩
            | ⟨Sum.inr e, hb⟩ => ⟨e.1, congrArg Subtype.val hb⟩
          invFun := fun a =>
            if hh : H.head a.1 = w then
              ⟨Sum.inr ⟨a.1, hh, a.2.symm ▸ v.2⟩, Subtype.ext a.2⟩
            else
              ⟨Sum.inl ⟨a.1, a.2.symm ▸ v.2, hh⟩, Subtype.ext a.2⟩
          left_inv := fun b => by
            rcases b with ⟨⟨a, ha1, ha2⟩ | ⟨e, he1, he2⟩, hb⟩
            · apply Subtype.ext; dsimp only; rw [dif_neg ha2]
            · apply Subtype.ext; dsimp only; rw [dif_pos he1]
          right_inv := fun a => by
            apply Subtype.ext; dsimp only
            by_cases hh : H.head a.1 = w
            · rw [dif_pos hh]
            · rw [dif_neg hh] }
      rw [← Fintype.card_subtype, Fintype.card_congr eOut, Fintype.card_subtype]
      exact hreg.2 v.1
  -- Part 2: Prove polynomial identity (E) by rewriting Lemma 5.1's sum over πT via loop_insertion_poly
  have hpolyE : circuitPoly H =
      (∏ i ∈ Finset.range k, (Polynomial.X + Polynomial.C (((d - k + i : ℕ) : ℤ)))) *
      (∑ σ : nonLoopIn H w ≃ nonLoopOut H w, circuitPoly (elimDigraph H w σ)) := by
    rw [hsplit.1]
    -- Map PartialTransition H S ≃ ((nonLoopIn H w ⊕ Fin k) ≃ (nonLoopOut H w ⊕ Fin k))
    let eComb : PartialTransition H S ≃ ((nonLoopIn H w ⊕ Fin k) ≃ (nonLoopOut H w ⊕ Fin k)) :=
      ePT.trans (Equiv.equivCongr eInW eOutW)
    -- For each πT, let σOf πT : nonLoopIn H w ≃ nonLoopOut H w be induced by walkEnd!
    have hwalk_eq : ∀ πT : PartialTransition H S,
        ∃ σ : nonLoopIn H w ≃ nonLoopOut H w,
          circuitPoly (splitDigraph H S πT) = circuitPoly (elimDigraph H w σ) ∧
          (∀ e : nonLoopIn H w, (σ e).1 = (walkEnd H S πT ⟨e.1, (hmemS _).mpr e.2.2, by simp [S, e.2.1]⟩).1) := by
      intro πT
      obtain ⟨fWalk, hfWalk⟩ := walkEnd_bijective H d hreg S πT
      let eEx : nonLoopIn H w ≃ { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S } :=
        Equiv.subtypeEquivRight fun a => by simp [S, and_comm]
      let eEn : { a : H.Arc // H.tail a ∉ S ∧ H.head a ∈ S } ≃ nonLoopOut H w :=
        Equiv.subtypeEquivRight fun a => by simp [S]
      let σ : nonLoopIn H w ≃ nonLoopOut H w := (eEx.trans fWalk).trans eEn
      refine ⟨σ, ?_, fun e => hfWalk (eEx e)⟩
      let eA : (splitDigraph H S πT).Arc ≃ (elimDigraph H w σ).Arc :=
        Equiv.sumCongr
          (Equiv.subtypeEquivRight fun a => by simp [S])
          eEx.symm
      exact circuitPoly_eq_of_equiv (splitDigraph H S πT) (elimDigraph H w σ) eVS eA
        (fun b => by rcases b with a | e <;> rfl)
        (fun b => by
          rcases b with a | e
          · rfl
          · apply Subtype.ext
            change H.head (σ (eEx.symm e)).1 = H.head (walkEnd H S πT e).1
            have h1 : (σ (eEx.symm e)).1 = (walkEnd H S πT e).1 := by
              change (fWalk (eEx (eEx.symm e))).1 = (walkEnd H S πT e).1
              rw [eEx.apply_symm_apply]
              exact hfWalk e
            rw [h1])
    let σOf (πT : PartialTransition H S) : nonLoopIn H w ≃ nonLoopOut H w :=
      (hwalk_eq πT).choose
    have hσ_poly : ∀ πT, circuitPoly (splitDigraph H S πT) = circuitPoly (elimDigraph H w (σOf πT)) :=
      fun πT => (hwalk_eq πT).choose_spec.1
    have hσ_walk : ∀ πT (e : nonLoopIn H w),
        (σOf πT e).1 = (walkEnd H S πT ⟨e.1, (hmemS _).mpr e.2.2, by simp [S, e.2.1]⟩).1 :=
      fun πT => (hwalk_eq πT).choose_spec.2
    -- Group sum over πT by σOf πT
    rw [← Finset.sum_fiberwise_of_maps_to (g := σOf) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hpull :
        (∑ πT ∈ Finset.univ.filter (fun πT => σOf πT = σ),
          Polynomial.X ^ cycInsideT H S πT * circuitPoly (splitDigraph H S πT)) =
        (∑ πT : PartialTransition H S,
          if σOf πT = σ then Polynomial.X ^ cycInsideT H S πT else 0) *
          circuitPoly (elimDigraph H w σ) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun πT _ => ?_
      split_ifs with h
      · rw [hσ_poly, h]
      · simp
    rw [hpull]
    congr 1
    -- Translate sum over πT to sum over π = eComb πT and match loop_insertion_poly!
    have hmatch := loop_insertion_poly (α := nonLoopIn H w) (β := nonLoopOut H w) (d - k) hcard_nli k σ
    rw [← hmatch]
    refine Fintype.sum_equiv eComb _ _ fun πT => ?_
    -- Show: (σOf πT = σ ↔ ∀ a, loopStrandEnd (eComb πT) a = σ a) and cycInsideT H S πT = loopCycleCount (eComb πT)
    let π := eComb πT
    let stepπ := loopStep π
    have hstep_agree : ∀ (n : ℕ) (x : inArcs H w),
        (hhn : H.head ((partialStep H S πT)^[n] x.1) = w) →
        (∀ j < n, H.head ((partialStep H S πT)^[j] x.1) = w) →
        (stepπ^[n] (eInW x)) = eInW ⟨(partialStep H S πT)^[n] x.1, hhn⟩ := by
      intro n
      induction n with
      | zero => intro x _ _; rfl
      | succ n ih =>
        intro x hhn hmin
        have hn_w : H.head ((partialStep H S πT)^[n] x.1) = w := hmin n (by omega)
        have hprev := ih x hn_w (fun j hj => hmin j (by omega))
        rw [Function.iterate_succ_apply', hprev]
        have hstep_val : (partialStep H S πT)^[n + 1] x.1 =
            (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[n] x.1, hn_w⟩).1 := by
          rw [Function.iterate_succ_apply']
          have hns : H.head ((partialStep H S πT)^[n] x.1) ∉ S := by simp [S, hn_w]
          simp only [partialStep, hns, ↓reduceDIte]
          have hsub : ∀ {v : V} (hv : H.head ((partialStep H S πT)^[n] x.1) = v) (hvs : v ∉ S),
              (πT ⟨H.head ((partialStep H S πT)^[n] x.1), hns⟩
                ⟨(partialStep H S πT)^[n] x.1, rfl⟩).1 =
              (πT ⟨v, hvs⟩ ⟨(partialStep H S πT)^[n] x.1, hv⟩).1 := by
            intro v hv hvs; subst hv; rfl
          exact hsub hn_w (by simp [S])
        have hhead_next : H.head (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[n] x.1, hn_w⟩).1 = w := by
          rw [← hstep_val]; exact hhn
        have hπ_val : π (eInW ⟨(partialStep H S πT)^[n] x.1, hn_w⟩) =
            eOutW (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[n] x.1, hn_w⟩) := by
          simp [π, eComb, ePT]
        have htail_next : H.tail (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[n] x.1, hn_w⟩).1 = w :=
          (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[n] x.1, hn_w⟩).2
        simp only [stepπ, loopStep, hπ_val, eOutW, Equiv.coe_fn_mk, hhead_next, ↓reduceDIte]
        simp only [eInW, Equiv.coe_fn_mk]
        have ht2 : H.tail ((partialStep H S πT)^[n + 1] x.1) = w := by rw [hstep_val]; exact htail_next
        simp only [ht2, ↓reduceDIte, Sum.inr.injEq]
        congr 1; apply Subtype.ext; exact hstep_val.symm
    have hstrand_eq : ∀ (e : nonLoopIn H w), loopStrandEnd π e = σOf πT e := by
      intro e
      let ex : { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S } :=
        ⟨e.1, (hmemS _).mpr e.2.2, by simp [S, e.2.1]⟩
      let m := Nat.find (exit_reaches_S H S πT ex.1 ex.2.1 ex.2.2)
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        have hspec : H.head ((partialStep H S πT)^[m] ex.1) ∈ S :=
          Nat.find_spec (exit_reaches_S H S πT ex.1 ex.2.1 ex.2.2)
        rw [hm0] at hspec; exact ex.2.2 hspec
      have hmin_w : ∀ j < m, H.head ((partialStep H S πT)^[j] e.1) = w := fun j hj => by
        have := Nat.find_min (exit_reaches_S H S πT ex.1 ex.2.1 ex.2.2) hj
        simp [S] at this; exact this
      have hspec_ne : H.head ((partialStep H S πT)^[m] e.1) ≠ w := by
        have := Nat.find_spec (exit_reaches_S H S πT ex.1 ex.2.1 ex.2.2)
        exact (hmemS _).mp this
      have hwalk_last : (partialStep H S πT)^[m] e.1 =
          (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[m - 1] e.1, hmin_w (m - 1) (by omega)⟩).1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos, Function.iterate_succ_apply']
        have hns : H.head ((partialStep H S πT)^[m - 1] e.1) ∉ S := by
          simp [S, hmin_w (m - 1) (by omega)]
        simp only [partialStep, hns, ↓reduceDIte]
        have hsub : ∀ {v : V} (hv : H.head ((partialStep H S πT)^[m - 1] e.1) = v) (hvs : v ∉ S),
            (πT ⟨H.head ((partialStep H S πT)^[m - 1] e.1), hns⟩
              ⟨(partialStep H S πT)^[m - 1] e.1, rfl⟩).1 =
            (πT ⟨v, hvs⟩ ⟨(partialStep H S πT)^[m - 1] e.1, hv⟩).1 := by
          intro v hv hvs; subst hv; rfl
        exact hsub (hmin_w (m - 1) (by omega)) (by simp [S])
      have heIn_e : eInW ⟨e.1, e.2.1⟩ = Sum.inl e := by simp [eInW, e.2.2]
      refine loopStrandEnd_eq_of π e (m - 1) (σOf πT e) ?_ fun j hj => ?_
      · rw [show (loopStep π)^[m - 1] (Sum.inl e) = stepπ^[m - 1] (eInW ⟨e.1, e.2.1⟩) by rw [heIn_e],
          hstep_agree (m - 1) ⟨e.1, e.2.1⟩ (hmin_w (m - 1) (by omega))
            (fun j hj => hmin_w j (by omega))]
        have hπ_val : π (eInW ⟨(partialStep H S πT)^[m - 1] e.1, hmin_w (m - 1) (by omega)⟩) =
            eOutW (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[m - 1] e.1, hmin_w (m - 1) (by omega)⟩) := by
          simp [π, eComb, ePT]
        rw [hπ_val]
        have hhne : H.head (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[m - 1] e.1, hmin_w (m - 1) (by omega)⟩).1 ≠ w := by
          rw [← hwalk_last]; exact hspec_ne
        simp only [eOutW, Equiv.coe_fn_mk, hhne, ↓reduceDIte, Sum.inl.injEq]
        apply Subtype.ext
        rw [hσ_walk πT e]
        exact hwalk_last.symm
      · rw [show (loopStep π)^[j] (Sum.inl e) = stepπ^[j] (eInW ⟨e.1, e.2.1⟩) by rw [heIn_e],
          hstep_agree j ⟨e.1, e.2.1⟩ (hmin_w j (by omega))
            (fun r hr => hmin_w r (by omega))]
        have hπ_val : π (eInW ⟨(partialStep H S πT)^[j] e.1, hmin_w j (by omega)⟩) =
            eOutW (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[j] e.1, hmin_w j (by omega)⟩) := by
          simp [π, eComb, ePT]
        rw [hπ_val]
        have hstep_j : (partialStep H S πT)^[j + 1] e.1 =
            (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[j] e.1, hmin_w j (by omega)⟩).1 := by
          rw [Function.iterate_succ_apply']
          have hns : H.head ((partialStep H S πT)^[j] e.1) ∉ S := by simp [S, hmin_w j (by omega)]
          simp only [partialStep, hns, ↓reduceDIte]
          have hsub : ∀ {v : V} (hv : H.head ((partialStep H S πT)^[j] e.1) = v) (hvs : v ∉ S),
              (πT ⟨H.head ((partialStep H S πT)^[j] e.1), hns⟩
                ⟨(partialStep H S πT)^[j] e.1, rfl⟩).1 =
              (πT ⟨v, hvs⟩ ⟨(partialStep H S πT)^[j] e.1, hv⟩).1 := by
            intro v hv hvs; subst hv; rfl
          exact hsub (hmin_w j (by omega)) (by simp [S])
        have hhw : H.head (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[j] e.1, hmin_w j (by omega)⟩).1 = w := by
          rw [← hstep_j]; exact hmin_w (j + 1) (by omega)
        simp [eOutW, hhw]
    change (if σOf πT = σ then Polynomial.X ^ cycInsideT H S πT else 0) =
      (@ite (Polynomial ℤ) (∀ e : nonLoopIn H w, loopStrandEnd π e = σ e) (Classical.propDecidable _) (Polynomial.X ^ loopCycleCount π) 0)
    simp_rw [hstrand_eq]
    by_cases hc : σOf πT = σ
    · rw [if_pos hc, if_pos (fun e => by rw [hc])]
      congr 1
      -- Show cycInsideT H S πT = loopCycleCount (eComb πT) via permCycleCount_equivCongr
      have hclosed_loop : ∀ a : H.Arc,
          (∀ n : ℕ, H.head ((partialStep H S πT)^[n] a) ∉ S) →
          H.tail a = w ∧ H.head a = w := by
        intro a ha
        have hha : H.head a = w := by have := ha 0; simp [S] at this; exact this
        have hta : H.tail a = w := by
          by_contra hne
          rcases exit_reaches_S H S πT a ((hmemS _).mpr hne) (by simp [S, hha]) with ⟨n, hn⟩
          exact ha n hn
        exact ⟨hta, hha⟩
      have hclosed_iff : ∀ l : Fin k,
          (∀ n : ℕ, (π (stepπ^[n] (Sum.inr l))).isRight) ↔
          (∀ n : ℕ, H.head ((partialStep H S πT)^[n] (eL.symm l).1) ∉ S) := by
        intro l
        have heIn_l : eInW ⟨(eL.symm l).1, (eL.symm l).2.2⟩ = Sum.inr l := by
          simp [eInW, (eL.symm l).2.1]
        constructor
        · intro hr
          have hall : ∀ n : ℕ, H.head ((partialStep H S πT)^[n] (eL.symm l).1) = w := by
            intro n
            induction n using Nat.strongRecOn with
            | ind n ih =>
              cases n with
              | zero => exact (eL.symm l).2.2
              | succ m =>
                have hmin : ∀ j ≤ m, H.head ((partialStep H S πT)^[j] (eL.symm l).1) = w :=
                  fun j hj => ih j (by omega)
                have hstep_m : (partialStep H S πT)^[m + 1] (eL.symm l).1 =
                    (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[m] (eL.symm l).1, hmin m (le_refl m)⟩).1 := by
                  rw [Function.iterate_succ_apply']
                  have hns : H.head ((partialStep H S πT)^[m] (eL.symm l).1) ∉ S := by
                    simp [S, hmin m (le_refl m)]
                  simp only [partialStep, hns, ↓reduceDIte]
                  have hsub : ∀ {v : V} (hv : H.head ((partialStep H S πT)^[m] (eL.symm l).1) = v) (hvs : v ∉ S),
                      (πT ⟨H.head ((partialStep H S πT)^[m] (eL.symm l).1), hns⟩
                        ⟨(partialStep H S πT)^[m] (eL.symm l).1, rfl⟩).1 =
                      (πT ⟨v, hvs⟩ ⟨(partialStep H S πT)^[m] (eL.symm l).1, hv⟩).1 := by
                    intro v hv hvs; subst hv; rfl
                  exact hsub (hmin m (le_refl m)) (by simp [S])
                have hrm := hr m
                rw [← heIn_l, hstep_agree m ⟨(eL.symm l).1, (eL.symm l).2.2⟩ (hmin m (le_refl m))
                  (fun j hj => hmin j (le_of_lt hj))] at hrm
                have hπ_val : π (eInW ⟨(partialStep H S πT)^[m] (eL.symm l).1, hmin m (le_refl m)⟩) =
                    eOutW (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[m] (eL.symm l).1, hmin m (le_refl m)⟩) := by
                  simp [π, eComb, ePT]
                rw [hπ_val] at hrm
                rw [hstep_m]
                by_contra hne
                simp [eOutW, hne] at hrm
          intro n; simp [S, hall n]
        · intro ha n
          have hmin : ∀ j ≤ n, H.head ((partialStep H S πT)^[j] (eL.symm l).1) = w := fun j _ => by
            have := ha j; simp [S] at this; exact this
          rw [← heIn_l, hstep_agree n ⟨(eL.symm l).1, (eL.symm l).2.2⟩ (hmin n (le_refl n))
            (fun j hj => hmin j (le_of_lt hj))]
          have hπ_val : π (eInW ⟨(partialStep H S πT)^[n] (eL.symm l).1, hmin n (le_refl n)⟩) =
              eOutW (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[n] (eL.symm l).1, hmin n (le_refl n)⟩) := by
            simp [π, eComb, ePT]
          rw [hπ_val]
          have hstep_n : (partialStep H S πT)^[n + 1] (eL.symm l).1 =
              (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[n] (eL.symm l).1, hmin n (le_refl n)⟩).1 := by
            rw [Function.iterate_succ_apply']
            have hns : H.head ((partialStep H S πT)^[n] (eL.symm l).1) ∉ S := ha n
            simp only [partialStep, hns, ↓reduceDIte]
            have hsub : ∀ {v : V} (hv : H.head ((partialStep H S πT)^[n] (eL.symm l).1) = v) (hvs : v ∉ S),
                (πT ⟨H.head ((partialStep H S πT)^[n] (eL.symm l).1), hns⟩
                  ⟨(partialStep H S πT)^[n] (eL.symm l).1, rfl⟩).1 =
                (πT ⟨v, hvs⟩ ⟨(partialStep H S πT)^[n] (eL.symm l).1, hv⟩).1 := by
              intro v hv hvs; subst hv; rfl
            exact hsub (hmin n (le_refl n)) (by simp [S])
          have hhw : H.head (πT ⟨w, by simp [S]⟩ ⟨(partialStep H S πT)^[n] (eL.symm l).1, hmin n (le_refl n)⟩).1 = w := by
            rw [← hstep_n]; have := ha (n + 1); simp [S] at this; exact this
          simp [eOutW, hhw]
      -- Equivalence between closedTArcs H S πT and { l : Fin k // ∀ n, (π (stepπ^[n] (Sum.inr l))).isRight }
      let eClosed : closedTArcs H S πT ≃ { l : Fin k // ∀ n : ℕ, (π (stepπ^[n] (Sum.inr l))).isRight } :=
        { toFun := fun a =>
            ⟨eL ⟨a.1, hclosed_loop a.1 a.2⟩, (hclosed_iff _).mpr (by simpa using a.2)⟩
          invFun := fun l => ⟨(eL.symm l.1).1, (hclosed_iff l.1).mp l.2⟩
          left_inv := fun a => by apply Subtype.ext; simp
          right_inv := fun l => by apply Subtype.ext; simp }
      unfold cycInsideT loopCycleCount
      rw [← permCycleCount_equivCongr eClosed (closedTPerm H S πT)]
      congr 1
      apply Equiv.ext
      intro l
      apply Subtype.ext
      have hπl : π (Sum.inr l.1) = eOutW (πT ⟨w, by simp [S]⟩ ⟨(eL.symm l.1).1, (eL.symm l.1).2.2⟩) := by
        have heIn_l : eInW ⟨(eL.symm l.1).1, (eL.symm l.1).2.2⟩ = Sum.inr l.1 := by
          simp [eInW, (eL.symm l.1).2.1]
        rw [← heIn_l]; simp [π, eComb, ePT]
      have hha : H.head (πT ⟨w, by simp [S]⟩ ⟨(eL.symm l.1).1, (eL.symm l.1).2.2⟩).1 = w := by
        have h1 := ((hclosed_iff l.1).mp l.2) 1
        have hns : H.head (eL.symm l.1).1 ∉ S := by simp [S, (eL.symm l.1).2.2]
        have hstep1 : partialStep H S πT (eL.symm l.1).1 =
            (πT ⟨w, by simp [S]⟩ ⟨(eL.symm l.1).1, (eL.symm l.1).2.2⟩).1 := by
          simp only [partialStep, hns, ↓reduceDIte]
          have hsub : ∀ {v : V} (hv : H.head (eL.symm l.1).1 = v) (hvs : v ∉ S),
              (πT ⟨H.head (eL.symm l.1).1, hns⟩ ⟨(eL.symm l.1).1, rfl⟩).1 =
              (πT ⟨v, hvs⟩ ⟨(eL.symm l.1).1, hv⟩).1 := by
            intro v hv hvs; subst hv; rfl
          exact hsub (eL.symm l.1).2.2 (by simp [S])
        simp only [Function.iterate_one, hstep1] at h1
        simp [S] at h1; exact h1
      have hπl_inr : π (Sum.inr l.1) =
          Sum.inr (eL ⟨(πT ⟨w, by simp [S]⟩ ⟨(eL.symm l.1).1, (eL.symm l.1).2.2⟩).1,
            (πT ⟨w, by simp [S]⟩ ⟨(eL.symm l.1).1, (eL.symm l.1).2.2⟩).2, hha⟩) := by
        rw [hπl]; simp [eOutW, hha]
      have hLHS : (eClosed.permCongr (closedTPerm H S πT) l).1 =
          eL ⟨(πT ⟨w, by simp [S]⟩ ⟨(eL.symm l.1).1, (eL.symm l.1).2.2⟩).1,
            (πT ⟨w, by simp [S]⟩ ⟨(eL.symm l.1).1, (eL.symm l.1).2.2⟩).2, hha⟩ := by
        change eL ⟨partialStep H S πT (eL.symm l.1).1, _⟩ = _
        congr 1; apply Subtype.ext
        have hns : H.head (eL.symm l.1).1 ∉ S := by simp [S, (eL.symm l.1).2.2]
        simp only [partialStep, hns, ↓reduceDIte]
        have hsub : ∀ {v : V} (hv : H.head (eL.symm l.1).1 = v) (hvs : v ∉ S),
            (πT ⟨H.head (eL.symm l.1).1, hns⟩ ⟨(eL.symm l.1).1, rfl⟩).1 =
            (πT ⟨v, hvs⟩ ⟨(eL.symm l.1).1, hv⟩).1 := by
          intro v hv hvs; subst hv; rfl
        exact hsub (eL.symm l.1).2.2 (by simp [S])
      rw [hLHS]
      exact Sum.inr.inj (hπl_inr.symm.trans (loopClosedPerm_spec π l))
    · rw [if_neg hc, if_neg (fun h => hc (Equiv.ext h))]
  refine ⟨hreg_elim, hpolyE, ?_⟩
  -- Part 3: Evaluate (E) at x = -d and group σ by profile R!
  dsimp only
  set M := adjMatrix H
  have heval_poly := congrArg (Polynomial.eval (-(d : ℤ))) hpolyE
  rw [circuitPoly_eval_eq_circuitEval H d, Polynomial.eval_mul, Polynomial.eval_prod,
    crowdsharp_polynomial_eval_sum] at heval_poly
  have hk_le_d : k ≤ d := by
    have h1 : k = (Finset.univ.filter fun a : H.Arc => H.tail a = w ∧ H.head a = w).card := rfl
    have h2 : (Finset.univ.filter fun a : H.Arc => H.tail a = w ∧ H.head a = w) ⊆
        (Finset.univ.filter fun a : H.Arc => H.head a = w) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.2
    calc k ≤ (Finset.univ.filter fun a : H.Arc => H.head a = w).card := Finset.card_le_card h2
      _ = d := hreg.1 w
  have hpref :
      (∏ i ∈ Finset.range k,
        (Polynomial.X + Polynomial.C (((d - k + i : ℕ) : ℤ))).eval (-(d : ℤ))) =
      (-1 : ℤ) ^ k * (k.factorial : ℤ) := by
    have hterm : ∀ i ∈ Finset.range k,
        (Polynomial.X + Polynomial.C (((d - k + i : ℕ) : ℤ))).eval (-(d : ℤ)) =
        (-1 : ℤ) * ((k - i : ℕ) : ℤ) := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hrev : ∏ i ∈ Finset.range k, ((k - i : ℕ) : ℤ) = (k.factorial : ℤ) := by
      rw [← Nat.cast_prod]
      congr 1
      clear hterm heval_poly hpolyE hreg_elim
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.factorial_succ]
        rw [ih, mul_comm]
    exact hrev
  rw [hpref] at heval_poly
  rw [heval_poly]
  congr 1
  -- Define profile R(σ) for each σ : nonLoopIn H w ≃ nonLoopOut H w
  let prof (σ : nonLoopIn H w ≃ nonLoopOut H w) :
      Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ :=
    Matrix.of fun u v =>
      (Finset.univ.filter fun e : nonLoopIn H w => H.tail e.1 = u.1 ∧ H.head (σ e).1 = v.1).card
  have hprof_valid : ∀ σ, ValidProfile M w (prof σ) := by
    intro σ
    constructor
    · intro u
      have hbi : ∑ v : { v : V // v ≠ w }, prof σ u v =
          (Finset.univ.filter fun e : nonLoopIn H w => H.tail e.1 = u.1).card := by
        simp only [prof, Matrix.of_apply]
        rw [← Finset.card_biUnion]
        · congr 1; ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨⟨H.head (σ e).1, (σ e).2.2⟩, h, rfl⟩⟩
        · intro v₁ _ v₂ _ hne
          exact Finset.disjoint_left.mpr fun e he₁ he₂ =>
            hne (Subtype.ext ((Finset.mem_filter.mp he₁).2.2.symm.trans (Finset.mem_filter.mp he₂).2.2))
      rw [hbi]
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2, e.2.1⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨⟨a, ha.2, ha.1.symm ▸ u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩, rfl⟩
    · intro v
      have hbi : ∑ u : { v : V // v ≠ w }, prof σ u v =
          (Finset.univ.filter fun e : nonLoopIn H w => H.head (σ e).1 = v.1).card := by
        simp only [prof, Matrix.of_apply]
        rw [← Finset.card_biUnion]
        · congr 1; ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨⟨H.tail e.1, e.2.2⟩, rfl, h⟩⟩
        · intro u₁ _ u₂ _ hne
          exact Finset.disjoint_left.mpr fun e he₁ he₂ =>
            hne (Subtype.ext ((Finset.mem_filter.mp he₁).2.1.symm.trans (Finset.mem_filter.mp he₂).2.1))
      rw [hbi]
      refine Finset.card_bij (fun e _ => (σ e).1) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (σ e).2.1, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ h; exact σ.injective (Subtype.ext h)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        let e := σ.symm ⟨a, ha.1, ha.2.symm ▸ v.2⟩
        refine ⟨e, ?_, congrArg Subtype.val (σ.apply_symm_apply ⟨a, ha.1, ha.2.symm ▸ v.2⟩)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (σ e).1 = a := congrArg Subtype.val (σ.apply_symm_apply _)
        rw [h1]; exact ha.2
  have hadj_elim : ∀ σ, adjMatrix (elimDigraph H w σ) = subMatrix M w + prof σ := by
    intro σ
    ext u v
    change (Finset.univ.filter fun b : (elimDigraph H w σ).Arc =>
      (elimDigraph H w σ).tail b = u ∧ (elimDigraph H w σ).head b = v).card =
      M u.1 v.1 + prof σ u v
    let A1 := Finset.univ.filter fun a : { a : H.Arc // H.tail a ≠ w ∧ H.head a ≠ w } =>
      H.tail a.1 = u.1 ∧ H.head a.1 = v.1
    let A2 := Finset.univ.filter fun e : nonLoopIn H w =>
      H.tail e.1 = u.1 ∧ H.head (σ e).1 = v.1
    have hcard_sum :
        (Finset.univ.filter fun b : (elimDigraph H w σ).Arc =>
          (elimDigraph H w σ).tail b = u ∧ (elimDigraph H w σ).head b = v).card =
        A1.card + A2.card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
        ← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun b => match b with
            | ⟨Sum.inl a, hb⟩ => Sum.inl ⟨a, congrArg Subtype.val hb.1, congrArg Subtype.val hb.2⟩
            | ⟨Sum.inr e, hb⟩ => Sum.inr ⟨e, congrArg Subtype.val hb.1, congrArg Subtype.val hb.2⟩
          invFun := fun s => match s with
            | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, Subtype.ext ha.1, Subtype.ext ha.2⟩
            | Sum.inr ⟨e, he⟩ => ⟨Sum.inr e, Subtype.ext he.1, Subtype.ext he.2⟩
          left_inv := fun b => by rcases b with ⟨_ | _, _⟩ <;> rfl
          right_inv := fun s => by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
    rw [hcard_sum]
    congr 1
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    · intro a₁ _ a₂ _ h; exact Subtype.ext h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ⟨⟨a, ha.1.symm ▸ u.2, ha.2.symm ▸ v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  -- Count the fiber {σ | prof σ = R} = profileCount M w R via flat non-dependent Index subtype!
  have hfiber_count : ∀ R : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R },
      (Finset.univ.filter fun σ : nonLoopIn H w ≃ nonLoopOut H w => prof σ = R.1).card =
        profileCount M w R.1 := by
    intro R
    let C := (Finset.univ.filter fun σ : nonLoopIn H w ≃ nonLoopOut H w => prof σ = R.1).card
    let D := ∏ u : { v : V // v ≠ w }, ∏ v : { v : V // v ≠ w }, (R.1 u v).factorial
    have hD_pos : 0 < D := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.factorial_pos _
    have hR_le_d : ∀ u v : { v : V // v ≠ w }, R.1 u v ≤ d := by
      intro u v
      have h1 : R.1 u v ≤ M u.1 w := by
        calc R.1 u v ≤ ∑ v', R.1 u v' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          _ = M u.1 w := R.2.1 u
      have h2 : M u.1 w ≤ d := by
        have := ((isRegular_iff_adjMatrix H d).mp hreg).1 w
        calc M u.1 w ≤ ∑ u' : V, M u' w :=
            Finset.single_le_sum (f := fun u' : V => M u' w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u.1)
          _ = d := this
      omega
    -- Flat non-dependent index type of triples (u, v, i) with i < R u v!
    let Idx := { t : { v : V // v ≠ w } × { v : V // v ≠ w } × Fin (d + 1) // t.2.2.val < R.1 t.1 t.2.1 }
    letI : DecidableEq Idx := inferInstanceAs
      (DecidableEq { t : { v : V // v ≠ w } × { v : V // v ≠ w } × Fin (d + 1) // t.2.2.val < R.1 t.1 t.2.1 })
    letI : Fintype Idx := inferInstanceAs
      (Fintype { t : { v : V // v ≠ w } × { v : V // v ≠ w } × Fin (d + 1) // t.2.2.val < R.1 t.1 t.2.1 })
    let InBij := { f : nonLoopIn H w ≃ Idx // ∀ e : nonLoopIn H w, (f e).1.1.1 = H.tail e.1 }
    let OutBij := { f : nonLoopOut H w ≃ Idx // ∀ e : nonLoopOut H w, (f e).1.2.1.1 = H.head e.1 }
    letI : Fintype InBij := inferInstanceAs
      (Fintype { f : nonLoopIn H w ≃ Idx // ∀ e : nonLoopIn H w, (f e).1.1.1 = H.tail e.1 })
    letI : Fintype OutBij := inferInstanceAs
      (Fintype { f : nonLoopOut H w ≃ Idx // ∀ e : nonLoopOut H w, (f e).1.2.1.1 = H.head e.1 })
    have hcard_Idx_uv : ∀ u v : { v : V // v ≠ w },
        Fintype.card { t : Idx // t.1.1 = u ∧ t.1.2.1 = v } = R.1 u v := by
      intro u v
      rw [Fintype.card_subtype, ← Fintype.card_fin (R.1 u v)]
      refine Finset.card_bij (fun t ht => ⟨t.1.2.2.val, by
          have h := t.2; have hp := (Finset.mem_filter.mp ht).2; rw [hp.1, hp.2] at h; exact h⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := (Finset.mem_filter.mp ht₁).2
        have h2 := (Finset.mem_filter.mp ht₂).2
        apply Subtype.ext; apply Prod.ext (h1.1.trans h2.1.symm)
        apply Prod.ext (h1.2.trans h2.2.symm)
        exact Fin.ext (congrArg (fun x : Fin (R.1 u v) => x.val) heq)
      · intro i _
        have hlt : i.val < d + 1 := Nat.lt_succ_of_le (le_trans (le_of_lt i.isLt) (hR_le_d u v))
        exact ⟨⟨(u, v, ⟨i.val, hlt⟩), i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, Fin.ext rfl⟩
    have hcard_Idx_u : ∀ u : { v : V // v ≠ w },
        Fintype.card { t : Idx // t.1.1 = u } = M u.1 w := by
      intro u
      rw [Fintype.card_subtype, ← R.2.1 u]
      have hbi : (Finset.univ.filter fun t : Idx => t.1.1 = u).card =
          ∑ v : { v : V // v ≠ w }, (Finset.univ.filter fun t : Idx => t.1.1 = u ∧ t.1.2.1 = v).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext t; simp
        · intro v₁ _ v₂ _ hne
          exact Finset.disjoint_left.mpr fun t ht₁ ht₂ =>
            hne ((Finset.mem_filter.mp ht₁).2.2.symm.trans (Finset.mem_filter.mp ht₂).2.2)
      rw [hbi]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Fintype.card_subtype, hcard_Idx_uv u v]
    have hcard_Idx_v : ∀ v : { v : V // v ≠ w },
        Fintype.card { t : Idx // t.1.2.1 = v } = M w v.1 := by
      intro v
      rw [Fintype.card_subtype, ← R.2.2 v]
      have hbi : (Finset.univ.filter fun t : Idx => t.1.2.1 = v).card =
          ∑ u : { v : V // v ≠ w }, (Finset.univ.filter fun t : Idx => t.1.1 = u ∧ t.1.2.1 = v).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext t; simp
        · intro u₁ _ u₂ _ hne
          exact Finset.disjoint_left.mpr fun t ht₁ ht₂ =>
            hne ((Finset.mem_filter.mp ht₁).2.1.symm.trans (Finset.mem_filter.mp ht₂).2.1)
      rw [hbi]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Fintype.card_subtype, hcard_Idx_uv u v]
    have hcard_In : Fintype.card InBij = ∏ u : { v : V // v ≠ w }, (M u.1 w).factorial := by
      have hcard_Pi : Fintype.card (∀ u : { v : V // v ≠ w },
          { e : nonLoopIn H w // H.tail e.1 = u.1 } ≃ { t : Idx // t.1.1 = u }) =
          ∏ u : { v : V // v ≠ w }, (M u.1 w).factorial := by
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl fun u _ => ?_
        have h1 : Fintype.card { e : nonLoopIn H w // H.tail e.1 = u.1 } = M u.1 w := by
          rw [Fintype.card_subtype]
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2, e.2.1⟩
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact ⟨⟨a, ha.2, ha.1.symm ▸ u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩, rfl⟩
        rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq h1)
          (Fintype.equivFinOfCardEq (hcard_Idx_u u))), Fintype.card_perm, Fintype.card_fin]
      rw [← hcard_Pi]
      refine Fintype.card_congr
        { toFun := fun f u =>
            { toFun := fun e => ⟨f.1 e.1, Subtype.ext ((f.2 e.1).trans e.2)⟩
              invFun := fun t => ⟨f.1.symm t.1, by
                have h1 := f.2 (f.1.symm t.1)
                rw [f.1.apply_symm_apply, t.2] at h1; exact h1.symm⟩
              left_inv := fun e => by apply Subtype.ext; exact f.1.symm_apply_apply e.1
              right_inv := fun t => by apply Subtype.ext; exact f.1.apply_symm_apply t.1 }
          invFun := fun F =>
            ⟨{ toFun := fun e => (F ⟨H.tail e.1, e.2.2⟩ ⟨e, rfl⟩).1
               invFun := fun t => ((F t.1.1).symm ⟨t, rfl⟩).1
               left_inv := fun e => by
                 dsimp only
                 have hu : (F ⟨H.tail e.1, e.2.2⟩ ⟨e, rfl⟩).1.1.1 = ⟨H.tail e.1, e.2.2⟩ :=
                   (F ⟨H.tail e.1, e.2.2⟩ ⟨e, rfl⟩).2
                 have hsub : ∀ {u' : { v : V // v ≠ w }} (hu' : u' = ⟨H.tail e.1, e.2.2⟩)
                     (t : { t : Idx // t.1.1 = u' }),
                     ((F u').symm t).1 = ((F ⟨H.tail e.1, e.2.2⟩).symm ⟨t.1, hu' ▸ t.2⟩).1 := by
                   intro u' hu' t; subst hu'; rfl
                 rw [hsub hu]
                 exact congrArg Subtype.val ((F ⟨H.tail e.1, e.2.2⟩).symm_apply_apply ⟨e, rfl⟩)
               right_inv := fun t => by
                 dsimp only
                 have hu : (⟨H.tail ((F t.1.1).symm ⟨t, rfl⟩).1.1, ((F t.1.1).symm ⟨t, rfl⟩).1.2.2⟩ :
                     { v : V // v ≠ w }) = t.1.1 := Subtype.ext ((F t.1.1).symm ⟨t, rfl⟩).2
                 have hsub : ∀ {u' : { v : V // v ≠ w }} (hu' : u' = t.1.1)
                     (a : { e : nonLoopIn H w // H.tail e.1 = u'.1 }),
                     (F u' a).1 = (F t.1.1 ⟨a.1, hu' ▸ a.2⟩).1 := by
                   intro u' hu' a; subst hu'; rfl
                 rw [hsub hu]
                 exact congrArg Subtype.val ((F t.1.1).apply_symm_apply ⟨t, rfl⟩) },
             fun e => congrArg Subtype.val (F ⟨H.tail e.1, e.2.2⟩ ⟨e, rfl⟩).2⟩
          left_inv := fun f => by apply Subtype.ext; apply Equiv.ext; intro e; rfl
          right_inv := fun F => by
            funext u; apply Equiv.ext; intro ⟨e, he⟩; apply Subtype.ext; dsimp only
            have hu : (⟨H.tail e.1, e.2.2⟩ : { v : V // v ≠ w }) = u := Subtype.ext he
            have hsub : ∀ {u' : { v : V // v ≠ w }} (hu' : u' = u)
                (a : { e : nonLoopIn H w // H.tail e.1 = u'.1 }),
                (F u' a).1 = (F u ⟨a.1, hu' ▸ a.2⟩).1 := by
              intro u' hu' a; subst hu'; rfl
            exact hsub hu ⟨e, rfl⟩ }
    have hcard_Out : Fintype.card OutBij = ∏ v : { v : V // v ≠ w }, (M w v.1).factorial := by
      have hcard_Pi : Fintype.card (∀ v : { v : V // v ≠ w },
          { f : nonLoopOut H w // H.head f.1 = v.1 } ≃ { t : Idx // t.1.2.1 = v }) =
          ∏ v : { v : V // v ≠ w }, (M w v.1).factorial := by
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl fun v _ => ?_
        have h1 : Fintype.card { f : nonLoopOut H w // H.head f.1 = v.1 } = M w v.1 := by
          rw [Fintype.card_subtype]
          refine Finset.card_bij (fun f _ => f.1) ?_ ?_ ?_
          · intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2.1, (Finset.mem_filter.mp hf).2⟩
          · intro f₁ _ f₂ _ h; exact Subtype.ext h
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact ⟨⟨a, ha.1, ha.2.symm ▸ v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, rfl⟩
        rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq h1)
          (Fintype.equivFinOfCardEq (hcard_Idx_v v))), Fintype.card_perm, Fintype.card_fin]
      rw [← hcard_Pi]
      refine Fintype.card_congr
        { toFun := fun f v =>
            { toFun := fun e => ⟨f.1 e.1, Subtype.ext ((f.2 e.1).trans e.2)⟩
              invFun := fun t => ⟨f.1.symm t.1, by
                have h1 := f.2 (f.1.symm t.1)
                rw [f.1.apply_symm_apply, t.2] at h1; exact h1.symm⟩
              left_inv := fun e => by apply Subtype.ext; exact f.1.symm_apply_apply e.1
              right_inv := fun t => by apply Subtype.ext; exact f.1.apply_symm_apply t.1 }
          invFun := fun F =>
            ⟨{ toFun := fun e => (F ⟨H.head e.1, e.2.2⟩ ⟨e, rfl⟩).1
               invFun := fun t => ((F t.1.2.1).symm ⟨t, rfl⟩).1
               left_inv := fun e => by
                 dsimp only
                 have hv : (F ⟨H.head e.1, e.2.2⟩ ⟨e, rfl⟩).1.1.2.1 = ⟨H.head e.1, e.2.2⟩ :=
                   (F ⟨H.head e.1, e.2.2⟩ ⟨e, rfl⟩).2
                 have hsub : ∀ {v' : { v : V // v ≠ w }} (hv' : v' = ⟨H.head e.1, e.2.2⟩)
                     (t : { t : Idx // t.1.2.1 = v' }),
                     ((F v').symm t).1 = ((F ⟨H.head e.1, e.2.2⟩).symm ⟨t.1, hv' ▸ t.2⟩).1 := by
                   intro v' hv' t; subst hv'; rfl
                 rw [hsub hv]
                 exact congrArg Subtype.val ((F ⟨H.head e.1, e.2.2⟩).symm_apply_apply ⟨e, rfl⟩)
               right_inv := fun t => by
                 dsimp only
                 have hv : (⟨H.head ((F t.1.2.1).symm ⟨t, rfl⟩).1.1, ((F t.1.2.1).symm ⟨t, rfl⟩).1.2.2⟩ :
                     { v : V // v ≠ w }) = t.1.2.1 := Subtype.ext ((F t.1.2.1).symm ⟨t, rfl⟩).2
                 have hsub : ∀ {v' : { v : V // v ≠ w }} (hv' : v' = t.1.2.1)
                     (a : { f : nonLoopOut H w // H.head f.1 = v'.1 }),
                     (F v' a).1 = (F t.1.2.1 ⟨a.1, hv' ▸ a.2⟩).1 := by
                   intro v' hv' a; subst hv'; rfl
                 rw [hsub hv]
                 exact congrArg Subtype.val ((F t.1.2.1).apply_symm_apply ⟨t, rfl⟩) },
             fun e => congrArg Subtype.val (F ⟨H.head e.1, e.2.2⟩ ⟨e, rfl⟩).2⟩
          left_inv := fun f => by apply Subtype.ext; apply Equiv.ext; intro e; rfl
          right_inv := fun F => by
            funext v; apply Equiv.ext; intro ⟨e, he⟩; apply Subtype.ext; dsimp only
            have hv : (⟨H.head e.1, e.2.2⟩ : { v : V // v ≠ w }) = v := Subtype.ext he
            have hsub : ∀ {v' : { v : V // v ≠ w }} (hv' : v' = v)
                (a : { f : nonLoopOut H w // H.head f.1 = v'.1 }),
                (F v' a).1 = (F v ⟨a.1, hv' ▸ a.2⟩).1 := by
              intro v' hv' a; subst hv'; rfl
            exact hsub hv ⟨e, rfl⟩ }
    -- Map (fIn, fOut) ↦ fIn.trans fOut.symm has every fiber over {σ | prof σ = R} of size D!
    let proj : InBij × OutBij → nonLoopIn H w ≃ nonLoopOut H w :=
      fun p => p.1.1.trans p.2.1.symm
    have hproj_mem : ∀ p : InBij × OutBij,
        proj p ∈ Finset.univ.filter (fun σ : nonLoopIn H w ≃ nonLoopOut H w => prof σ = R.1) := by
      intro ⟨fIn, fOut⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext u v
      change (Finset.univ.filter fun e : nonLoopIn H w =>
        H.tail e.1 = u.1 ∧ H.head (fOut.1.symm (fIn.1 e)).1 = v.1).card = R.1 u v
      rw [← Fintype.card_subtype, ← hcard_Idx_uv u v]
      refine Fintype.card_congr
        { toFun := fun e => ⟨fIn.1 e.1, Subtype.ext ((fIn.2 e.1).trans e.2.1), by
            have h1 := fOut.2 (fOut.1.symm (fIn.1 e.1))
            rw [fOut.1.apply_symm_apply] at h1
            exact Subtype.ext (h1.trans e.2.2)⟩
          invFun := fun t => ⟨fIn.1.symm t.1, by
            have h1 := fIn.2 (fIn.1.symm t.1); rw [fIn.1.apply_symm_apply, t.2.1] at h1; exact h1.symm, by
            rw [fIn.1.apply_symm_apply]
            have h1 := fOut.2 (fOut.1.symm t.1); rw [fOut.1.apply_symm_apply, t.2.2] at h1; exact h1.symm⟩
          left_inv := fun e => by apply Subtype.ext; exact fIn.1.symm_apply_apply e.1
          right_inv := fun t => by apply Subtype.ext; exact fIn.1.apply_symm_apply t.1 }
    have hfiber_D : ∀ σ ∈ Finset.univ.filter (fun σ : nonLoopIn H w ≃ nonLoopOut H w => prof σ = R.1),
        (Finset.univ.filter fun p : InBij × OutBij => proj p = σ).card = D := by
      intro σ hσ
      have hprofσ : prof σ = R.1 := (Finset.mem_filter.mp hσ).2
      have hcard_Fib : Fintype.card (∀ u v : { v : V // v ≠ w },
          { e : nonLoopIn H w // H.tail e.1 = u.1 ∧ H.head (σ e).1 = v.1 } ≃
          { t : Idx // t.1.1 = u ∧ t.1.2.1 = v }) = D := by
        simp only [Fintype.card_pi, D]
        refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
        have h1 : Fintype.card { e : nonLoopIn H w // H.tail e.1 = u.1 ∧ H.head (σ e).1 = v.1 } = R.1 u v := by
          rw [Fintype.card_subtype, ← hprofσ]; rfl
        rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq h1)
          (Fintype.equivFinOfCardEq (hcard_Idx_uv u v))), Fintype.card_perm, Fintype.card_fin]
      rw [← hcard_Fib, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun p u v =>
            have hp_eq : ∀ x, σ x = p.1.2.1.symm (p.1.1.1 x) := fun x =>
              congrArg (fun f => f x) p.2.symm
            { toFun := fun e => ⟨p.1.1.1 e.1, Subtype.ext ((p.1.1.2 e.1).trans e.2.1), by
                have h1 : p.1.2.1 (σ e.1) = p.1.1.1 e.1 := by
                  rw [hp_eq, p.1.2.1.apply_symm_apply]
                rw [← h1]; exact Subtype.ext ((p.1.2.2 (σ e.1)).trans e.2.2)⟩
              invFun := fun t => ⟨p.1.1.1.symm t.1, by
                have h1 := p.1.1.2 (p.1.1.1.symm t.1); rw [p.1.1.1.apply_symm_apply, t.2.1] at h1; exact h1.symm, by
                have h1 : p.1.2.1 (σ (p.1.1.1.symm t.1)) = t.1 := by
                  rw [hp_eq, p.1.2.1.apply_symm_apply, p.1.1.1.apply_symm_apply]
                have h2 := p.1.2.2 (σ (p.1.1.1.symm t.1)); rw [h1, t.2.2] at h2; exact h2.symm⟩
              left_inv := fun e => by apply Subtype.ext; exact p.1.1.1.symm_apply_apply e.1
              right_inv := fun t => by apply Subtype.ext; exact p.1.1.1.apply_symm_apply t.1 }
          invFun := fun g =>
            let fInEquiv : nonLoopIn H w ≃ Idx :=
              { toFun := fun e => (g ⟨H.tail e.1, e.2.2⟩ ⟨H.head (σ e).1, (σ e).2.2⟩ ⟨e, rfl, rfl⟩).1
                invFun := fun t => ((g t.1.1 t.1.2.1).symm ⟨t, rfl, rfl⟩).1
                left_inv := fun e => by
                  dsimp only
                  have hspec := (g ⟨H.tail e.1, e.2.2⟩ ⟨H.head (σ e).1, (σ e).2.2⟩ ⟨e, rfl, rfl⟩).2
                  have hsub : ∀ {u' v' : { v : V // v ≠ w }}
                      (hu' : u' = ⟨H.tail e.1, e.2.2⟩) (hv' : v' = ⟨H.head (σ e).1, (σ e).2.2⟩)
                      (t : { t : Idx // t.1.1 = u' ∧ t.1.2.1 = v' }),
                      ((g u' v').symm t).1 =
                      ((g ⟨H.tail e.1, e.2.2⟩ ⟨H.head (σ e).1, (σ e).2.2⟩).symm ⟨t.1, hu' ▸ t.2.1, hv' ▸ t.2.2⟩).1 := by
                    intro u' v' hu' hv' t; subst hu'; subst hv'; rfl
                  rw [hsub hspec.1 hspec.2]
                  exact congrArg Subtype.val ((g ⟨H.tail e.1, e.2.2⟩ ⟨H.head (σ e).1, (σ e).2.2⟩).symm_apply_apply ⟨e, rfl, rfl⟩)
                right_inv := fun t => by
                  dsimp only
                  have hspec := ((g t.1.1 t.1.2.1).symm ⟨t, rfl, rfl⟩).2
                  have hu : (⟨H.tail ((g t.1.1 t.1.2.1).symm ⟨t, rfl, rfl⟩).1.1,
                      ((g t.1.1 t.1.2.1).symm ⟨t, rfl, rfl⟩).1.2.2⟩ : { v : V // v ≠ w }) = t.1.1 :=
                    Subtype.ext hspec.1
                  have hv : (⟨H.head (σ ((g t.1.1 t.1.2.1).symm ⟨t, rfl, rfl⟩).1).1,
                      (σ ((g t.1.1 t.1.2.1).symm ⟨t, rfl, rfl⟩).1).2.2⟩ : { v : V // v ≠ w }) = t.1.2.1 :=
                    Subtype.ext hspec.2
                  have hsub : ∀ {u' v' : { v : V // v ≠ w }} (hu' : u' = t.1.1) (hv' : v' = t.1.2.1)
                      (a : { e : nonLoopIn H w // H.tail e.1 = u'.1 ∧ H.head (σ e).1 = v'.1 }),
                      (g u' v' a).1 = (g t.1.1 t.1.2.1 ⟨a.1, hu' ▸ a.2.1, hv' ▸ a.2.2⟩).1 := by
                    intro u' v' hu' hv' a; subst hu'; subst hv'; rfl
                  rw [hsub hu hv]
                  exact congrArg Subtype.val ((g t.1.1 t.1.2.1).apply_symm_apply ⟨t, rfl, rfl⟩) }
            let fIn : InBij := ⟨fInEquiv, fun e =>
              congrArg Subtype.val (g ⟨H.tail e.1, e.2.2⟩ ⟨H.head (σ e).1, (σ e).2.2⟩ ⟨e, rfl, rfl⟩).2.1⟩
            let fOut : OutBij := ⟨σ.symm.trans fInEquiv, fun f => by
              have h1 := (g ⟨H.tail (σ.symm f).1, (σ.symm f).2.2⟩
                ⟨H.head (σ (σ.symm f)).1, (σ (σ.symm f)).2.2⟩ ⟨σ.symm f, rfl, rfl⟩).2.2
              have h2 : H.head (σ (σ.symm f)).1 = H.head f.1 := by rw [σ.apply_symm_apply]
              exact (congrArg Subtype.val h1).trans h2⟩
            ⟨(fIn, fOut), by
              apply Equiv.ext; intro e
              change σ (fInEquiv.symm (fInEquiv e)) = σ e
              rw [fInEquiv.symm_apply_apply]⟩
          left_inv := fun ⟨⟨fIn, fOut⟩, hp⟩ => by
            apply Subtype.ext; apply Prod.ext
            · apply Subtype.ext; apply Equiv.ext; intro e; rfl
            · apply Subtype.ext; apply Equiv.ext; intro f
              change fIn.1 (σ.symm f) = fOut.1 f
              have := congrArg (fun e => fOut.1 (e (σ.symm f))) hp
              dsimp [proj] at this
              rw [fOut.1.apply_symm_apply, σ.apply_symm_apply] at this
              exact this
          right_inv := fun g => by
            funext u v; apply Equiv.ext; intro ⟨e, he1, he2⟩; apply Subtype.ext; dsimp only
            have hu : (⟨H.tail e.1, e.2.2⟩ : { v : V // v ≠ w }) = u := Subtype.ext he1
            have hv : (⟨H.head (σ e).1, (σ e).2.2⟩ : { v : V // v ≠ w }) = v := Subtype.ext he2
            have hsub : ∀ {u' v' : { v : V // v ≠ w }} (hu' : u' = u) (hv' : v' = v)
                (a : { e : nonLoopIn H w // H.tail e.1 = u'.1 ∧ H.head (σ e).1 = v'.1 }),
                (g u' v' a).1 = (g u v ⟨a.1, hu' ▸ a.2.1, hv' ▸ a.2.2⟩).1 := by
              intro u' v' hu' hv' a; subst hu'; subst hv'; rfl
            exact hsub hu hv ⟨e, rfl, rfl⟩ }
    have hbij : C * D =
        (∏ u : { v : V // v ≠ w }, (M u.1 w).factorial) *
        (∏ v : { v : V // v ≠ w }, (M w v.1).factorial) := by
      have htot : (Finset.univ : Finset (InBij × OutBij)).card =
          ∑ σ ∈ Finset.univ.filter (fun σ : nonLoopIn H w ≃ nonLoopOut H w => prof σ = R.1),
            (Finset.univ.filter fun p : InBij × OutBij => proj p = σ).card :=
        Finset.card_eq_sum_card_fiberwise (fun p _ => hproj_mem p)
      rw [Finset.card_univ, Fintype.card_prod, hcard_In, hcard_Out] at htot
      rw [Finset.sum_congr rfl hfiber_D, Finset.sum_const, smul_eq_mul] at htot
      exact htot.symm
    unfold profileCount
    exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hD_pos) hbij
  -- Group sum over σ by ⟨prof σ, hprof_valid σ⟩
  let profSub (σ : nonLoopIn H w ≃ nonLoopOut H w) :
      { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R } :=
    ⟨prof σ, hprof_valid σ⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := profSub) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hconst : ∑ σ ∈ Finset.univ.filter (fun σ => profSub σ = R),
      (circuitPoly (elimDigraph H w σ)).eval (-(d : ℤ)) =
      ∑ _σ ∈ Finset.univ.filter (fun σ => profSub σ = R),
        circuitEval (subMatrix M w + R.1) d := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hR : prof σ = R.1 := congrArg Subtype.val (Finset.mem_filter.mp hσ).2
    rw [circuitPoly_eval_eq_circuitEval, hadj_elim, hR]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (Finset.univ.filter fun σ : nonLoopIn H w ≃ nonLoopOut H w => profSub σ = R) =
      (Finset.univ.filter fun σ : nonLoopIn H w ≃ nonLoopOut H w => prof σ = R.1) := by
    ext σ; simp [profSub, Subtype.ext_iff]
  rw [hfilt, hfiber_count R]

/-- **Corollary 3.4**: In Lemma 3.3, for every prime `q`,
`v_q(j(M)) ≥ v_q(∏_{u ∈ V} M_{uw}!) + min_R v_q(j(M' + R))`. -/
theorem cor_3_4_quad_elim_proved {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (d q : ℕ) (hreg : IsRegular H d) (hV : 2 ≤ Fintype.card V)
    (w : V) (hq : q.Prime) :
    let M := adjMatrix H
    qVal q (circuitEval M d) ≥
      (multiplicity q (∏ u : V, (M u w).factorial) : ℕ∞) +
        ⨅ R : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R },
          qVal q (circuitEval (subMatrix M w + R.1) d) := by
  classical
  dsimp only
  set M := adjMatrix H
  have hE' := (lem_3_3_quad_elim_proved H d hreg hV w).2.2
  dsimp only at hE'
  -- For each valid profile R, ∏_{u ≠ w} (M u w)! divides profileCount M w R
  have hdvd_prof : ∀ R : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R },
      (∏ u : { v : V // v ≠ w }, (M u.1 w).factorial) ∣ profileCount M w R.1 := by
    intro R
    have hcol : ∀ v : { v : V // v ≠ w },
        (∏ u : { v : V // v ≠ w }, (R.1 u v).factorial) ∣ (M w v.1).factorial := by
      intro v
      rw [← R.2.2 v]
      exact prod_factorial_dvd_factorial_sum Finset.univ (fun u => R.1 u v)
    have hprod_dvd : (∏ v : { v : V // v ≠ w }, ∏ u : { v : V // v ≠ w }, (R.1 u v).factorial) ∣
        (∏ v : { v : V // v ≠ w }, (M w v.1).factorial) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun v _ => hcol v)
    rw [Finset.prod_comm] at hprod_dvd
    rcases hprod_dvd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    unfold profileCount
    have hD_pos : 0 < ∏ u : { v : V // v ≠ w }, ∏ v : { v : V // v ≠ w }, (R.1 u v).factorial :=
      Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.factorial_pos _
    rw [hc, ← mul_assoc, mul_comm (∏ u : { v : V // v ≠ w }, (M u.1 w).factorial), mul_assoc,
      Nat.mul_div_cancel_left _ hD_pos]
  -- Pull out ∏_{u : V} (M u w)! from the entire RHS of (E')
  have hcol_split : (∏ u : V, (M u w).factorial) =
      (M w w).factorial * ∏ u : { v : V // v ≠ w }, (M u.1 w).factorial := by
    rw [← Finset.mul_prod_erase Finset.univ (fun u => (M u w).factorial) (Finset.mem_univ w)]
    congr 1
    refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; exact congrArg Subtype.val h
    · intro u _
      exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
    · intro _ _; rfl
  let coeff (R : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R }) : ℕ :=
    (hdvd_prof R).choose
  have hcoeff_eq : ∀ R, profileCount M w R.1 =
      (∏ u : { v : V // v ≠ w }, (M u.1 w).factorial) * coeff R :=
    fun R => (hdvd_prof R).choose_spec
  have hfactor : circuitEval M d =
      (-1 : ℤ) ^ (M w w) * ((∏ u : V, (M u w).factorial : ℕ) : ℤ) *
        ∑ R : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R },
          (coeff R : ℤ) * circuitEval (subMatrix M w + R.1) d := by
    rw [hE', hcol_split, Nat.cast_mul]
    have hsum_eq :
        (∑ R : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R },
          (profileCount M w R.1 : ℤ) * circuitEval (subMatrix M w + R.1) d) =
        ((∏ u : { v : V // v ≠ w }, (M u.1 w).factorial : ℕ) : ℤ) *
          ∑ R : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R },
            (coeff R : ℤ) * circuitEval (subMatrix M w + R.1) d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [hcoeff_eq R, Nat.cast_mul, mul_assoc]
    rw [hsum_eq]; ring
  rw [hfactor, mul_assoc, qVal_neg_one_pow_mul hq, qVal_mul hq,
    qVal_natCast (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)]
  refine add_le_add (le_refl _) ?_
  -- Show qVal q (∑ R, coeff R * j(M' + R)) ≥ ⨅ R, qVal q (j(M' + R))
  have hterm_ge : ∀ R : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R },
      (⨅ R' : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R },
        qVal q (circuitEval (subMatrix M w + R'.1) d)) ≤
      qVal q ((coeff R : ℤ) * circuitEval (subMatrix M w + R.1) d) := by
    intro R
    rw [qVal_mul hq]
    calc ⨅ R' : { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R },
          qVal q (circuitEval (subMatrix M w + R'.1) d)
        ≤ qVal q (circuitEval (subMatrix M w + R.1) d) := iInf_le _ R
      _ ≤ qVal q (coeff R : ℤ) + qVal q (circuitEval (subMatrix M w + R.1) d) := le_add_self
  -- General Finset sum valuation lower bound
  have hsum_ge : ∀ (s : Finset { R : Matrix { v : V // v ≠ w } { v : V // v ≠ w } ℕ // ValidProfile M w R })
      (b : ℕ∞), (∀ R ∈ s, b ≤ qVal q ((coeff R : ℤ) * circuitEval (subMatrix M w + R.1) d)) →
      b ≤ qVal q (∑ R ∈ s, (coeff R : ℤ) * circuitEval (subMatrix M w + R.1) d) := by
    intro s b hb
    induction s using Finset.induction_on with
    | empty => simp [qVal_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (le_min (hb a (Finset.mem_insert_self a s))
        (ih fun R hR => hb R (Finset.mem_insert_of_mem hR))) (min_le_qVal_add hq _ _)
  exact hsum_ge Finset.univ _ (fun R _ => hterm_ge R)

/-- **Proposition 3.5**: If `H` is `n`-regular on `N ≥ 1` vertices with all `M_{uv} ≥ 1`, then
`v_q(j(M)) ≥ ∑_{N'=1}^N f_q(n, N')` for every prime `q`. -/
theorem prop_3_5_quad_ind_proved {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (n q : ℕ) (hreg : IsRegular H n) (hV : 1 ≤ Fintype.card V)
    (hpos : ∀ u v : V, 1 ≤ adjMatrix H u v) (hq : q.Prime) :
    qVal q (circuitEval (adjMatrix H) n) ≥
      (∑ N' ∈ Finset.Icc 1 (Fintype.card V), fVal q n N' : ℕ∞) := by
  classical
  -- Induct on N = Fintype.card V, generalizing V and H!
  suffices hgen : ∀ (N : ℕ), 1 ≤ N →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (G : Multidigraph W),
        Fintype.card W = N → IsRegular G n → (∀ u v : W, 1 ≤ adjMatrix G u v) →
        qVal q (circuitEval (adjMatrix G) n) ≥
          (∑ N' ∈ Finset.Icc 1 N, fVal q n N' : ℕ∞) by
    exact hgen (Fintype.card V) hV V H rfl hreg hpos
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    intro W _ _ G hcard hregG hposG
    by_cases hN0 : N = 0
    · -- Base case: |W| = 1
      subst hN0
      have hW1 : Fintype.card W = 1 := hcard
      obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp hW1
      have hMww : adjMatrix G w w = n := by
        have h1 := ((isRegular_iff_adjMatrix G n).mp hregG).1 w
        have huniv : (Finset.univ : Finset W) = {w} := by ext x; simp [hw x]
        rw [huniv, Finset.sum_singleton] at h1
        exact h1
      have h1 := lem_3_1_quad_fact_proved G n hregG
      rw [circuitPoly_eval_eq_circuitEval, hW1, one_mul] at h1
      have huniv : (Finset.univ : Finset W) = {w} := by ext x; simp [hw x]
      have hprod : (∏ u : W, ∏ v : W, ((adjMatrix G u v).factorial : ℤ)) = (n.factorial : ℤ) := by
        rw [huniv, Finset.prod_singleton, Finset.prod_singleton, hMww]
      have hdet : detPowCoeff (adjMatrix G) n = 1 := by
        rw [detPowCoeff_eq_sum]
        let idTup : Fin n → Equiv.Perm W := fun _ => 1
        have huniq : ∀ σ : Fin n → Equiv.Perm W, σ = idTup := fun σ => by
          funext k; apply Equiv.ext; intro x; rw [hw (σ k x), hw x]; rfl
        rw [Finset.sum_eq_single idTup]
        · have hcond : ∀ u v : W, (Finset.univ.filter fun k : Fin n => idTup k u = v).card = adjMatrix G u v := by
            intro u v
            rw [hw u, hw v, hMww]
            simp [idTup]
          rw [if_pos hcond]; simp [idTup]
        · intro σ _ hne; exact absurd (huniq σ) hne
        · intro h; exact absurd (Finset.mem_univ idTup) h
      rw [h1, hprod, hdet, mul_one, qVal_neg_one_pow_mul hq, qVal_natCast (Nat.factorial_ne_zero n)]
      have hn1 : 1 ≤ n := by rw [← hMww]; exact hposG w w
      have hIcc : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc, Finset.sum_singleton, fVal_one hn1]
    · -- Inductive step: |W| = N + 1 ≥ 2
      have hN1 : 1 ≤ N := by omega
      have hW2 : 2 ≤ Fintype.card W := by omega
      have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      let w : W := Classical.arbitrary W
      have hcor := cor_3_4_quad_elim_proved G n q hregG hW2 w hq
      dsimp only at hcor
      -- Column w has N + 1 positive entries summing to n, so v_q(∏_u M_{uw}!) ≥ f_q(n, N + 1)
      have hcol_bound : fVal q n (N + 1) ≤ multiplicity q (∏ u : W, (adjMatrix G u w).factorial) := by
        let eW : Fin (N + 1) ≃ W := (Fintype.equivFinOfCardEq hcard).symm
        let m : Fin (N + 1) → ℕ := fun i => adjMatrix G (eW i) w
        have hm_pos : ∀ i, 0 < m i := fun i => hposG (eW i) w
        have hm_sum : ∑ i, m i = n := by
          rw [Fintype.sum_equiv eW _ (fun u => adjMatrix G u w) (fun _ => rfl)]
          exact ((isRegular_iff_adjMatrix G n).mp hregG).1 w
        have hprod_eq : (∏ i : Fin (N + 1), (m i).factorial) = ∏ u : W, (adjMatrix G u w).factorial :=
          Fintype.prod_equiv eW _ (fun u => (adjMatrix G u w).factorial) (fun _ => rfl)
        rw [← hprod_eq]
        exact fVal_le_of_comp m hm_pos hm_sum
      -- Every valid profile R gives an n-regular digraph on {v // v ≠ w} (card N) with entries ≥ 1
      have hR_bound : ∀ R : { R : Matrix { v : W // v ≠ w } { v : W // v ≠ w } ℕ // ValidProfile (adjMatrix G) w R },
          (∑ N' ∈ Finset.Icc 1 N, fVal q n N' : ℕ∞) ≤
            qVal q (circuitEval (subMatrix (adjMatrix G) w + R.1) n) := by
        intro R
        let M' := subMatrix (adjMatrix G) w + R.1
        let G' := ofMatrix M'
        have hcard' : Fintype.card { v : W // v ≠ w } = N := by
          have h1 := Fintype.card_subtype_compl (fun v : W => v = w)
          have h2 : Fintype.card { v : W // v = w } = 1 := Fintype.card_unique
          have h3 : Fintype.card { v : W // ¬ v = w } = Fintype.card { v : W // v ≠ w } := rfl
          omega
        have hM'_eq : adjMatrix G' = M' := adjMatrix_ofMatrix M'
        have hregG' : IsRegular G' n := by
          rw [isRegular_iff_adjMatrix, hM'_eq]
          have hregM := (isRegular_iff_adjMatrix G n).mp hregG
          constructor
          · intro v
            simp only [M', Matrix.add_apply, subMatrix, Matrix.of_apply, Finset.sum_add_distrib]
            rw [R.2.2 v]
            have hcolG := hregM.1 v.1
            rw [← Finset.add_sum_erase Finset.univ (fun u => adjMatrix G u v.1) (Finset.mem_univ w)] at hcolG
            have hsub_sum : ∑ u : { u : W // u ≠ w }, adjMatrix G u.1 v.1 =
                ∑ u ∈ Finset.univ.erase w, adjMatrix G u v.1 := by
              refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
              · intro u _; exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩
              · intro u₁ _ u₂ _ h; exact Subtype.ext h
              · intro u hu; exact ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            rw [hsub_sum]; omega
          · intro u
            simp only [M', Matrix.add_apply, subMatrix, Matrix.of_apply, Finset.sum_add_distrib]
            rw [R.2.1 u]
            have hrowG := hregM.2 u.1
            rw [← Finset.add_sum_erase Finset.univ (fun v => adjMatrix G u.1 v) (Finset.mem_univ w)] at hrowG
            have hsub_sum : ∑ v : { v : W // v ≠ w }, adjMatrix G u.1 v.1 =
                ∑ v ∈ Finset.univ.erase w, adjMatrix G u.1 v := by
              refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
              · intro v _; exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
              · intro v₁ _ v₂ _ h; exact Subtype.ext h
              · intro v hv; exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            rw [hsub_sum]; omega
        have hposG' : ∀ u v : { v : W // v ≠ w }, 1 ≤ adjMatrix G' u v := by
          intro u v
          rw [hM'_eq]
          have := hposG u.1 v.1
          change 1 ≤ adjMatrix G u.1 v.1 + R.1 u v
          omega
        have hih := ih hN1 { v : W // v ≠ w } G' hcard' hregG' hposG'
        rwa [hM'_eq] at hih
      have hIcc_split : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
      calc (∑ N' ∈ Finset.Icc 1 (N + 1), (fVal q n N' : ℕ∞))
          = (fVal q n (N + 1) : ℕ∞) + ∑ N' ∈ Finset.Icc 1 N, (fVal q n N' : ℕ∞) := by
            rw [hIcc_split, Finset.sum_insert hnotmem]
        _ ≤ (multiplicity q (∏ u : W, (adjMatrix G u w).factorial) : ℕ∞) +
              ⨅ R : { R : Matrix { v : W // v ≠ w } { v : W // v ≠ w } ℕ // ValidProfile (adjMatrix G) w R },
                qVal q (circuitEval (subMatrix (adjMatrix G) w + R.1) n) :=
            add_le_add (Nat.cast_le.mpr hcol_bound) (le_iInf hR_bound)
        _ ≤ qVal q (circuitEval (adjMatrix G) n) := hcor

/-- **Proposition 3.6**: For positive even `n`,
`Δ_n = (-1)^(n/2 + 1) (n - 1)! j(J_{n-1} + I_{n-1})`. -/
theorem prop_3_6_identity_proved (n : ℕ) (heven : Even n) (hn : 2 ≤ n) :
    delta n =
      (-1 : ℤ) ^ (n / 2 + 1) * ((n - 1).factorial : ℤ) *
        circuitEval (allOnesMatrix (Fin (n - 1)) + (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℕ)) n := by
  classical
  have hlat := lem_3_2_quad_latin_proved n heven
  have hM : adjMatrix (completeLoopDigraph n) = allOnesMatrix (Fin n) :=
    adjMatrix_ofMatrix (allOnesMatrix (Fin n))
  have hreg : IsRegular (completeLoopDigraph n) n := by
    rw [isRegular_iff_adjMatrix, hM]; simp [allOnesMatrix]
  have hcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  let w : Fin n := ⟨n - 1, by omega⟩
  have hE' := (lem_3_3_quad_elim_proved (completeLoopDigraph n) n hreg hcard w).2.2
  dsimp only at hE'
  rw [hM] at hE'
  have hMw : allOnesMatrix (Fin n) w w = 1 := rfl
  -- Identify { v : Fin n // v ≠ w } ≃ Fin (n - 1)
  let eW : { v : Fin n // v ≠ w } ≃ Fin (n - 1) :=
    { toFun := fun v => ⟨v.1.val, by
        have hv1 := v.1.isLt
        have hne : v.1.val ≠ n - 1 := fun h => v.2 (Fin.ext h)
        omega⟩
      invFun := fun i => ⟨⟨i.val, by omega⟩, fun h => by
        have : i.val = n - 1 := congrArg Fin.val h
        omega⟩
      left_inv := fun v => by apply Subtype.ext; apply Fin.ext; rfl
      right_inv := fun i => by apply Fin.ext; rfl }
  -- Every ValidProfile (allOnesMatrix (Fin n)) w R is a permutation matrix on {v // v ≠ w}
  have hprof_perm : ∀ R : { R : Matrix { v : Fin n // v ≠ w } { v : Fin n // v ≠ w } ℕ //
      ValidProfile (allOnesMatrix (Fin n)) w R },
      ∃ p : Equiv.Perm { v : Fin n // v ≠ w }, ∀ u v, R.1 u v = if p u = v then 1 else 0 := by
    intro R
    have huniq_row : ∀ u, ∃! v, R.1 u v = 1 := by
      intro u
      have hsum : ∑ v, R.1 u v = 1 := R.2.1 u
      have hex : ∃ v, R.1 u v ≠ 0 := by
        by_contra h0; push_neg at h0
        simp [h0] at hsum
      rcases hex with ⟨v, hv⟩
      have hle : R.1 u v ≤ 1 := by
        have := Finset.single_le_sum (f := fun v' => R.1 u v') (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        omega
      have hv1 : R.1 u v = 1 := by omega
      refine ⟨v, hv1, fun v' hv' => ?_⟩
      by_contra hne
      have hsum2 : R.1 u v + R.1 u v' ≤ ∑ x, R.1 u x := by
        have hsub : ({v, v'} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x => R.1 u x) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hne)] at this
        exact this
      omega
    let f : { v : Fin n // v ≠ w } → { v : Fin n // v ≠ w } := fun u => (huniq_row u).choose
    have hf_one : ∀ u, R.1 u (f u) = 1 := fun u => (huniq_row u).choose_spec.1
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ heq
      by_contra hne
      have hcol : ∑ u, R.1 u (f u₁) = 1 := R.2.2 (f u₁)
      have hsum2 : R.1 u₁ (f u₁) + R.1 u₂ (f u₁) ≤ ∑ u, R.1 u (f u₁) := by
        have hsub : ({u₁, u₂} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun u => R.1 u (f u₁)) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne] at this
        exact this
      have h1 := hf_one u₁
      have h2 : R.1 u₂ (f u₁) = 1 := by rw [heq]; exact hf_one u₂
      omega
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun u v => ?_⟩
    by_cases hv : f u = v
    · subst hv; simp [hf_one u]
    · simp only [Equiv.ofBijective_apply, hv, ↓reduceIte]
      by_contra hne0
      have hsum : ∑ x, R.1 u x = 1 := R.2.1 u
      have hsum2 : R.1 u (f u) + R.1 u v ≤ ∑ x, R.1 u x := by
        have hsub : ({f u, v} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x => R.1 u x) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hv] at this
        exact this
      have := hf_one u
      omega
  -- Bijection between ValidProfile and Equiv.Perm (Fin (n - 1))
  let permMat (p : Equiv.Perm { v : Fin n // v ≠ w }) :
      Matrix { v : Fin n // v ≠ w } { v : Fin n // v ≠ w } ℕ :=
    Matrix.of fun u v => if p u = v then 1 else 0
  have hpermMat_valid : ∀ p : Equiv.Perm { v : Fin n // v ≠ w },
      ValidProfile (allOnesMatrix (Fin n)) w (permMat p) := by
    intro p
    constructor
    · intro u; simp [permMat, allOnesMatrix]
    · intro v
      have h1 : ∀ u, (if p u = v then (1 : ℕ) else 0) = if u = p.symm v then 1 else 0 := by
        intro u; by_cases h : u = p.symm v
        · subst h; simp
        · have hne : p u ≠ v := fun hp => h (p.injective (hp.trans (p.apply_symm_apply v).symm))
          simp [h, hne]
      simp [permMat, allOnesMatrix, h1]
  let eProf : Equiv.Perm { v : Fin n // v ≠ w } ≃
      { R : Matrix { v : Fin n // v ≠ w } { v : Fin n // v ≠ w } ℕ // ValidProfile (allOnesMatrix (Fin n)) w R } :=
    { toFun := fun p => ⟨permMat p, hpermMat_valid p⟩
      invFun := fun R => (hprof_perm R).choose
      left_inv := fun p => by
        apply Equiv.ext; intro u
        have hspec := (hprof_perm ⟨permMat p, hpermMat_valid p⟩).choose_spec u (p u)
        change (if p u = p u then 1 else 0) = if _ = p u then 1 else 0 at hspec
        simp only [↓reduceIte] at hspec
        by_contra hne
        rw [if_neg hne] at hspec
        omega
      right_inv := fun R => by
        apply Subtype.ext; ext u v
        exact ((hprof_perm R).choose_spec u v).symm }
  -- Every permutation profile has profileCount = 1 and circuitEval (J + P) = circuitEval (J + I)!
  have hterm_eq : ∀ p : Equiv.Perm { v : Fin n // v ≠ w },
      (profileCount (allOnesMatrix (Fin n)) w (permMat p) : ℤ) *
        circuitEval (subMatrix (allOnesMatrix (Fin n)) w + permMat p) n =
      circuitEval (allOnesMatrix (Fin (n - 1)) + (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℕ)) n := by
    intro p
    have hpc : profileCount (allOnesMatrix (Fin n)) w (permMat p) = 1 := by
      unfold profileCount
      have hnum : (∏ u : { v : Fin n // v ≠ w }, (allOnesMatrix (Fin n) u.1 w).factorial) *
          (∏ v : { v : Fin n // v ≠ w }, (allOnesMatrix (Fin n) w v.1).factorial) = 1 := by
        simp [allOnesMatrix]
      have hden : (∏ u : { v : Fin n // v ≠ w }, ∏ v : { v : Fin n // v ≠ w }, (permMat p u v).factorial) = 1 := by
        refine Finset.prod_eq_one fun u _ => Finset.prod_eq_one fun v _ => ?_
        simp only [permMat, Matrix.of_apply]
        split_ifs <;> simp
      rw [hnum, hden]
    rw [hpc, Nat.cast_one, one_mul]
    -- Show circuitEval (subMatrix J w + permMat p) n = circuitEval (J_{n-1} + I_{n-1}) n via Lemma 3.1!
    let M₁ := subMatrix (allOnesMatrix (Fin n)) w + permMat p
    let M₂ := allOnesMatrix (Fin (n - 1)) + (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℕ)
    have hcardW : Fintype.card { v : Fin n // v ≠ w } = n - 1 := by
      rw [Fintype.card_congr eW, Fintype.card_fin]
    have hreg1 : IsRegular (ofMatrix M₁) n := by
      rw [isRegular_iff_adjMatrix, adjMatrix_ofMatrix]
      constructor
      · intro v
        simp only [M₁, Matrix.add_apply, subMatrix, allOnesMatrix, permMat, Matrix.of_apply,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcardW]
        have h1 : ∑ u : { v : Fin n // v ≠ w }, (if p u = v then 1 else 0) = 1 := by
          have h2 : ∀ u, (if p u = v then (1 : ℕ) else 0) = if u = p.symm v then 1 else 0 := fun u => by
            by_cases h : u = p.symm v
            · subst h; simp
            · have hne : p u ≠ v := fun hp => h (p.injective (hp.trans (p.apply_symm_apply v).symm))
              simp [h, hne]
          simp [h2]
        rw [h1]; omega
      · intro u
        simp only [M₁, Matrix.add_apply, subMatrix, allOnesMatrix, permMat, Matrix.of_apply,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcardW]
        simp; omega
    have hreg2 : IsRegular (ofMatrix M₂) n := by
      rw [isRegular_iff_adjMatrix, adjMatrix_ofMatrix]
      constructor
      · intro v
        simp [M₂, allOnesMatrix, Matrix.one_apply, Finset.sum_add_distrib]
        omega
      · intro u
        simp [M₂, allOnesMatrix, Matrix.one_apply, Finset.sum_add_distrib]
        omega
    have hL1 := lem_3_1_quad_fact_proved (ofMatrix M₁) n hreg1
    have hL2 := lem_3_1_quad_fact_proved (ofMatrix M₂) n hreg2
    rw [adjMatrix_ofMatrix] at hL1 hL2
    change (circuitPoly (ofMatrix M₁)).eval (-(n : ℤ)) = (circuitPoly (ofMatrix M₂)).eval (-(n : ℤ))
    rw [hL1, hL2, hcardW, Fintype.card_fin]
    have hprod1 : (∏ u : { v : Fin n // v ≠ w }, ∏ v : { v : Fin n // v ≠ w }, ((M₁ u v).factorial : ℤ)) =
        (∏ u : Fin (n - 1), ∏ v : Fin (n - 1), ((M₂ u v).factorial : ℤ)) := by
      refine Fintype.prod_equiv eW _ _ fun u => ?_
      refine Fintype.prod_equiv (p.symm.trans eW) _ _ fun v => ?_
      have hcond : (p u = v) ↔ (eW u = eW (p.symm v)) := by
        constructor
        · intro h; rw [← h, p.symm_apply_apply]
        · intro h; have := eW.injective h; rw [this, p.apply_symm_apply]
      simp only [M₁, M₂, Matrix.add_apply, subMatrix, allOnesMatrix, permMat, Matrix.of_apply,
        Matrix.one_apply, Equiv.trans_apply]
      by_cases h : p u = v
      · rw [if_pos h, if_pos (hcond.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hcond.mpr h'))]
    rw [hprod1]
    congr 1
    -- detPowCoeff M₁ n = detPowCoeff M₂ n by τ ↦ (fun k => eW.permCongr (p⁻¹ * τ k))
    rw [detPowCoeff_eq_sum M₁ n, detPowCoeff_eq_sum M₂ n]
    let eTup : (Fin n → Equiv.Perm { v : Fin n // v ≠ w }) ≃ (Fin n → Equiv.Perm (Fin (n - 1))) :=
      Equiv.piCongrRight fun _ => (Equiv.mulLeft p⁻¹).trans (Equiv.permCongr eW)
    refine Fintype.sum_equiv eTup _ _ fun τ => ?_
    have hcond_iff :
        (∀ u v : { v : Fin n // v ≠ w }, (Finset.univ.filter fun k : Fin n => τ k u = v).card = M₁ u v) ↔
        (∀ u v : Fin (n - 1), (Finset.univ.filter fun k : Fin n => eTup τ k u = v).card = M₂ u v) := by
      have hstep : ∀ u v : { v : Fin n // v ≠ w },
          (Finset.univ.filter fun k : Fin n => τ k u = v).card =
          (Finset.univ.filter fun k : Fin n => eTup τ k (eW u) = eW (p⁻¹ v)).card := by
        intro u v
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heval_k : eTup τ k (eW u) = eW (p⁻¹ (τ k u)) := by
          change eW ((p⁻¹ * τ k) (eW.symm (eW u))) = eW (p⁻¹ (τ k u))
          rw [eW.symm_apply_apply]; rfl
        rw [heval_k]
        constructor
        · intro h; rw [h]
        · intro h
          exact p⁻¹.injective (eW.injective h)
      have hMeq : ∀ u v : { v : Fin n // v ≠ w }, M₁ u v = M₂ (eW u) (eW (p⁻¹ v)) := by
        intro u v
        have hcond : (p u = v) ↔ (eW u = eW (p⁻¹ v)) := by
          constructor
          · intro h; rw [← h]; simp
          · intro h; have := eW.injective h; rw [this]; simp
        simp only [M₁, M₂, Matrix.add_apply, subMatrix, allOnesMatrix, permMat, Matrix.of_apply,
          Matrix.one_apply]
        by_cases h : p u = v
        · rw [if_pos h, if_pos (hcond.mp h)]
        · rw [if_neg h, if_neg (fun hh => h (hcond.mpr hh))]
      constructor
      · intro h u' v'
        let u := eW.symm u'
        let v := p (eW.symm v')
        have hu : eW u = u' := eW.apply_symm_apply u'
        have hv : eW (p⁻¹ v) = v' := by simp [v]
        rw [← hu, ← hv, ← hstep u v, ← hMeq u v]
        exact h u v
      · intro h u v
        rw [hstep u v, hMeq u v]
        exact h (eW u) (eW (p⁻¹ v))
    have hsign_eq :
        (∏ k : Fin n, (Equiv.Perm.sign (τ k) : ℤ)) =
        ∏ k : Fin n, (Equiv.Perm.sign (eTup τ k) : ℤ) := by
      have h1 : ∀ k : Fin n, (Equiv.Perm.sign (eTup τ k) : ℤ) =
          (Equiv.Perm.sign p : ℤ) * (Equiv.Perm.sign (τ k) : ℤ) := by
        intro k
        have heq_k : eTup τ k = eW.permCongr (p⁻¹ * τ k) := rfl
        rw [heq_k, Equiv.Perm.sign_permCongr, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpeven_gen : ∀ (k : ℕ), Even k → (Equiv.Perm.sign p : ℤ) ^ k = 1 := fun k ⟨m, hm⟩ => by
        rw [hm, ← two_mul, pow_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
      rw [hpeven_gen n heven, one_mul]
    by_cases hc : ∀ u v : { v : Fin n // v ≠ w },
        (Finset.univ.filter fun k : Fin n => τ k u = v).card = M₁ u v
    · rw [if_pos hc, if_pos (hcond_iff.mp hc), hsign_eq]
    · rw [if_neg hc, if_neg (fun h => hc (hcond_iff.mpr h))]
  -- Assemble the final identity!
  have hsum_eval :
      (∑ R : { R : Matrix { v : Fin n // v ≠ w } { v : Fin n // v ≠ w } ℕ //
        ValidProfile (allOnesMatrix (Fin n)) w R },
        (profileCount (allOnesMatrix (Fin n)) w R.1 : ℤ) *
          circuitEval (subMatrix (allOnesMatrix (Fin n)) w + R.1) n) =
      ((n - 1).factorial : ℤ) *
        circuitEval (allOnesMatrix (Fin (n - 1)) + (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℕ)) n := by
    rw [← Fintype.sum_equiv eProf _ _ (fun _ => rfl)]
    simp_rw [eProf, Equiv.coe_fn_mk, hterm_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_congr eW,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hMw, pow_one, Nat.factorial_one, Nat.cast_one, mul_one, hsum_eval] at hE'
  have hdelta_j : delta n = (-1 : ℤ) ^ (n / 2) * circuitEval (allOnesMatrix (Fin n)) n := by
    have hsq : (-1 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (n / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hlat' : circuitEval (allOnesMatrix (Fin n)) n = (-1 : ℤ) ^ (n / 2) * delta n := by
      unfold circuitEval
      exact hlat.1.trans hlat.2
    calc delta n = ((-1 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (n / 2)) * delta n := by rw [hsq, one_mul]
      _ = (-1 : ℤ) ^ (n / 2) * ((-1 : ℤ) ^ (n / 2) * delta n) := by ring
      _ = (-1 : ℤ) ^ (n / 2) * circuitEval (allOnesMatrix (Fin n)) n := by rw [← hlat']
  rw [hdelta_j, hE', pow_succ]
  ring

end AlonTarsi.Proofs

/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/





/-!
# Section 5: Odd Primes `q` with `n / 3 < q < n / 2`

This file proves all remaining formal blocks of Section 5 directly from Lean's standard axioms:
- `rem_5_2_aut_proved`: automorphism invariance of `cyc_T` and `j(H_{π_T}; x)` on orbits, and
  explicit induced automorphism `inducedAutSplit` of `H_{π_T}` when `g π_T = π_T`.
- `lem_5_3_three_proved`: `v_q(j(M)) ≥ 3` for `n > 2q` and `|V| ≥ 2` with all `M_{uv} ≥ 1`.
- `lem_5_4_quad_S_proved`: `v_q(j(M)) ≥ 4` on `S₀ ⊔ S₁` with a `q`-cycle automorphism on `S₁`.
- `thm_5_5_quad_P_proved`: `q^2 ∣ D_n`, `v_q(n!) = 2`, `q ∤ n`, and `M_q(n) ∣ D_n` for odd prime
  `q` and even `n` with `2q < n < 3q`.
-/

namespace AlonTarsi.Proofs

open AlonTarsi
open scoped BigOperators Matrix

/-! ### Part 1: Remark 5.2 (`rem_5_2_aut`) and Group Action on Partial Transitions -/

/-- `autActPartial` respects `1` and multiplication of `S`-preserving automorphisms. -/
lemma autActPartial_one {V : Type} [DecidableEq V] {H : Multidigraph V} {S : Finset V}
    (hS : ∀ v, v ∈ S ↔ (1 : MultidigraphAut H).vPerm v ∈ S) (πT : PartialTransition H S) :
    autActPartial (1 : MultidigraphAut H) hS πT = πT := by
  funext w; apply Equiv.ext; intro e; apply Subtype.ext; rfl

lemma autActPartial_mul {V : Type} [DecidableEq V] {H : Multidigraph V} {S : Finset V}
    (g₁ g₂ : MultidigraphAut H)
    (hS₁ : ∀ v, v ∈ S ↔ g₁.vPerm v ∈ S)
    (hS₂ : ∀ v, v ∈ S ↔ g₂.vPerm v ∈ S)
    (hS₁₂ : ∀ v, v ∈ S ↔ (g₁ * g₂).vPerm v ∈ S)
    (πT : PartialTransition H S) :
    autActPartial (g₁ * g₂) hS₁₂ πT = autActPartial g₁ hS₁ (autActPartial g₂ hS₂ πT) := by
  funext w; apply Equiv.ext; intro e; apply Subtype.ext
  change g₁.aPerm (g₂.aPerm (πT ⟨g₂.vPerm.symm (g₁.vPerm.symm w.1), _⟩
    ⟨g₂.aPerm.symm (g₁.aPerm.symm e.1), _⟩).1) =
    g₁.aPerm (g₂.aPerm (πT ⟨g₂.vPerm.symm (g₁.vPerm.symm w.1), _⟩
      ⟨g₂.aPerm.symm (g₁.aPerm.symm e.1), _⟩).1)
  rfl

/-- `partialStep` commutes with an `S`-preserving automorphism `g`. -/
lemma partialStep_autActPartial {V : Type} [DecidableEq V] {H : Multidigraph V} {S : Finset V}
    (g : MultidigraphAut H) (hS : ∀ v, v ∈ S ↔ g.vPerm v ∈ S)
    (πT : PartialTransition H S) (a : H.Arc) :
    partialStep H S (autActPartial g hS πT) (g.aPerm a) =
      g.aPerm (partialStep H S πT a) := by
  by_cases ha : H.head a ∉ S
  · have hga : H.head (g.aPerm a) ∉ S := by
      rw [g.map_head]; intro hmem; exact ha ((hS (H.head a)).mpr hmem)
    simp only [partialStep, hga, ha, ↓reduceDIte]
    change g.aPerm (πT ⟨g.vPerm.symm (H.head (g.aPerm a)), _⟩
      ⟨g.aPerm.symm (g.aPerm a), _⟩).1 = g.aPerm (πT ⟨H.head a, ha⟩ ⟨a, rfl⟩).1
    congr 1
    have hv : g.vPerm.symm (H.head (g.aPerm a)) = H.head a := by
      rw [g.map_head, g.vPerm.symm_apply_apply]
    have hsub : ∀ {v : V} (h : v = H.head a) (hmem : v ∉ S) (a' : H.Arc)
        (ha' : a' = a) (hhead : H.head a' = v),
        (πT ⟨v, hmem⟩ ⟨a', hhead⟩).1 = (πT ⟨H.head a, ha⟩ ⟨a, rfl⟩).1 := by
      intro v h _ a' ha' _; subst h; subst ha'; rfl
    exact hsub hv _ (g.aPerm.symm (g.aPerm a)) (g.aPerm.symm_apply_apply a) _
  · have hga : ¬ (H.head (g.aPerm a) ∉ S) := by
      rw [g.map_head, not_not]; exact (hS (H.head a)).mp (not_not.mp ha)
    simp [partialStep, ha, hga]

lemma partialStep_iterate_autActPartial {V : Type} [DecidableEq V] {H : Multidigraph V}
    {S : Finset V} (g : MultidigraphAut H) (hS : ∀ v, v ∈ S ↔ g.vPerm v ∈ S)
    (πT : PartialTransition H S) (n : ℕ) (a : H.Arc) :
    (partialStep H S (autActPartial g hS πT))^[n] (g.aPerm a) =
      g.aPerm ((partialStep H S πT)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      partialStep_autActPartial]

/-- `walkEnd` commutes with an `S`-preserving automorphism `g`. -/
lemma walkEnd_autActPartial {V : Type} [DecidableEq V] {H : Multidigraph V} {S : Finset V}
    (g : MultidigraphAut H) (hS : ∀ v, v ∈ S ↔ g.vPerm v ∈ S)
    (πT : PartialTransition H S)
    (e : { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S }) :
    let ge : { a : H.Arc // H.tail a ∈ S ∧ H.head a ∉ S } :=
      ⟨g.aPerm e.1, by rw [g.map_tail]; exact (hS _).mp e.2.1,
        by rw [g.map_head]; intro hm; exact e.2.2 ((hS _).mpr hm)⟩
    (walkEnd H S (autActPartial g hS πT) ge).1 = g.aPerm (walkEnd H S πT e).1 := by
  classical
  dsimp only
  unfold walkEnd
  have hiff : ∀ k : ℕ,
      H.head ((partialStep H S (autActPartial g hS πT))^[k] (g.aPerm e.1)) ∈ S ↔
      H.head ((partialStep H S πT)^[k] e.1) ∈ S := by
    intro k
    rw [partialStep_iterate_autActPartial, g.map_head]
    exact (hS _).symm
  have hfind : Nat.find (exit_reaches_S H S (autActPartial g hS πT) (g.aPerm e.1)
      (by rw [g.map_tail]; exact (hS _).mp e.2.1)
      (by rw [g.map_head]; intro hm; exact e.2.2 ((hS _).mpr hm))) =
      Nat.find (exit_reaches_S H S πT e.1 e.2.1 e.2.2) := by
    simp_rw [hiff]
  dsimp only
  rw [hfind, partialStep_iterate_autActPartial]

/-- Explicit induced automorphism of `splitDigraph H S πT` when `autActPartial g hS πT = πT`. -/
noncomputable def inducedAutSplit {V : Type} [DecidableEq V] {H : Multidigraph V} {S : Finset V}
    (g : MultidigraphAut H) (hS : ∀ v, v ∈ S ↔ g.vPerm v ∈ S)
    (πT : PartialTransition H S) (hfix : autActPartial g hS πT = πT) :
    MultidigraphAut (splitDigraph H S πT) where
  vPerm :=
    { toFun := fun u => ⟨g.vPerm u.1, (hS u.1).mp u.2⟩
      invFun := fun u => ⟨g.vPerm.symm u.1, by
        have := (hS (g.vPerm.symm u.1)).mpr (by rw [g.vPerm.apply_symm_apply]; exact u.2)
        exact this⟩
      left_inv := fun u => by apply Subtype.ext; simp
      right_inv := fun u => by apply Subtype.ext; simp }
  aPerm :=
    { toFun := fun b => match b with
        | Sum.inl a => Sum.inl ⟨g.aPerm a.1,
            by rw [g.map_tail]; exact (hS _).mp a.2.1,
            by rw [g.map_head]; exact (hS _).mp a.2.2⟩
        | Sum.inr e => Sum.inr ⟨g.aPerm e.1,
            by rw [g.map_tail]; exact (hS _).mp e.2.1,
            by rw [g.map_head]; intro hm; exact e.2.2 ((hS _).mpr hm)⟩
      invFun := fun b => match b with
        | Sum.inl a => Sum.inl ⟨g.aPerm.symm a.1,
            by
              have h1 := g.map_tail (g.aPerm.symm a.1)
              rw [g.aPerm.apply_symm_apply] at h1
              exact (hS _).mpr (h1 ▸ a.2.1),
            by
              have h1 := g.map_head (g.aPerm.symm a.1)
              rw [g.aPerm.apply_symm_apply] at h1
              exact (hS _).mpr (h1 ▸ a.2.2)⟩
        | Sum.inr e => Sum.inr ⟨g.aPerm.symm e.1,
            by
              have h1 := g.map_tail (g.aPerm.symm e.1)
              rw [g.aPerm.apply_symm_apply] at h1
              exact (hS _).mpr (h1 ▸ e.2.1),
            by
              have h1 := g.map_head (g.aPerm.symm e.1)
              rw [g.aPerm.apply_symm_apply] at h1
              intro hm; exact e.2.2 (h1 ▸ (hS _).mp hm)⟩
      left_inv := fun b => by rcases b with a | e <;> (dsimp only; congr 1; apply Subtype.ext; simp)
      right_inv := fun b => by rcases b with a | e <;> (dsimp only; congr 1; apply Subtype.ext; simp) }
  map_tail := fun b => by
    rcases b with a | e <;> (apply Subtype.ext; exact g.map_tail _)
  map_head := fun b => by
    rcases b with a | e
    · apply Subtype.ext; exact g.map_head a.1
    · apply Subtype.ext
      change H.head (walkEnd H S πT ⟨g.aPerm e.1,
        by rw [g.map_tail]; exact (hS _).mp e.2.1,
        by rw [g.map_head]; intro hm; exact e.2.2 ((hS _).mpr hm)⟩).1 =
        g.vPerm (H.head (walkEnd H S πT e).1)
      have h1 := walkEnd_autActPartial g hS πT e
      dsimp only at h1
      rw [hfix] at h1
      rw [h1, g.map_head]

/-- Power of `inducedAutSplit` matches `g ^ k` on vertices and arcs. -/
lemma inducedAutSplit_pow_vPerm {V : Type} [DecidableEq V] {H : Multidigraph V} {S : Finset V}
    (g : MultidigraphAut H) (hS : ∀ v, v ∈ S ↔ g.vPerm v ∈ S)
    (πT : PartialTransition H S) (hfix : autActPartial g hS πT = πT) (k : ℕ)
    (u : { v : V // v ∈ S }) :
    (((inducedAutSplit g hS πT hfix) ^ k).vPerm u).1 = ((g ^ k).vPerm u.1) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change (((inducedAutSplit g hS πT hfix) ^ k).vPerm ((inducedAutSplit g hS πT hfix).vPerm u)).1 =
      ((g ^ k).vPerm (g.vPerm u.1))
    rw [ih]
    rfl

lemma inducedAutSplit_pow_eq_one {V : Type} [DecidableEq V] {H : Multidigraph V} {S : Finset V}
    (g : MultidigraphAut H) (hS : ∀ v, v ∈ S ↔ g.vPerm v ∈ S)
    (πT : PartialTransition H S) (hfix : autActPartial g hS πT = πT) {k : ℕ}
    (hk : g ^ k = 1) :
    (inducedAutSplit g hS πT hfix) ^ k = 1 := by
  have ha_pow : ∀ (m : ℕ) (b : (splitDigraph H S πT).Arc),
      match b with
      | Sum.inl a => ∃ h1 h2, ((inducedAutSplit g hS πT hfix) ^ m).aPerm (Sum.inl a) =
          Sum.inl ⟨(g ^ m).aPerm a.1, h1, h2⟩
      | Sum.inr e => ∃ h1 h2, ((inducedAutSplit g hS πT hfix) ^ m).aPerm (Sum.inr e) =
          Sum.inr ⟨(g ^ m).aPerm e.1, h1, h2⟩ := by
    intro m
    induction m with
    | zero =>
      intro b; rcases b with a | e
      · exact ⟨a.2.1, a.2.2, rfl⟩
      · exact ⟨e.2.1, e.2.2, rfl⟩
    | succ m ih =>
      intro b; rcases b with a | e
      · rcases ih (Sum.inl a) with ⟨h1, h2, hm⟩
        have h1' : H.tail ((g ^ (m + 1)).aPerm a.1) ∈ S := by
          rw [pow_succ']; change H.tail (g.aPerm ((g ^ m).aPerm a.1)) ∈ S
          rw [g.map_tail]; exact (hS _).mp h1
        have h2' : H.head ((g ^ (m + 1)).aPerm a.1) ∈ S := by
          rw [pow_succ']; change H.head (g.aPerm ((g ^ m).aPerm a.1)) ∈ S
          rw [g.map_head]; exact (hS _).mp h2
        refine ⟨h1', h2', ?_⟩
        rw [pow_succ']
        change (inducedAutSplit g hS πT hfix).aPerm (((inducedAutSplit g hS πT hfix) ^ m).aPerm (Sum.inl a)) = _
        rw [hm]; dsimp only [inducedAutSplit, Equiv.coe_fn_mk]; congr 1; apply Subtype.ext
        change g.aPerm ((g ^ m).aPerm a.1) = (g ^ (m + 1)).aPerm a.1; rw [pow_succ']; rfl
      · rcases ih (Sum.inr e) with ⟨h1, h2, hm⟩
        have h1' : H.tail ((g ^ (m + 1)).aPerm e.1) ∈ S := by
          rw [pow_succ']; change H.tail (g.aPerm ((g ^ m).aPerm e.1)) ∈ S
          rw [g.map_tail]; exact (hS _).mp h1
        have h2' : H.head ((g ^ (m + 1)).aPerm e.1) ∉ S := by
          rw [pow_succ']; change H.head (g.aPerm ((g ^ m).aPerm e.1)) ∉ S
          rw [g.map_head]; intro hmem; exact h2 ((hS _).mpr hmem)
        refine ⟨h1', h2', ?_⟩
        rw [pow_succ']
        change (inducedAutSplit g hS πT hfix).aPerm (((inducedAutSplit g hS πT hfix) ^ m).aPerm (Sum.inr e)) = _
        rw [hm]; dsimp only [inducedAutSplit, Equiv.coe_fn_mk]; congr 1; apply Subtype.ext
        change g.aPerm ((g ^ m).aPerm e.1) = (g ^ (m + 1)).aPerm e.1; rw [pow_succ']; rfl
  apply MultidigraphAut.ext
  · apply Equiv.ext; intro u; apply Subtype.ext
    rw [inducedAutSplit_pow_vPerm, hk]; rfl
  · apply Equiv.ext; intro b
    rcases b with a | e
    · rcases ha_pow k (Sum.inl a) with ⟨h1, h2, hm⟩
      rw [hm]; congr 1; apply Subtype.ext
      change (g ^ k).aPerm a.1 = a.1; rw [hk]; rfl
    · rcases ha_pow k (Sum.inr e) with ⟨h1, h2, hm⟩
      rw [hm]; congr 1; apply Subtype.ext
      change (g ^ k).aPerm e.1 = e.1; rw [hk]; rfl

/-- **Remark 5.2**: Automorphism invariance of `cyc_T` and `j(H_{π_T}; x)` on orbits, and
induced automorphism of `H_{π_T}` when `g π_T = π_T`. -/
theorem rem_5_2_aut_proved {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (S : Finset V) (g : MultidigraphAut H)
    (hS : ∀ v, v ∈ S ↔ g.vPerm v ∈ S) (πT : PartialTransition H S) :
    cycInsideT H S (autActPartial g hS πT) = cycInsideT H S πT ∧
    circuitPoly (splitDigraph H S (autActPartial g hS πT)) = circuitPoly (splitDigraph H S πT) ∧
    (autActPartial g hS πT = πT →
      ∃ gS : MultidigraphAut (splitDigraph H S πT),
        ∀ u : { v : V // v ∈ S }, (gS.vPerm u).1 = g.vPerm u.1) := by
  classical
  -- Part 1: cycInsideT invariance via closedTArcs equivalence
  have hclosed_iff : ∀ a : H.Arc,
      (∀ n : ℕ, H.head ((partialStep H S (autActPartial g hS πT))^[n] (g.aPerm a)) ∉ S) ↔
      (∀ n : ℕ, H.head ((partialStep H S πT)^[n] a) ∉ S) := by
    intro a
    refine forall_congr' fun n => ?_
    rw [partialStep_iterate_autActPartial, g.map_head]
    exact not_congr (hS _).symm
  let eC : closedTArcs H S πT ≃ closedTArcs H S (autActPartial g hS πT) :=
    { toFun := fun a => ⟨g.aPerm a.1, (hclosed_iff a.1).mpr a.2⟩
      invFun := fun b => ⟨g.aPerm.symm b.1, (hclosed_iff (g.aPerm.symm b.1)).mp (by simpa using b.2)⟩
      left_inv := fun a => by apply Subtype.ext; simp
      right_inv := fun b => by apply Subtype.ext; simp }
  have hcyc : cycInsideT H S (autActPartial g hS πT) = cycInsideT H S πT := by
    unfold cycInsideT
    rw [← permCycleCount_equivCongr eC (closedTPerm H S πT)]
    congr 1
    apply Equiv.ext; intro b; apply Subtype.ext
    change partialStep H S (autActPartial g hS πT) b.1 = g.aPerm (partialStep H S πT (g.aPerm.symm b.1))
    rw [← partialStep_autActPartial g hS πT (g.aPerm.symm b.1), g.aPerm.apply_symm_apply]
  -- Part 2: circuitPoly invariance via multidigraph isomorphism
  let eV : { v : V // v ∈ S } ≃ { v : V // v ∈ S } :=
    { toFun := fun u => ⟨g.vPerm u.1, (hS u.1).mp u.2⟩
      invFun := fun u => ⟨g.vPerm.symm u.1,
        (hS (g.vPerm.symm u.1)).mpr (by rw [g.vPerm.apply_symm_apply]; exact u.2)⟩
      left_inv := fun u => by apply Subtype.ext; simp
      right_inv := fun u => by apply Subtype.ext; simp }
  let eA : (splitDigraph H S πT).Arc ≃ (splitDigraph H S (autActPartial g hS πT)).Arc :=
    { toFun := fun b => match b with
        | Sum.inl a => Sum.inl ⟨g.aPerm a.1,
            by rw [g.map_tail]; exact (hS _).mp a.2.1,
            by rw [g.map_head]; exact (hS _).mp a.2.2⟩
        | Sum.inr e => Sum.inr ⟨g.aPerm e.1,
            by rw [g.map_tail]; exact (hS _).mp e.2.1,
            by rw [g.map_head]; intro hm; exact e.2.2 ((hS _).mpr hm)⟩
      invFun := fun b => match b with
        | Sum.inl a => Sum.inl ⟨g.aPerm.symm a.1,
            by
              have h1 := g.map_tail (g.aPerm.symm a.1)
              rw [g.aPerm.apply_symm_apply] at h1
              exact (hS _).mpr (h1 ▸ a.2.1),
            by
              have h1 := g.map_head (g.aPerm.symm a.1)
              rw [g.aPerm.apply_symm_apply] at h1
              exact (hS _).mpr (h1 ▸ a.2.2)⟩
        | Sum.inr e => Sum.inr ⟨g.aPerm.symm e.1,
            by
              have h1 := g.map_tail (g.aPerm.symm e.1)
              rw [g.aPerm.apply_symm_apply] at h1
              exact (hS _).mpr (h1 ▸ e.2.1),
            by
              have h1 := g.map_head (g.aPerm.symm e.1)
              rw [g.aPerm.apply_symm_apply] at h1
              intro hm; exact e.2.2 (h1 ▸ (hS _).mp hm)⟩
      left_inv := fun b => by rcases b with a | e <;> (dsimp only; congr 1; apply Subtype.ext; simp)
      right_inv := fun b => by rcases b with a | e <;> (dsimp only; congr 1; apply Subtype.ext; simp) }
  have hpoly : circuitPoly (splitDigraph H S (autActPartial g hS πT)) =
      circuitPoly (splitDigraph H S πT) :=
    (circuitPoly_eq_of_equiv (splitDigraph H S πT) (splitDigraph H S (autActPartial g hS πT))
      eV eA
      (fun b => by rcases b with a | e <;> (apply Subtype.ext; exact g.map_tail _))
      (fun b => by
        rcases b with a | e
        · apply Subtype.ext; exact g.map_head a.1
        · apply Subtype.ext
          change H.head (walkEnd H S (autActPartial g hS πT) ⟨g.aPerm e.1,
            by rw [g.map_tail]; exact (hS _).mp e.2.1,
            by rw [g.map_head]; intro hm; exact e.2.2 ((hS _).mpr hm)⟩).1 =
            g.vPerm (H.head (walkEnd H S πT e).1)
          have h1 := walkEnd_autActPartial g hS πT e
          dsimp only at h1
          rw [h1, g.map_head])).symm
  -- Part 3: induced automorphism when g fixes πT
  refine ⟨hcyc, hpoly, fun hfix => ⟨inducedAutSplit g hS πT hfix, fun _ => rfl⟩⟩

/-! ### Part 2: Lemma 5.3 (`lem_5_3_three`) and Lemma 5.4 (`lem_5_4_quad_S`) -/

/-- **Lemma 5.3**: For prime `q` and `n > 2q`, if `H` is `n`-regular on at least 2 vertices
with all `M_{uv} ≥ 1`, then `v_q(j(M)) ≥ 3`. -/
theorem lem_5_3_three_proved {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (q n : ℕ) (hq : q.Prime) (hn : 2 * q < n)
    (hreg : IsRegular H n) (hV : 2 ≤ Fintype.card V)
    (hpos : ∀ u v : V, 1 ≤ adjMatrix H u v) :
    (3 : ℕ∞) ≤ qVal q (circuitEval (adjMatrix H) n) := by
  have hind := prop_3_5_quad_ind_proved H n q hreg (by omega) hpos hq
  have hf1 : 2 ≤ fVal q n 1 := by
    rw [fVal_one (by have := hq.pos; omega)]
    have hdiv := div_le_padicValNat_factorial hq n
    have h2 : 2 ≤ n / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by omega)
    omega
  have hf2 : 1 ≤ fVal q n 2 := by
    have hlin := linear_lower_bound_fVal (n := n) hq (by norm_num : 1 ≤ 2) (by have := hq.two_le; omega)
    have hstrict : 0 < q * fVal q n 2 := by have := hq.two_le; omega
    exact Nat.pos_of_mul_pos_left hstrict
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (Fintype.card V) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]; omega
  have hsum3 : 3 ≤ ∑ N' ∈ Finset.Icc 1 (Fintype.card V), fVal q n N' := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fVal q n) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h1
    omega
  have hcast : ((3 : ℕ) : ℕ∞) ≤ ∑ N' ∈ Finset.Icc 1 (Fintype.card V), (fVal q n N' : ℕ∞) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr hsum3
  exact le_trans hcast hind

/-- Helper: `qVal q` of a finite sum is at least any lower bound `b` that bounds every term. -/
lemma le_qVal_sum {ι : Type*} {q : ℕ} (hq : q.Prime) (s : Finset ι) (f : ι → ℤ) (b : ℕ∞)
    (hf : ∀ i ∈ s, b ≤ qVal q (f i)) :
    b ≤ qVal q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qVal_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))) (min_le_qVal_add hq _ _)

open scoped Classical in
/-- Helper: group a sum over `X` into `G`-orbits when `f` is `G`-invariant. -/
lemma sum_eq_sum_orbits {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [Fintype (Quotient (MulAction.orbitRel G X))]
    (f : X → ℤ) (hinv : ∀ g : G, ∀ x : X, f (g • x) = f x) :
    ∑ x : X, f x =
      ∑ ω : Quotient (MulAction.orbitRel G X),
        ((Finset.univ.filter fun x : X => Quotient.mk (MulAction.orbitRel G X) x = ω).card : ℤ) *
          f (Quotient.out ω) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (MulAction.orbitRel G X))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun x : X => Quotient.mk (MulAction.orbitRel G X) x = ω),
      f x =
      ∑ _x ∈ Finset.univ.filter (fun x : X => Quotient.mk (MulAction.orbitRel G X) x = ω),
        f (Quotient.out ω) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hrel : (MulAction.orbitRel G X) x (Quotient.out ω) := by
      apply Quotient.exact
      rw [(Finset.mem_filter.mp hx).2, Quotient.out_eq]
    rcases MulAction.mem_orbit_iff.mp hrel with ⟨g, rfl⟩
    exact hinv g (Quotient.out ω)
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

open scoped Classical in
/-- The cardinality of the orbit of `x` in `sum_eq_sum_orbits` equals `Fintype.card (MulAction.orbit G x)`. -/
lemma card_orbit_fiber_eq {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (ω : Quotient (MulAction.orbitRel G X)) [Fintype (MulAction.orbit G (Quotient.out ω))] :
    (Finset.univ.filter fun x : X => Quotient.mk (MulAction.orbitRel G X) x = ω).card =
      Fintype.card (MulAction.orbit G (Quotient.out ω)) := by
  classical
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun x => ⟨x.1, by
        have hrel : (MulAction.orbitRel G X) x.1 (Quotient.out ω) :=
          Quotient.exact (x.2.trans (Quotient.out_eq ω).symm)
        exact hrel⟩
      invFun := fun y => ⟨y.1, by
        have h1 : Quotient.mk (MulAction.orbitRel G X) y.1 =
            Quotient.mk (MulAction.orbitRel G X) (Quotient.out ω) := Quotient.sound y.2
        rw [h1, Quotient.out_eq]⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun y => by apply Subtype.ext; rfl }

/-- Helper: `S`-preserving subgroup of `MultidigraphAut H` acts on `PartialTransition H S`. -/
def StabAut {V : Type} (H : Multidigraph V) (S : Finset V) : Subgroup (MultidigraphAut H) where
  carrier := { g | ∀ v, v ∈ S ↔ g.vPerm v ∈ S }
  mul_mem' := fun {a b} ha hb v => (hb v).trans (ha (b.vPerm v))
  one_mem' := fun _ => Iff.rfl
  inv_mem' := fun {a} ha v => by
    have h1 := ha (a.vPerm.symm v)
    change v ∈ S ↔ a.vPerm.symm v ∈ S
    rw [a.vPerm.apply_symm_apply] at h1
    exact h1.symm

instance {V : Type} [DecidableEq V] (H : Multidigraph V) (S : Finset V) :
    MulAction (StabAut H S) (PartialTransition H S) where
  smul g πT := autActPartial g.1 g.2 πT
  one_smul πT := autActPartial_one (fun _ => Iff.rfl) πT
  mul_smul g₁ g₂ πT := autActPartial_mul g₁.1 g₂.1 g₁.2 g₂.2 (g₁ * g₂).2 πT

set_option maxHeartbeats 800000 in
/-- **Lemma 5.4**: For odd prime `q` and `n > 2q`, if `H` is `n`-regular on `S₀ ⊔ S₁` with
`|S₀| = |S₁| = q`, all `M_{uv} ≥ 1`, `M_{ab} = 1` for `a ∈ S₀, b ∈ S₁`, and `g` is an
automorphism of order `q` fixing `S₀` pointwise and acting transitively on `S₁`, then
`v_q(j(M)) ≥ 4`. -/
theorem lem_5_4_quad_S_proved {V : Type} [Fintype V] [DecidableEq V]
    (H : Multidigraph V) (q n : ℕ) (hq : q.Prime) (hodd : q ≠ 2) (hn : 2 * q < n)
    (hreg : IsRegular H n) (S₀ S₁ : Finset V)
    (hdisj : Disjoint S₀ S₁) (hcov : S₀ ∪ S₁ = Finset.univ)
    (hcard0 : S₀.card = q) (hcard1 : S₁.card = q)
    (hpos : ∀ u v : V, 1 ≤ adjMatrix H u v)
    (h1 : ∀ a ∈ S₀, ∀ b ∈ S₁, adjMatrix H a b = 1)
    (g : MultidigraphAut H) (hord : orderOf g = q)
    (hfix : ∀ a ∈ S₀, g.vPerm a = a)
    (htrans : ∀ b₁ ∈ S₁, ∀ b₂ ∈ S₁, ∃ k : ℕ, (g.vPerm ^ k) b₁ = b₂) :
    (4 : ℕ∞) ≤ qVal q (circuitEval (adjMatrix H) n) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
  have hmem_S₁ : ∀ v : V, v ∉ S₀ ↔ v ∈ S₁ := by
    intro v
    constructor
    · intro hv
      have : v ∈ S₀ ∪ S₁ := hcov ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp this with h0 | h1'
      · exact absurd h0 hv
      · exact h1'
    · intro hv h0
      exact Finset.disjoint_left.mp hdisj h0 hv
  have hS_pres : ∀ v : V, v ∈ S₀ ↔ g.vPerm v ∈ S₀ := by
    intro v
    constructor
    · intro hv; rw [hfix v hv]; exact hv
    · intro hgv
      by_contra hv
      have hv1 : v ∈ S₁ := (hmem_S₁ v).mp hv
      -- g.vPerm fixes S₀ pointwise, so g.vPerm (g.vPerm v) = g.vPerm v ⇒ v = g.vPerm v ∈ S₀, contradiction!
      have h2 := hfix (g.vPerm v) hgv
      have hv_eq := g.vPerm.injective h2
      exact hv (hv_eq ▸ hgv)
  -- Apply Lemma 5.1 with S = S₀ and evaluate at x = -n
  have hsplit := lem_5_1_quad_split_proved H n hreg S₀ hS₀_ne
  have heval := congrArg (Polynomial.eval (-(n : ℤ))) hsplit.1
  rw [circuitPoly_eval_eq_circuitEval H n, crowdsharp_polynomial_eval_sum] at heval
  rw [heval]
  -- Subgroup G = zpowers ⟨g, hS_pres⟩ ≤ StabAut H S₀ of order q acting on PartialTransition H S₀
  let gStab : StabAut H S₀ := ⟨g, hS_pres⟩
  let G := Subgroup.zpowers gStab
  haveI : Finite (MultidigraphAut H) :=
    Finite.of_injective (fun x : MultidigraphAut H => (x.vPerm, x.aPerm))
      (fun _ _ h => MultidigraphAut.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  let _ : Fintype G := Fintype.ofFinite _
  have hord_gStab : orderOf gStab = q := by
    have h1' : orderOf (gStab : MultidigraphAut H) = orderOf gStab := Subgroup.orderOf_coe gStab
    rw [← h1', hord]
  have hcardG : Fintype.card G = q := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord_gStab]
  -- Term function is G-invariant by Remark 5.2
  let term (πT : PartialTransition H S₀) : ℤ :=
    (Polynomial.X ^ cycInsideT H S₀ πT * circuitPoly (splitDigraph H S₀ πT)).eval (-(n : ℤ))
  have hinv : ∀ h : G, ∀ πT : PartialTransition H S₀, term (h • πT) = term πT := by
    intro h πT
    have hrem := rem_5_2_aut_proved H S₀ h.1.1 h.1.2 πT
    change (Polynomial.X ^ cycInsideT H S₀ (autActPartial h.1.1 h.1.2 πT) *
      circuitPoly (splitDigraph H S₀ (autActPartial h.1.1 h.1.2 πT))).eval (-(n : ℤ)) =
      (Polynomial.X ^ cycInsideT H S₀ πT * circuitPoly (splitDigraph H S₀ πT)).eval (-(n : ℤ))
    rw [hrem.1, hrem.2.1]
  let _ : Fintype (Quotient (MulAction.orbitRel G (PartialTransition H S₀))) := Fintype.ofFinite _
  rw [sum_eq_sum_orbits term hinv]
  refine le_qVal_sum hq Finset.univ _ (4 : ℕ∞) fun ω _ => ?_
  set πT := Quotient.out ω
  let _ : Fintype (MulAction.orbit G πT) := Fintype.ofFinite _
  have horb_dvd : (Finset.univ.filter fun x : PartialTransition H S₀ =>
      Quotient.mk (MulAction.orbitRel G (PartialTransition H S₀)) x = ω).card ∣ q := by
    rw [card_orbit_fiber_eq ω, ← hcardG]
    exact ⟨Fintype.card (MulAction.stabilizer G πT),
      (MulAction.card_orbit_mul_card_stabilizer_eq_card_group G πT).symm⟩
  have hsplit_πT := hsplit.2 πT
  have hreg_S₀ : IsRegular (splitDigraph H S₀ πT) n := hsplit_πT.1
  have hpos_S₀ : ∀ u v : { v : V // v ∈ S₀ }, 1 ≤ adjMatrix (splitDigraph H S₀ πT) u v := by
    rcases hsplit_πT.2 with ⟨R, hMR, _, _⟩
    intro u v
    rw [hMR]
    have := hpos u.1 v.1
    change 1 ≤ adjMatrix H u.1 v.1 + R u v
    omega
  have hcard_S₀ : Fintype.card { v : V // v ∈ S₀ } = q := by
    rw [Fintype.card_coe, hcard0]
  have hterm_val : qVal q (term πT) ≥ qVal q (circuitEval (adjMatrix (splitDigraph H S₀ πT)) n) := by
    dsimp only [term]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      circuitPoly_eval_eq_circuitEval, qVal_mul hq]
    exact le_add_self
  rcases hq.eq_one_or_self_of_dvd _ horb_dvd with hcard1' | hcardq
  · -- Fixed point: orbit size 1, so g fixes πT!
    rw [hcard1', Nat.cast_one, one_mul]
    have hfix_πT : autActPartial g hS_pres πT = πT := by
      have horb1 : Fintype.card (MulAction.orbit G πT) = 1 := by
        rw [← card_orbit_fiber_eq ω]; exact hcard1'
      have hmem1 : (⟨gStab, Subgroup.mem_zpowers gStab⟩ : G) • πT ∈ MulAction.orbit G πT :=
        ⟨⟨gStab, Subgroup.mem_zpowers gStab⟩, rfl⟩
      have hmem2 : πT ∈ MulAction.orbit G πT := ⟨1, one_smul G πT⟩
      have heq := (Fintype.card_eq_one_iff.mp horb1)
      rcases heq with ⟨z, hz⟩
      have h1' : (⟨_, hmem1⟩ : MulAction.orbit G πT) = z := hz _
      have h2' : (⟨_, hmem2⟩ : MulAction.orbit G πT) = z := hz _
      exact congrArg Subtype.val (h1'.trans h2'.symm)
    -- Pick a ∈ S₀ and b₀ ∈ S₁; all q exit arcs a → b (b ∈ S₁) end at the SAME vertex w ∈ S₀!
    obtain ⟨a, ha⟩ := hS₀_ne
    obtain ⟨b₀, hb₀⟩ := hS₁_ne
    have hex_arc : ∀ b ∈ S₁, ∃! e : H.Arc, H.tail e = a ∧ H.head e = b := by
      intro b hb
      rcases Finset.card_eq_one.mp (h1 a ha b hb) with ⟨e, he⟩
      refine ⟨e, ?_, fun e' he' => ?_⟩
      · have : e ∈ Finset.univ.filter (fun x : H.Arc => H.tail x = a ∧ H.head x = b) := by
          rw [he]; simp
        exact (Finset.mem_filter.mp this).2
      · have : e' ∈ ({e} : Finset H.Arc) := by
          rw [← he]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩
        exact Finset.mem_singleton.mp this
    let e₀ : { x : H.Arc // H.tail x ∈ S₀ ∧ H.head x ∉ S₀ } :=
      ⟨(hex_arc b₀ hb₀).choose,
        (hex_arc b₀ hb₀).choose_spec.1.1.symm ▸ ha,
        (hmem_S₁ _).mpr ((hex_arc b₀ hb₀).choose_spec.1.2.symm ▸ hb₀)⟩
    let w : { v : V // v ∈ S₀ } := ⟨H.head (walkEnd H S₀ πT e₀).1, (walkEnd H S₀ πT e₀).2⟩
    -- For every k : ℕ, g^k fixes πT and maps e₀ to the unique arc a → (g.vPerm^k) b₀,
    -- whose walkEnd has head = (g.vPerm^k) w.1 = w.1!
    have hpow_S : ∀ (k : ℕ) (v : V), v ∈ S₀ ↔ (g ^ k).vPerm v ∈ S₀ := by
      intro k v
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ']
        change v ∈ S₀ ↔ g.vPerm ((g ^ k).vPerm v) ∈ S₀
        exact ih.trans (hS_pres _)
    have hfix_pow : ∀ k : ℕ, autActPartial (g ^ k) (hpow_S k) πT = πT := by
      intro k
      induction k with
      | zero => exact autActPartial_one _ πT
      | succ k ih =>
        have h1' := autActPartial_mul g (g ^ k) hS_pres (hpow_S k) (by
          intro v; change v ∈ S₀ ↔ g.vPerm ((g ^ k).vPerm v) ∈ S₀
          exact (hpow_S k v).trans (hS_pres _)) πT
        have heq : autActPartial (g ^ (k + 1)) (hpow_S (k + 1)) πT =
            autActPartial (g * g ^ k) (by
              intro v; change v ∈ S₀ ↔ g.vPerm ((g ^ k).vPerm v) ∈ S₀
              exact (hpow_S k v).trans (hS_pres _)) πT := by
          congr 1; exact pow_succ' g k
        rw [heq, h1', ih, hfix_πT]
    have hpow_fix_S₀ : ∀ (k : ℕ) (v : V), v ∈ S₀ → ((g ^ k).vPerm v) = v := by
      intro k v hv
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ']
        change g.vPerm ((g ^ k).vPerm v) = v
        rw [ih, hfix v hv]
    have hpow_vPerm : ∀ k : ℕ, (g ^ k).vPerm = g.vPerm ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ']
        change g.vPerm * (g ^ k).vPerm = g.vPerm * g.vPerm ^ k
        rw [ih]
    have hall_end_w : ∀ (b : V) (hb : b ∈ S₁),
        H.head (walkEnd H S₀ πT ⟨(hex_arc b hb).choose,
          (hex_arc b hb).choose_spec.1.1.symm ▸ ha,
          (hmem_S₁ _).mpr ((hex_arc b hb).choose_spec.1.2.symm ▸ hb)⟩).1 = w.1 := by
      intro b hb
      obtain ⟨k, hk⟩ := htrans b₀ hb₀ b hb
      have hgk_S : ∀ v, v ∈ S₀ ↔ (g ^ k).vPerm v ∈ S₀ := fun v => by
        clear hk
        rw [hpow_vPerm]; induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ']; exact ih.trans (hS_pres _)
      have hgk_e₀ : (g ^ k).aPerm e₀.1 = (hex_arc b hb).choose := by
        apply (hex_arc b hb).choose_spec.2
        constructor
        · rw [(g ^ k).map_tail, (hex_arc b₀ hb₀).choose_spec.1.1, hpow_fix_S₀ k a ha]
        · rw [(g ^ k).map_head, (hex_arc b₀ hb₀).choose_spec.1.2, hpow_vPerm, hk]
      have hwalk := walkEnd_autActPartial (g ^ k) hgk_S πT e₀
      dsimp only at hwalk
      have hfixk : autActPartial (g ^ k) hgk_S πT = πT := hfix_pow k
      rw [hfixk] at hwalk
      have he_eq : (⟨(g ^ k).aPerm e₀.1,
          by rw [(g ^ k).map_tail]; exact (hgk_S _).mp e₀.2.1,
          by rw [(g ^ k).map_head]; intro hm; exact e₀.2.2 ((hgk_S _).mpr hm)⟩ :
          { x : H.Arc // H.tail x ∈ S₀ ∧ H.head x ∉ S₀ }) =
          ⟨(hex_arc b hb).choose,
            (hex_arc b hb).choose_spec.1.1.symm ▸ ha,
            (hmem_S₁ _).mpr ((hex_arc b hb).choose_spec.1.2.symm ▸ hb)⟩ :=
        Subtype.ext hgk_e₀
      rw [← he_eq, hwalk, (g ^ k).map_head, hpow_fix_S₀ k w.1 w.2]
    -- Hence adjMatrix (splitDigraph H S₀ πT) ⟨a, ha⟩ w ≥ q + 1 (at least 1 internal arc + q virtual arcs)!
    have hM_aw_ge : q ≤ adjMatrix (splitDigraph H S₀ πT) ⟨a, ha⟩ w := by
      let f : { b : V // b ∈ S₁ } → (splitDigraph H S₀ πT).Arc := fun b =>
        Sum.inr ⟨(hex_arc b.1 b.2).choose,
          (hex_arc b.1 b.2).choose_spec.1.1.symm ▸ ha,
          (hmem_S₁ _).mpr ((hex_arc b.1 b.2).choose_spec.1.2.symm ▸ b.2)⟩
      have hinj : Function.Injective f := by
        intro b₁ b₂ heq
        have hval : (hex_arc b₁.1 b₁.2).choose = (hex_arc b₂.1 b₂.2).choose :=
          congrArg Subtype.val (Sum.inr.inj heq)
        apply Subtype.ext
        have h1' := (hex_arc b₁.1 b₁.2).choose_spec.1.2
        have h2' := (hex_arc b₂.1 b₂.2).choose_spec.1.2
        rw [hval] at h1'
        exact h1'.symm.trans h2'
      unfold adjMatrix; dsimp only [Matrix.of_apply]
      calc q = (Finset.univ : Finset { b : V // b ∈ S₁ }).card := by
              rw [Finset.card_univ, Fintype.card_coe, hcard1]
        _ = ((Finset.univ : Finset { b : V // b ∈ S₁ }).image f).card :=
              (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card (by
              intro e he
              rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨Subtype.ext (hex_arc b.1 b.2).choose_spec.1.1,
                Subtype.ext (hall_end_w b.1 b.2)⟩)
    -- Apply Corollary 3.4 at w to splitDigraph H S₀ πT!
    have hcor := cor_3_4_quad_elim_proved (splitDigraph H S₀ πT) n q hreg_S₀ (by omega) w hq
    dsimp only at hcor
    have hcol_ge1 : 1 ≤ multiplicity q (∏ u : { v : V // v ∈ S₀ },
        (adjMatrix (splitDigraph H S₀ πT) u w).factorial) := by
      have hdvd1 : q ∣ (adjMatrix (splitDigraph H S₀ πT) ⟨a, ha⟩ w).factorial :=
        Nat.dvd_factorial hq.pos hM_aw_ge
      have hdvd2 : (adjMatrix (splitDigraph H S₀ πT) ⟨a, ha⟩ w).factorial ∣
          ∏ u : { v : V // v ∈ S₀ }, (adjMatrix (splitDigraph H S₀ πT) u w).factorial :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨a, ha⟩ : { v : V // v ∈ S₀ }))
      exact one_le_padicValNat_of_dvd
        (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _) (dvd_trans hdvd1 hdvd2)
    have hR_ge3 : ∀ R : { R : Matrix { v : { v : V // v ∈ S₀ } // v ≠ w }
        { v : { v : V // v ∈ S₀ } // v ≠ w } ℕ // ValidProfile (adjMatrix (splitDigraph H S₀ πT)) w R },
        (3 : ℕ∞) ≤ qVal q (circuitEval (subMatrix (adjMatrix (splitDigraph H S₀ πT)) w + R.1) n) := by
      intro R
      let M' := subMatrix (adjMatrix (splitDigraph H S₀ πT)) w + R.1
      let G' := ofMatrix M'
      have hM'_eq : adjMatrix G' = M' := adjMatrix_ofMatrix M'
      have hcard' : Fintype.card { v : { v : V // v ∈ S₀ } // v ≠ w } = q - 1 := by
        have h1' := Fintype.card_subtype_compl (fun v : { v : V // v ∈ S₀ } => v = w)
        have h2' : Fintype.card { v : { v : V // v ∈ S₀ } // v = w } = 1 := Fintype.card_unique
        rw [h2', hcard_S₀] at h1'
        exact h1'
      have hreg' : IsRegular G' n := by
        rw [isRegular_iff_adjMatrix, hM'_eq]
        have hregM := (isRegular_iff_adjMatrix (splitDigraph H S₀ πT) n).mp hreg_S₀
        constructor
        · intro v
          simp only [M', Matrix.add_apply, subMatrix, Matrix.of_apply, Finset.sum_add_distrib]
          rw [R.2.2 v]
          have hcol := hregM.1 v.1
          rw [← Finset.add_sum_erase Finset.univ (fun u => adjMatrix (splitDigraph H S₀ πT) u v.1)
            (Finset.mem_univ w)] at hcol
          have hsub_sum : ∑ u : { u : { v : V // v ∈ S₀ } // u ≠ w },
              adjMatrix (splitDigraph H S₀ πT) u.1 v.1 =
              ∑ u ∈ Finset.univ.erase w, adjMatrix (splitDigraph H S₀ πT) u v.1 := by
            refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
            · intro u _; exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩
            · intro u₁ _ u₂ _ h; exact Subtype.ext h
            · intro u hu; exact ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hsub_sum]; omega
        · intro u
          simp only [M', Matrix.add_apply, subMatrix, Matrix.of_apply, Finset.sum_add_distrib]
          rw [R.2.1 u]
          have hrow := hregM.2 u.1
          rw [← Finset.add_sum_erase Finset.univ (fun v => adjMatrix (splitDigraph H S₀ πT) u.1 v)
            (Finset.mem_univ w)] at hrow
          have hsub_sum : ∑ v : { v : { v : V // v ∈ S₀ } // v ≠ w },
              adjMatrix (splitDigraph H S₀ πT) u.1 v.1 =
              ∑ v ∈ Finset.univ.erase w, adjMatrix (splitDigraph H S₀ πT) u.1 v := by
            refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
            · intro v _; exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
            · intro v₁ _ v₂ _ h; exact Subtype.ext h
            · intro v hv; exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hsub_sum]; omega
      have hpos' : ∀ u v, 1 ≤ adjMatrix G' u v := by
        intro u v; rw [hM'_eq]
        have := hpos_S₀ u.1 v.1
        change 1 ≤ adjMatrix (splitDigraph H S₀ πT) u.1 v.1 + R.1 u v
        omega
      have h3 := lem_5_3_three_proved G' q n hq hn hreg' (by omega) hpos'
      rwa [hM'_eq] at h3
    have hiInf : (3 : ℕ∞) ≤
        ⨅ R : { R : Matrix { v : { v : V // v ∈ S₀ } // v ≠ w }
            { v : { v : V // v ∈ S₀ } // v ≠ w } ℕ // ValidProfile (adjMatrix (splitDigraph H S₀ πT)) w R },
          qVal q (circuitEval (subMatrix (adjMatrix (splitDigraph H S₀ πT)) w + R.1) n) :=
      le_iInf hR_ge3
    calc (4 : ℕ∞) = (1 : ℕ∞) + (3 : ℕ∞) := by norm_num
      _ ≤ (multiplicity q (∏ u : { v : V // v ∈ S₀ },
            (adjMatrix (splitDigraph H S₀ πT) u w).factorial) : ℕ∞) +
            ⨅ R : { R : Matrix { v : { v : V // v ∈ S₀ } // v ≠ w }
                { v : { v : V // v ∈ S₀ } // v ≠ w } ℕ // ValidProfile (adjMatrix (splitDigraph H S₀ πT)) w R },
              qVal q (circuitEval (subMatrix (adjMatrix (splitDigraph H S₀ πT)) w + R.1) n) :=
          add_le_add (by exact_mod_cast hcol_ge1) hiInf
      _ ≤ qVal q (circuitEval (adjMatrix (splitDigraph H S₀ πT)) n) := hcor
      _ ≤ qVal q (term πT) := hterm_val
  · -- Orbit of size q: factor q times lem_5_3_three (v_q ≥ 3) gives v_q ≥ 4!
    rw [hcardq, qVal_mul hq, qVal_natCast hq.ne_zero, padicValNat.self hq.one_lt]
    have h3 := lem_5_3_three_proved (splitDigraph H S₀ πT) q n hq hn hreg_S₀ (by omega) hpos_S₀
    calc (4 : ℕ∞) = (1 : ℕ∞) + (3 : ℕ∞) := by norm_num
      _ ≤ (1 : ℕ∞) + qVal q (term πT) := add_le_add (le_refl _) (le_trans h3 hterm_val)

/-! ### Part 3: Theorem 5.5 (`thm_5_5_quad_P`) -/

/-- Construct a concrete `q`-cycle on the upper half `{q, ..., 2q - 1}` of `Fin (2 * q)`. -/
private def halfCycle (q : ℕ) [NeZero q] (b : Fin 2) : Equiv.Perm (Fin (2 * q)) where
  toFun i :=
    if h : i.val / q = b.val then
      ⟨b.val * q + (i.val % q + 1) % q, by
        have hq : 0 < q := NeZero.pos q
        have hmod : (i.val % q + 1) % q < q := Nat.mod_lt _ hq
        have hb : b.val ≤ 1 := by omega
        nlinarith⟩
    else i
  invFun i :=
    if h : i.val / q = b.val then
      ⟨b.val * q + (i.val % q + q - 1) % q, by
        have hq : 0 < q := NeZero.pos q
        have hmod : (i.val % q + q - 1) % q < q := Nat.mod_lt _ hq
        have hb : b.val ≤ 1 := by omega
        nlinarith⟩
    else i
  left_inv i := by
    have hq : 0 < q := NeZero.pos q
    by_cases h : i.val / q = b.val
    · simp only [h, ↓reduceDIte]
      have hdiv : (b.val * q + (i.val % q + 1) % q) / q = b.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq,
          Nat.div_eq_of_lt (Nat.mod_lt _ hq), zero_add]
      have hmod1 : (b.val * q + (i.val % q + 1) % q) % q = (i.val % q + 1) % q := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
      simp only [hdiv, ↓reduceDIte, hmod1]
      apply Fin.ext; dsimp only
      have hstep : ((i.val % q + 1) % q + q - 1) % q = i.val % q := by
        have hlt : i.val % q < q := Nat.mod_lt _ hq
        by_cases hlast : i.val % q + 1 = q
        · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show q - 1 < q by omega)]; omega
        · rw [Nat.mod_eq_of_lt (show i.val % q + 1 < q by omega)]
          have : i.val % q + 1 + q - 1 = i.val % q + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hstep, ← h, Nat.mul_comm, Nat.div_add_mod]
    · simp [h]
  right_inv i := by
    have hq : 0 < q := NeZero.pos q
    by_cases h : i.val / q = b.val
    · simp only [h, ↓reduceDIte]
      have hdiv : (b.val * q + (i.val % q + q - 1) % q) / q = b.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq,
          Nat.div_eq_of_lt (Nat.mod_lt _ hq), zero_add]
      have hmod1 : (b.val * q + (i.val % q + q - 1) % q) % q = (i.val % q + q - 1) % q := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
      simp only [hdiv, ↓reduceDIte, hmod1]
      apply Fin.ext; dsimp only
      have hstep : ((i.val % q + q - 1) % q + 1) % q = i.val % q := by
        have hlt : i.val % q < q := Nat.mod_lt _ hq
        by_cases h0 : i.val % q = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (show q - 1 < q by omega),
            Nat.sub_add_cancel hq, Nat.mod_self]
        · have : i.val % q + q - 1 = (i.val % q - 1) + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val % q - 1 < q by omega),
            Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hlt]
      rw [hstep, ← h, Nat.mul_comm, Nat.div_add_mod]
    · simp [h]

private lemma halfCycle_pow_apply (q : ℕ) [NeZero q] (b : Fin 2) (k : ℕ) (i : Fin (2 * q)) :
    (halfCycle q b ^ k) i =
      if i.val / q = b.val then
        ⟨b.val * q + (i.val % q + k) % q, by
          have hq : 0 < q := NeZero.pos q
          have hmod : (i.val % q + k) % q < q := Nat.mod_lt _ hq
          have hb : b.val ≤ 1 := by omega
          nlinarith⟩
      else i := by
  have hq : 0 < q := NeZero.pos q
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs with h
    · apply Fin.ext; dsimp only
      rw [Nat.mod_mod, ← h, Nat.div_add_mod']
    · rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    by_cases h : i.val / q = b.val
    · simp only [h, ↓reduceIte]
      have hdiv : (b.val * q + (i.val % q + k) % q) / q = b.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq,
          Nat.div_eq_of_lt (Nat.mod_lt _ hq), zero_add]
      have hmod1 : (b.val * q + (i.val % q + k) % q) % q = (i.val % q + k) % q := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
      simp only [halfCycle, Equiv.coe_fn_mk, hdiv, ↓reduceDIte, hmod1]
      apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, add_assoc]
    · simp [h, halfCycle]

private lemma halfCycle_pow_q (q : ℕ) [NeZero q] (b : Fin 2) : halfCycle q b ^ q = 1 := by
  apply Equiv.ext; intro i
  rw [halfCycle_pow_apply]
  split_ifs with h
  · apply Fin.ext; dsimp only
    rw [Nat.add_mod_right, Nat.mod_mod, ← h, Nat.div_add_mod']; rfl
  · rfl

private lemma halfCycle_comm (q : ℕ) [NeZero q] :
    halfCycle q 0 * halfCycle q 1 = halfCycle q 1 * halfCycle q 0 := by
  have hq : 0 < q := NeZero.pos q
  apply Equiv.ext; intro i
  change halfCycle q 0 (halfCycle q 1 i) = halfCycle q 1 (halfCycle q 0 i)
  by_cases h0 : i.val / q = 0
  · have h1 : i.val / q ≠ 1 := by omega
    have hdiv0 : (0 * q + (i.val % q + 1) % q) / q = 0 := by
      simp [Nat.div_eq_of_lt (Nat.mod_lt _ hq)]
    have hdiv0_ne1 : (0 * q + (i.val % q + 1) % q) / q ≠ 1 := by rw [hdiv0]; omega
    simp only [halfCycle, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, h0, h1, Nat.zero_ne_one,
      ↓reduceDIte, hdiv0_ne1]
  · have hdiv_lt : i.val / q < 2 := Nat.div_lt_of_lt_mul (by linarith [i.isLt])
    have h1 : i.val / q = 1 := by
      cases hd : i.val / q with
      | zero => exact absurd hd h0
      | succ k => cases k with
        | zero => rfl
        | succ k => rw [hd] at hdiv_lt; omega
    have hdiv1 : (1 * q + (i.val % q + 1) % q) / q = 1 := by
      rw [one_mul, Nat.add_comm, Nat.add_div_right _ hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq)]
    have hdiv1_ne0 : (1 * q + (i.val % q + 1) % q) / q ≠ 0 := by rw [hdiv1]; omega
    simp only [halfCycle, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, h0, h1, Nat.one_ne_zero,
      ↓reduceDIte, hdiv1_ne0]

set_option maxHeartbeats 800000 in
/-- **Theorem 5.5**: For odd prime `q` and even `n` with `2q < n < 3q`, `q^2 ∣ D_n`,
`v_q(n!) = 2`, `q ∤ n`, and `M_q(n) ∣ D_n`. -/
theorem thm_5_5_quad_P_proved (q n : ℕ) (hq : q.Prime) (hodd : q ≠ 2) (heven : Even n)
    (hlo : 2 * q < n) (hhi : n < 3 * q) :
    (q : ℤ) ^ 2 ∣ reducedDelta n ∧
    multiplicity q n.factorial = 2 ∧
    ¬ (q ∣ n) ∧
    (naturalModulus q n : ℤ) ∣ reducedDelta n := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hlt_sq : n < q ^ 2 := by nlinarith
  have hv_nfact : multiplicity q n.factorial = 2 := by
    rw [padicValNat_factorial (Nat.log_lt_of_lt_pow (by omega) hlt_sq)]
    have h1 : Finset.Ico 1 2 = {1} := by decide
    rw [h1, Finset.sum_singleton, pow_one]
    have : 2 * q ≤ n ∧ n < 3 * q := ⟨by omega, hhi⟩
    have hdiv_ge : 2 ≤ n / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by omega)
    have hdiv_lt : n / q < 3 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hndvd_n : ¬ (q ∣ n) := by
    rintro ⟨k, rfl⟩
    have hk_gt : 2 < k := by nlinarith
    have hk_lt : k < 3 := by nlinarith
    omega
  have hv_n : multiplicity q n = 0 := padicValNat.eq_zero_of_not_dvd hndvd_n
  have hnatMod : naturalModulus q n = q ^ 2 := by
    unfold naturalModulus
    rw [hv_nfact, hv_n, add_zero]
  -- Helper: from q^6 ∣ delta n, deduce q^2 ∣ reducedDelta n!
  have hdvd_from_6 : (6 : ℕ∞) ≤ qVal q (delta n) → (q : ℤ) ^ 2 ∣ reducedDelta n := by
    intro h6
    have hdvd6 : (q : ℤ) ^ 6 ∣ delta n := (natCast_le_qVal_iff_dvd hq 6 (delta n)).mp h6
    rw [eq_normal_proved n heven] at hdvd6
    have hv_pred : multiplicity q (n - 1).factorial = 2 := by
      have h1 : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      rw [h1, padicValNat.mul (by omega) (Nat.factorial_ne_zero (n - 1)), hv_n, zero_add] at hv_nfact
      exact hv_nfact
    have hv_prod : multiplicity q (n.factorial * (n - 1).factorial) = 4 := by
      rw [padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero (n - 1)),
        hv_nfact, hv_pred]
    have h4dvd : q ^ 4 ∣ n.factorial * (n - 1).factorial := by
      rw [← hv_prod]; exact crowdsharp_pow_multiplicity_dvd
    rcases h4dvd with ⟨k, hk⟩
    have hndvd_k : ¬ (q ∣ k) := by
      rintro ⟨m, rfl⟩
      have hd5 : q ^ 5 ∣ n.factorial * (n - 1).factorial := ⟨m, by rw [hk]; ring⟩
      have hle := (padicValNat_dvd_iff_le
        (Nat.mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero (n - 1)))).mp hd5
      omega
    rw [hk] at hdvd6
    push_cast at hdvd6
    rcases hdvd6 with ⟨m, hm⟩
    have hq4_ne : ((q : ℤ) ^ 4) ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr hq.ne_zero)
    have hd_k : (q : ℤ) ^ 2 ∣ (k : ℤ) * reducedDelta n := by
      refine ⟨m, ?_⟩
      apply mul_left_cancel₀ hq4_ne
      calc (q : ℤ) ^ 4 * ((k : ℤ) * reducedDelta n)
          = (q : ℤ) ^ 4 * (k : ℤ) * reducedDelta n := by ring
        _ = (q : ℤ) ^ 6 * m := hm
        _ = (q : ℤ) ^ 4 * ((q : ℤ) ^ 2 * m) := by ring
    have hcop : IsCoprime ((q : ℤ) ^ 2) (k : ℤ) := by
      have hcop1 : Nat.Coprime (q ^ 2) k := (hq.coprime_iff_not_dvd.mpr hndvd_k).pow_left 2
      exact_mod_cast hcop1.isCoprime
    exact hcop.dvd_of_dvd_mul_left hd_k
  suffices hq2 : (q : ℤ) ^ 2 ∣ reducedDelta n by
    exact ⟨hq2, hv_nfact, hndvd_n, by rw [hnatMod]; exact_mod_cast hq2⟩
  apply hdvd_from_6
  -- Split into boundary case n = 3q - 1 (already covered by Quadratic!) vs 2q < n ≤ 3q - 3
  by_cases htop : n = 3 * q - 1
  · subst htop
    have h41a : ∀ m p : ℕ, Even m → 2 ≤ m → p.Prime →
        qVal p (delta m) ≥
          (multiplicity p (m - 1).factorial : ℕ∞) +
            (∑ N ∈ Finset.Icc 1 (m - 1), fVal p m N : ℕ∞) := fun m p hm hm2 hp =>
      (thm_4_1_quadratic_of prop_3_5_quad_ind_proved prop_3_6_identity_proved m hm hm2).1 p hp
    exact le_trans (by norm_num : (6 : ℕ∞) ≤ 7) (sec5_three_q_minus_one_of h41a q hq hodd)
  · -- Main case: 2q < n < 3q - 1, so n ≤ 3q - 3 (as n is even and 3q - 2 is odd)
    have hn_le : n ≤ 3 * q - 3 := by
      rcases heven with ⟨a, ha⟩
      rcases hq.odd_of_ne_two hodd with ⟨r, hr⟩
      omega
    have hq5 : 5 ≤ q := by
      rcases hq.odd_of_ne_two hodd with ⟨r, hr⟩
      omega
    have hn2 : 2 ≤ n := by omega
    -- Use Proposition 3.6: delta n = ± (n-1)! * j(J_{n-1} + I_{n-1})
    have hv_pred : multiplicity q (n - 1).factorial = 2 := by
      have h1 : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      rw [h1, padicValNat.mul (by omega) (Nat.factorial_ne_zero (n - 1)), hv_n, zero_add] at hv_nfact
      exact hv_nfact
    rw [prop_3_6_identity_proved n heven hn2, mul_assoc, qVal_neg_one_pow_mul hq, qVal_mul hq,
      qVal_natCast (Nat.factorial_ne_zero (n - 1)), hv_pred]
    suffices h4 : (4 : ℕ∞) ≤
        qVal q (circuitEval (allOnesMatrix (Fin (n - 1)) +
          (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℕ)) n) by
      calc (6 : ℕ∞) = (2 : ℕ∞) + (4 : ℕ∞) := by norm_num
        _ ≤ (2 : ℕ∞) + qVal q (circuitEval _ n) := add_le_add (le_refl _) h4
    -- Let H = ofMatrix (J_{n-1} + I_{n-1}) on Fin (n - 1), split into S (first 2q vertices) and T (rest)
    let M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℕ :=
      allOnesMatrix (Fin (n - 1)) + (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℕ)
    let H := ofMatrix M
    have hM_eq : adjMatrix H = M := adjMatrix_ofMatrix M
    have hregH : IsRegular H n := by
      rw [isRegular_iff_adjMatrix, hM_eq]
      constructor
      · intro v; simp [M, allOnesMatrix, Matrix.one_apply, Finset.sum_add_distrib]; omega
      · intro u; simp [M, allOnesMatrix, Matrix.one_apply, Finset.sum_add_distrib]; omega
    let S : Finset (Fin (n - 1)) := Finset.univ.filter fun i : Fin (n - 1) => i.val < 2 * q
    have hcardS : S.card = 2 * q := by
      have hbi : S.card = Fintype.card (Fin (2 * q)) := by
        refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (2 * q))) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (2 * q) → ℕ) h)
        · intro j _
          exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      rw [hbi, Fintype.card_fin]
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have ht_lt_q : (Finset.univ.filter fun i : Fin (n - 1) => ¬ (i ∈ S)).card < q := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n - 1))))
        (p := fun i => i ∈ S)
      have h2 : (Finset.univ.filter fun i : Fin (n - 1) => i ∈ S) = S := by ext i; simp
      rw [h2, hcardS, Finset.card_univ, Fintype.card_fin] at h1
      omega
    -- Apply Lemma 5.1 to H and S at -n
    have hsplit := lem_5_1_quad_split_proved H n hregH S hS_ne
    have heval := congrArg (Polynomial.eval (-(n : ℤ))) hsplit.1
    rw [circuitPoly_eval_eq_circuitEval H n, hM_eq, crowdsharp_polynomial_eval_sum] at heval
    rw [heval]
    -- Embed G = Equiv.Perm { v // v ∈ S } into StabAut H S (fixing T pointwise!)
    let G := Equiv.Perm { v : Fin (n - 1) // v ∈ S }
    let extPerm (σ : G) : Equiv.Perm (Fin (n - 1)) :=
      { toFun := fun v => if hv : v ∈ S then (σ ⟨v, hv⟩).1 else v
        invFun := fun v => if hv : v ∈ S then (σ.symm ⟨v, hv⟩).1 else v
        left_inv := fun v => by
          by_cases hv : v ∈ S
          · simp only [hv, ↓reduceDIte, (σ ⟨v, hv⟩).2, Subtype.coe_eta]
            exact congrArg Subtype.val (σ.symm_apply_apply ⟨v, hv⟩)
          · simp [hv]
        right_inv := fun v => by
          by_cases hv : v ∈ S
          · simp only [hv, ↓reduceDIte, (σ.symm ⟨v, hv⟩).2, Subtype.coe_eta]
            exact congrArg Subtype.val (σ.apply_symm_apply ⟨v, hv⟩)
          · simp [hv] }
    have hext_M : ∀ (σ : G) (u v : Fin (n - 1)), M (extPerm σ u) (extPerm σ v) = M u v := by
      intro σ u v
      simp only [M, Matrix.add_apply, allOnesMatrix, Matrix.of_apply, Matrix.one_apply]
      congr 1
      by_cases h : u = v
      · subst h; simp
      · have hne : extPerm σ u ≠ extPerm σ v := fun heq => h ((extPerm σ).injective heq)
        simp [h, hne]
    have harc_ext : ∀ (a b : H.Arc), a.1 = b.1 → a.2.1 = b.2.1 → a.2.2.val = b.2.2.val → a = b := by
      rintro ⟨u₁, v₁, k₁⟩ ⟨u₂, v₂, k₂⟩ rfl rfl hk
      exact congrArg (fun k => (⟨u₁, v₁, k⟩ : H.Arc)) (Fin.ext hk)
    have hcast_val : ∀ {a b : ℕ} (h : a = b) (k : Fin a), (h ▸ k).val = k.val := by
      rintro _ _ rfl _; rfl
    let toAut (σ : G) : MultidigraphAut H :=
      { vPerm := extPerm σ
        aPerm :=
          { toFun := fun a => ⟨extPerm σ a.1, extPerm σ a.2.1,
              (hext_M σ a.1 a.2.1).symm ▸ a.2.2⟩
            invFun := fun a => ⟨(extPerm σ).symm a.1, (extPerm σ).symm a.2.1,
              (by
                have := hext_M σ ((extPerm σ).symm a.1) ((extPerm σ).symm a.2.1)
                simpa using this) ▸ a.2.2⟩
            left_inv := fun ⟨u, v, k⟩ => harc_ext _ _
              ((extPerm σ).symm_apply_apply u) ((extPerm σ).symm_apply_apply v)
              (by dsimp only; rw [hcast_val, hcast_val])
            right_inv := fun ⟨u, v, k⟩ => harc_ext _ _
              ((extPerm σ).apply_symm_apply u) ((extPerm σ).apply_symm_apply v)
              (by dsimp only; rw [hcast_val, hcast_val]) }
        map_tail := fun _ => rfl
        map_head := fun _ => rfl }
    have htoAut_S : ∀ (σ : G) (v : Fin (n - 1)), v ∈ S ↔ (toAut σ).vPerm v ∈ S := by
      intro σ v
      change v ∈ S ↔ extPerm σ v ∈ S
      by_cases hv : v ∈ S
      · simp [extPerm, hv, (σ ⟨v, hv⟩).2]
      · simp [extPerm, hv]
    let toStab : G →* StabAut H S :=
      { toFun := fun σ => ⟨toAut σ, htoAut_S σ⟩
        map_one' := by
          have hext1 : ∀ v, extPerm 1 v = v := fun v => by
            by_cases hv : v ∈ S
            · simp only [extPerm, Equiv.coe_fn_mk, hv, ↓reduceDIte]; rfl
            · simp [extPerm, hv]
          apply Subtype.ext; apply MultidigraphAut.ext
          · apply Equiv.ext; exact hext1
          · apply Equiv.ext; rintro ⟨u, v, k⟩
            exact harc_ext _ _ (hext1 u) (hext1 v)
              (by change ((hext_M 1 u v).symm ▸ k).val = k.val; exact hcast_val _ _)
        map_mul' := fun σ₁ σ₂ => by
          have hextm : ∀ v, extPerm (σ₁ * σ₂) v = extPerm σ₁ (extPerm σ₂ v) := fun v => by
            by_cases hv : v ∈ S
            · simp only [extPerm, Equiv.coe_fn_mk, hv, ↓reduceDIte, (σ₂ ⟨v, hv⟩).2,
                Subtype.coe_eta]; rfl
            · simp [extPerm, hv]
          apply Subtype.ext; apply MultidigraphAut.ext
          · apply Equiv.ext; exact hextm
          · apply Equiv.ext; rintro ⟨u, v, k⟩
            exact harc_ext _ _ (hextm u) (hextm v)
              (by
                change ((hext_M (σ₁ * σ₂) u v).symm ▸ k).val =
                  ((hext_M σ₁ (extPerm σ₂ u) (extPerm σ₂ v)).symm ▸
                    (hext_M σ₂ u v).symm ▸ k).val
                rw [hcast_val, hcast_val, hcast_val]) }
    -- Action of G on PartialTransition H S via toStab
    letI : MulAction G (PartialTransition H S) := MulAction.compHom (PartialTransition H S) toStab
    let term (πT : PartialTransition H S) : ℤ :=
      (Polynomial.X ^ cycInsideT H S πT * circuitPoly (splitDigraph H S πT)).eval (-(n : ℤ))
    have hinv : ∀ σ : G, ∀ πT : PartialTransition H S, term (σ • πT) = term πT := by
      intro σ πT
      have hrem := rem_5_2_aut_proved H S (toAut σ) (htoAut_S σ) πT
      change (Polynomial.X ^ cycInsideT H S (autActPartial (toAut σ) (htoAut_S σ) πT) *
        circuitPoly (splitDigraph H S (autActPartial (toAut σ) (htoAut_S σ) πT))).eval (-(n : ℤ)) =
        (Polynomial.X ^ cycInsideT H S πT * circuitPoly (splitDigraph H S πT)).eval (-(n : ℤ))
      rw [hrem.1, hrem.2.1]
    let _ : Fintype (Quotient (MulAction.orbitRel G (PartialTransition H S))) := Fintype.ofFinite _
    rw [sum_eq_sum_orbits term hinv]
    refine le_qVal_sum hq Finset.univ _ (4 : ℕ∞) fun ω _ => ?_
    set πT := Quotient.out ω
    let _ : Fintype (MulAction.orbit G πT) := Fintype.ofFinite _
    have hsplit_πT := hsplit.2 πT
    have hreg_S : IsRegular (splitDigraph H S πT) n := hsplit_πT.1
    have hpos_S : ∀ u v : { v : Fin (n - 1) // v ∈ S }, 1 ≤ adjMatrix (splitDigraph H S πT) u v := by
      rcases hsplit_πT.2 with ⟨R, hMR, _, _⟩
      intro u v; rw [hMR, hM_eq]
      change 1 ≤ (allOnesMatrix (Fin (n - 1)) u.1 v.1 + (1 : Matrix _ _ ℕ) u.1 v.1) + R u v
      have : allOnesMatrix (Fin (n - 1)) u.1 v.1 = 1 := rfl
      omega
    have hcard_S_ty : Fintype.card { v : Fin (n - 1) // v ∈ S } = 2 * q := by
      rw [Fintype.card_coe, hcardS]
    have hterm_val : qVal q (term πT) ≥ qVal q (circuitEval (adjMatrix (splitDigraph H S πT)) n) := by
      dsimp only [term]
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        circuitPoly_eval_eq_circuitEval, qVal_mul hq]
      exact le_add_self
    set orbCard := (Finset.univ.filter fun x : PartialTransition H S =>
      Quotient.mk (MulAction.orbitRel G (PartialTransition H S)) x = ω).card
    by_cases hqdvd : q ∣ orbCard
    · -- Case 1: q divides the orbit size!
      have horb_pos : 0 < orbCard := by
        rw [show orbCard = Fintype.card (MulAction.orbit G πT) from card_orbit_fiber_eq ω]
        exact Fintype.card_pos_iff.mpr ⟨⟨πT, ⟨1, one_smul G πT⟩⟩⟩
      have hv_orb : 1 ≤ multiplicity q orbCard :=
        one_le_padicValNat_of_dvd (Nat.ne_of_gt horb_pos) hqdvd
      have h3 := lem_5_3_three_proved (splitDigraph H S πT) q n hq hlo hreg_S (by omega) hpos_S
      rw [qVal_mul hq, qVal_natCast (Nat.ne_of_gt horb_pos)]
      calc (4 : ℕ∞) = (1 : ℕ∞) + (3 : ℕ∞) := by norm_num
        _ ≤ (multiplicity q orbCard : ℕ∞) + qVal q (term πT) :=
            add_le_add (by exact_mod_cast hv_orb) (le_trans h3 hterm_val)
    · -- Case 2: q ∤ orbCard, so Stab_G(πT) contains a Sylow q-subgroup of G, hence a q-cycle on S₁ fixing S₀!
      have horb_pos : 0 < orbCard := by
        rw [show orbCard = Fintype.card (MulAction.orbit G πT) from card_orbit_fiber_eq ω]
        exact Fintype.card_pos_iff.mpr ⟨⟨πT, ⟨1, one_smul G πT⟩⟩⟩
      have horb_eq : orbCard * Nat.card (MulAction.stabilizer G πT) = Nat.card G := by
        rw [show orbCard = Fintype.card (MulAction.orbit G πT) from card_orbit_fiber_eq ω,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G πT
      have hcardG : Nat.card G = (2 * q).factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, hcard_S_ty]
      have hv_G : multiplicity q (Nat.card G) = 2 := by
        rw [hcardG]
        have hlt2q : 2 * q < q ^ 2 := by nlinarith
        rw [padicValNat_factorial (Nat.log_lt_of_lt_pow (by omega) hlt2q)]
        have h1 : Finset.Ico 1 2 = {1} := by decide
        rw [h1, Finset.sum_singleton, pow_one, Nat.mul_div_cancel _ hq.pos]
      have hq2_dvd_stab : q ^ 2 ∣ Nat.card (MulAction.stabilizer G πT) := by
        have hq2_G : q ^ 2 ∣ Nat.card G := by rw [← hv_G]; exact crowdsharp_pow_multiplicity_dvd
        rw [← horb_eq] at hq2_G
        exact ((hq.coprime_iff_not_dvd.mpr hqdvd).pow_left 2).dvd_of_dvd_mul_left hq2_G
      -- Take a Sylow q-subgroup Q of Stab_G(πT), push it to G, and compare with our concrete P₀ = ⟨c₀, c₁⟩!
      let eS : Fin (2 * q) ≃ { v : Fin (n - 1) // v ∈ S } :=
        (Fintype.equivFinOfCardEq hcard_S_ty).symm
      let c0 : G := Equiv.permCongrHom eS (halfCycle q 0)
      let c1 : G := Equiv.permCongrHom eS (halfCycle q 1)
      let P0 : Subgroup G := Subgroup.closure {c0, c1}
      have hc0_q : c0 ^ q = 1 := by
        dsimp only [c0]; rw [← map_pow, halfCycle_pow_q, map_one]
      have hc1_q : c1 ^ q = 1 := by
        dsimp only [c1]; rw [← map_pow, halfCycle_pow_q, map_one]
      have hcomm : c0 * c1 = c1 * c0 := by
        dsimp only [c0, c1]; rw [← map_mul, ← map_mul, halfCycle_comm]
      have hcard_P0 : Nat.card P0 = q ^ 2 := by
        -- Explicit bijection Fin q × Fin q ≃ P0 via (a, b) ↦ c0^a * c1^b
        let f : ZMod q × ZMod q → P0 := fun p =>
          ⟨c0 ^ p.1.val * c1 ^ p.2.val,
            Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
              (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)⟩
        have hf_inj : Function.Injective f := by
          intro p₁ p₂ heq
          have hval : c0 ^ p₁.1.val * c1 ^ p₁.2.val = c0 ^ p₂.1.val * c1 ^ p₂.2.val :=
            congrArg Subtype.val heq
          have hval' : halfCycle q 0 ^ p₁.1.val * halfCycle q 1 ^ p₁.2.val =
              halfCycle q 0 ^ p₂.1.val * halfCycle q 1 ^ p₂.2.val := by
            have hhom : Equiv.permCongrHom eS (halfCycle q 0 ^ p₁.1.val * halfCycle q 1 ^ p₁.2.val) =
                Equiv.permCongrHom eS (halfCycle q 0 ^ p₂.1.val * halfCycle q 1 ^ p₂.2.val) := by
              simpa only [map_mul, map_pow] using hval
            exact (Equiv.permCongr eS).injective hhom
          have h0_eq := congrArg (fun σ : Equiv.Perm (Fin (2 * q)) => σ ⟨0, by omega⟩) hval'
          have h1_eq := congrArg (fun σ : Equiv.Perm (Fin (2 * q)) => σ ⟨q, by omega⟩) hval'
          have hv1 : p₁.1.val = p₂.1.val := by
            simp only [Equiv.Perm.mul_apply, halfCycle_pow_apply, Fin.val_zero, Fin.val_one] at h0_eq
            have hdiv0 : (0 : ℕ) / q = 0 := Nat.zero_div q
            have hne01 : (0 : ℕ) / q ≠ 1 := by omega
            simp only [hdiv0, Nat.zero_ne_one, ↓reduceIte, zero_mul, Nat.zero_mod, zero_add] at h0_eq
            have hmod : p₁.1.val % q = p₂.1.val % q := congrArg Fin.val h0_eq
            rwa [Nat.mod_eq_of_lt p₁.1.val_lt, Nat.mod_eq_of_lt p₂.1.val_lt] at hmod
          have hv2 : p₁.2.val = p₂.2.val := by
            simp only [Equiv.Perm.mul_apply, halfCycle_pow_apply, Fin.val_zero, Fin.val_one] at h1_eq
            have hdivq : q / q = 1 := Nat.div_self hq.pos
            have hmodq : q % q = 0 := Nat.mod_self q
            have hdiv_res : ∀ k : ℕ, (1 * q + k % q) / q ≠ 0 := fun k => by
              rw [one_mul, Nat.add_comm, Nat.add_div_right _ hq.pos,
                Nat.div_eq_of_lt (Nat.mod_lt k hq.pos)]; omega
            simp only [hdivq, hmodq, zero_add, ↓reduceIte, hdiv_res] at h1_eq
            have hmod := congrArg Fin.val h1_eq
            dsimp only at hmod
            rw [Nat.mod_eq_of_lt p₁.2.val_lt, Nat.mod_eq_of_lt p₂.2.val_lt] at hmod
            omega
          exact Prod.ext (ZMod.val_injective q hv1) (ZMod.val_injective q hv2)
        have hsub_le : Subgroup.closure {c0, c1} ≤
            { carrier := { x : G | ∃ a b : ℕ, x = c0 ^ a * c1 ^ b }
              mul_mem' := by
                rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
                refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
                have hcomm_pow : c1 ^ b₁ * c0 ^ a₂ = c0 ^ a₂ * c1 ^ b₁ :=
                  (Commute.pow_left (Commute.pow_right hcomm.symm a₂) b₁)
                rw [pow_add, pow_add, mul_assoc, ← mul_assoc (c1 ^ b₁), hcomm_pow, mul_assoc,
                  ← mul_assoc]
              one_mem' := ⟨0, 0, by simp⟩
              inv_mem' := by
                rintro _ ⟨a, b, rfl⟩
                refine ⟨(q - a % q) % q, (q - b % q) % q, ?_⟩
                have hinv0 : (c0 ^ a)⁻¹ = c0 ^ ((q - a % q) % q) := by
                  have h1 : c0 ^ a = c0 ^ (a % q) := by
                    conv_lhs => rw [← Nat.div_add_mod a q, pow_add, pow_mul, hc0_q, one_pow, one_mul]
                  rw [h1, inv_eq_iff_mul_eq_one, ← pow_add]
                  have hdvd : q ∣ a % q + (q - a % q) % q := by
                    by_cases ha0 : a % q = 0
                    · rw [ha0, Nat.sub_zero, Nat.mod_self, add_zero]; exact dvd_zero q
                    · rw [Nat.mod_eq_of_lt (show q - a % q < q by have := Nat.mod_lt a hq.pos; omega),
                        Nat.add_sub_cancel' (le_of_lt (Nat.mod_lt a hq.pos))]
                  rcases hdvd with ⟨t, ht⟩
                  rw [ht, pow_mul, hc0_q, one_pow]
                have hinv1 : (c1 ^ b)⁻¹ = c1 ^ ((q - b % q) % q) := by
                  have h1 : c1 ^ b = c1 ^ (b % q) := by
                    conv_lhs => rw [← Nat.div_add_mod b q, pow_add, pow_mul, hc1_q, one_pow, one_mul]
                  rw [h1, inv_eq_iff_mul_eq_one, ← pow_add]
                  have hdvd : q ∣ b % q + (q - b % q) % q := by
                    by_cases hb0 : b % q = 0
                    · rw [hb0, Nat.sub_zero, Nat.mod_self, add_zero]; exact dvd_zero q
                    · rw [Nat.mod_eq_of_lt (show q - b % q < q by have := Nat.mod_lt b hq.pos; omega),
                        Nat.add_sub_cancel' (le_of_lt (Nat.mod_lt b hq.pos))]
                  rcases hdvd with ⟨t, ht⟩
                  rw [ht, pow_mul, hc1_q, one_pow]
                rw [mul_inv_rev, hinv0, hinv1]
                exact (Commute.pow_left (Commute.pow_right hcomm.symm _) _) } := by
          rw [Subgroup.closure_le]
          intro x hx
          rcases hx with rfl | rfl
          · exact ⟨1, 0, by simp⟩
          · exact ⟨0, 1, by simp⟩
        have hf_surj : Function.Surjective f := by
          rintro ⟨x, hx⟩
          rcases hsub_le hx with ⟨a, b, rfl⟩
          refine ⟨((a : ZMod q), (b : ZMod q)), Subtype.ext ?_⟩
          change c0 ^ (a : ZMod q).val * c1 ^ (b : ZMod q).val = c0 ^ a * c1 ^ b
          rw [ZMod.val_natCast, ZMod.val_natCast]
          have h1 : c0 ^ a = c0 ^ (a % q) := by
            conv_lhs => rw [← Nat.div_add_mod a q, pow_add, pow_mul, hc0_q, one_pow, one_mul]
          have h2 : c1 ^ b = c1 ^ (b % q) := by
            conv_lhs => rw [← Nat.div_add_mod b q, pow_add, pow_mul, hc1_q, one_pow, one_mul]
          rw [h1, h2]
        rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩),
          Fintype.card_prod, ZMod.card, sq]
      -- Both P0 and a Sylow q-subgroup Q of Stab_G(πT) have order q^2 = q^(v_q |G|), hence are Sylow q-subgroups of G!
      have hP0_isP : IsPGroup q P0 := by
        rw [IsPGroup.iff_card]; exact ⟨2, hcard_P0⟩
      obtain ⟨Q_stab⟩ : Nonempty (Sylow q (MulAction.stabilizer G πT)) := inferInstance
      let Q : Subgroup G := Q_stab.toSubgroup.map (MulAction.stabilizer G πT).subtype
      have hQ_sub : Q ≤ MulAction.stabilizer G πT := by
        rintro x ⟨y, _, rfl⟩; exact y.2
      have hQ_card : Nat.card Q = q ^ 2 := by
        have hcard_Qstab : Nat.card Q_stab = q ^ (Nat.factorization (Nat.card (MulAction.stabilizer G πT)) q) :=
          Q_stab.card_eq_multiplicity
        have hfac_ge : 2 ≤ Nat.factorization (Nat.card (MulAction.stabilizer G πT)) q := by
          rw [Nat.factorization_def _ hq]
          exact (padicValNat_dvd_iff_le (Nat.card_pos.ne')).mp hq2_dvd_stab
        have hfac_le : Nat.factorization (Nat.card (MulAction.stabilizer G πT)) q ≤ 2 := by
          have hdvd_G : Nat.card (MulAction.stabilizer G πT) ∣ Nat.card G :=
            Subgroup.card_subgroup_dvd_card _
          have hle := (padicValNat_dvd_iff_le (p := q) (Nat.card_pos.ne')).mp
            (dvd_trans (crowdsharp_pow_multiplicity_dvd (p := q)) hdvd_G)
          rw [Nat.factorization_def _ hq]; omega
        have hfac_eq : Nat.factorization (Nat.card (MulAction.stabilizer G πT)) q = 2 := by omega
        have hmap_card : Nat.card Q = Nat.card Q_stab := by
          refine (Nat.card_congr (Equiv.ofBijective
            (fun y : Q_stab => (⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ : Q))
            ⟨fun y₁ y₂ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : Q → G) h)),
             fun ⟨_, ⟨y, hy, rfl⟩⟩ => ⟨⟨y, hy⟩, rfl⟩⟩)).symm
        rw [hmap_card, hcard_Qstab, hfac_eq]
      have hQ_isP : IsPGroup q Q := by rw [IsPGroup.iff_card]; exact ⟨2, hQ_card⟩
      -- Lift P0 and Q to Sylow q G and apply Sylow conjugacy!
      have hP0_max : ∀ K : Subgroup G, IsPGroup q K → P0 ≤ K → K = P0 := by
        intro K hK hle
        rcases IsPGroup.iff_card.mp hK with ⟨r, hr⟩
        have hr_le : r ≤ 2 := by
          have hdvd : q ^ r ∣ Nat.card G := hr ▸ Subgroup.card_subgroup_dvd_card K
          have := (padicValNat_dvd_iff_le (Nat.card_pos.ne')).mp hdvd
          omega
        have hr_ge : 2 ≤ r := by
          have hdvd : q ^ 2 ∣ q ^ r := hcard_P0 ▸ hr ▸ Subgroup.card_dvd_of_le hle
          exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hdvd
        have hcard_eq : Nat.card P0 = Nat.card K := by rw [hcard_P0, hr, show r = 2 by omega]
        exact (Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_eq.symm)).symm
      have hQ_max : ∀ K : Subgroup G, IsPGroup q K → Q ≤ K → K = Q := by
        intro K hK hle
        rcases IsPGroup.iff_card.mp hK with ⟨r, hr⟩
        have hr_le : r ≤ 2 := by
          have hdvd : q ^ r ∣ Nat.card G := hr ▸ Subgroup.card_subgroup_dvd_card K
          have := (padicValNat_dvd_iff_le (Nat.card_pos.ne')).mp hdvd
          omega
        have hr_ge : 2 ≤ r := by
          have hdvd : q ^ 2 ∣ q ^ r := hQ_card ▸ hr ▸ Subgroup.card_dvd_of_le hle
          exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hdvd
        have hcard_eq : Nat.card Q = Nat.card K := by rw [hQ_card, hr, show r = 2 by omega]
        exact (Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_eq.symm)).symm
      let SP0 : Sylow q G := ⟨P0, hP0_isP, fun {K} hK hle => (hP0_max K hK hle).le⟩
      let SQ : Sylow q G := ⟨Q, hQ_isP, fun {K} hK hle => (hQ_max K hK hle).le⟩
      obtain ⟨hconj, hhconj⟩ := MulAction.exists_smul_eq G SP0 SQ
      -- Let σ = hconj * c1 * hconj⁻¹ ∈ Q ≤ Stab_G(πT)!
      let σ : G := hconj * c1 * hconj⁻¹
      have hσ_mem_Q : σ ∈ Q := by
        have hc1_mem : c1 ∈ SP0 := Subgroup.subset_closure (by simp)
        change σ ∈ SQ.toSubgroup
        rw [← hhconj]
        exact ⟨c1, hc1_mem, rfl⟩
      have hσ_stab : σ • πT = πT := hQ_sub hσ_mem_Q
      -- Induce automorphism gS of splitDigraph H S πT from toAut σ!
      let gS : MultidigraphAut (splitDigraph H S πT) :=
        inducedAutSplit (toAut σ) (htoAut_S σ) πT hσ_stab
      have hσ_pow_q : σ ^ q = 1 := by
        dsimp only [σ]
        rw [conj_pow, hc1_q, mul_one, mul_inv_cancel]
      have htoAut_pow_q : (toAut σ) ^ q = 1 := by
        have : toStab (σ ^ q) = 1 := by rw [hσ_pow_q, map_one]
        rw [map_pow] at this
        have h1 : ((toStab σ) ^ q).1 = (1 : MultidigraphAut H) := congrArg Subtype.val this
        exact h1
      have hgS_pow_q : gS ^ q = 1 := inducedAutSplit_pow_eq_one _ _ _ _ htoAut_pow_q
      have hgS_vPerm : ∀ u : { v : Fin (n - 1) // v ∈ S }, gS.vPerm u = σ u := by
        intro u; apply Subtype.ext
        change extPerm σ u.1 = (σ u).1
        simp [extPerm, u.2]
      -- Partition { v // v ∈ S } into S₀ = image of {0..q-1} and S₁ = image of {q..2q-1} under hconj ∘ eS!
      let eP : Fin (2 * q) ≃ { v : Fin (n - 1) // v ∈ S } := eS.trans hconj
      let S₀ : Finset { v : Fin (n - 1) // v ∈ S } :=
        (Finset.univ.filter fun i : Fin (2 * q) => i.val < q).image eP
      let S₁ : Finset { v : Fin (n - 1) // v ∈ S } :=
        (Finset.univ.filter fun i : Fin (2 * q) => q ≤ i.val).image eP
      have hdisj_S : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]
        intro u hu0 hu1
        rcases Finset.mem_image.mp hu0 with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hu1 with ⟨j, hj, hij⟩
        have := eP.injective hij
        subst this
        have h1' := (Finset.mem_filter.mp hi).2
        have h2' := (Finset.mem_filter.mp hj).2
        omega
      have hcov_S : S₀ ∪ S₁ = Finset.univ := by
        ext u
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, S₀, S₁, Finset.mem_image,
          Finset.mem_filter, true_and]
        by_cases h : (eP.symm u).val < q
        · exact Or.inl ⟨eP.symm u, h, eP.apply_symm_apply u⟩
        · exact Or.inr ⟨eP.symm u, by omega, eP.apply_symm_apply u⟩
      have hcard_S₀ : S₀.card = q := by
        rw [Finset.card_image_of_injective _ eP.injective]
        have hbi : (Finset.univ.filter fun i : Fin (2 * q) => i.val < q).card =
            Fintype.card (Fin q) := by
          refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin q)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) h)
          · intro j _
            exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
        rw [hbi, Fintype.card_fin]
      have hcard_S₁ : S₁.card = q := by
        rw [Finset.card_image_of_injective _ eP.injective]
        have hbi : (Finset.univ.filter fun i : Fin (2 * q) => q ≤ i.val).card =
            Fintype.card (Fin q) := by
          refine Finset.card_bij (fun i hi => (⟨i.val - q, by
              have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩ : Fin q)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ h
            have h1' := (Finset.mem_filter.mp hi₁).2
            have h2' := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg (Fin.val : Fin q → ℕ) h
            dsimp at hv; exact Fin.ext (by omega)
          · intro j _
            exact ⟨⟨j.val + q, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (by simp)⟩
        rw [hbi, Fintype.card_fin]
      have hgS_act : ∀ i : Fin (2 * q), gS.vPerm (eP i) = eP (halfCycle q 1 i) := by
        intro i
        rw [hgS_vPerm]
        change hconj (eS.permCongr (halfCycle q 1) (hconj.symm (hconj (eS i)))) =
          hconj (eS (halfCycle q 1 i))
        rw [hconj.symm_apply_apply, Equiv.permCongr_apply, eS.symm_apply_apply]
      have hgS_pow_act : ∀ (k : ℕ) (i : Fin (2 * q)),
          (gS.vPerm ^ k) (eP i) = eP ((halfCycle q 1 ^ k) i) := by
        intro k i
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hgS_act]
      have hgS_fix : ∀ a ∈ S₀, gS.vPerm a = a := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
        rw [hgS_act]
        have hlt : i.val < q := (Finset.mem_filter.mp hi).2
        have hdiv : i.val / q ≠ 1 := by rw [Nat.div_eq_of_lt hlt]; norm_num
        simp [halfCycle, hdiv]
      have hgS_trans : ∀ b₁ ∈ S₁, ∀ b₂ ∈ S₁, ∃ k : ℕ, (gS.vPerm ^ k) b₁ = b₂ := by
        intro b₁ hb₁ b₂ hb₂
        rcases Finset.mem_image.mp hb₁ with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hb₂ with ⟨i₂, hi₂, rfl⟩
        have h1' : q ≤ i₁.val := (Finset.mem_filter.mp hi₁).2
        have h2' : q ≤ i₂.val := (Finset.mem_filter.mp hi₂).2
        refine ⟨(i₂.val % q + q - i₁.val % q) % q, ?_⟩
        rw [hgS_pow_act]
        congr 1
        rw [halfCycle_pow_apply]
        have hdiv1 : i₁.val / q = 1 := by
          have hlt1 : i₁.val / q < 2 := Nat.div_lt_of_lt_mul (by linarith [i₁.isLt])
          have hge1 : 1 ≤ i₁.val / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by omega)
          omega
        simp only [hdiv1, Fin.val_one, ↓reduceIte]
        apply Fin.ext; dsimp only
        have hmod_eq : (i₁.val % q + (i₂.val % q + q - i₁.val % q) % q) % q = i₂.val % q := by
          have hm1 : i₁.val % q < q := Nat.mod_lt _ hq.pos
          have hm2 : i₂.val % q < q := Nat.mod_lt _ hq.pos
          rw [Nat.add_mod_mod]
          have : i₁.val % q + (i₂.val % q + q - i₁.val % q) = i₂.val % q + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm2]
        rw [hmod_eq]
        have hdiv2 : i₂.val / q = 1 := by
          have hlt2 : i₂.val / q < 2 := Nat.div_lt_of_lt_mul (by linarith [i₂.isLt])
          have hge2 : 1 ≤ i₂.val / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by omega)
          omega
        have hdm := Nat.div_add_mod i₂.val q
        rw [hdiv2, mul_one] at hdm
        omega
      have hgS_ne_one : gS ≠ 1 := by
        intro heq
        have h1' := hgS_act ⟨q, by omega⟩
        rw [heq] at h1'
        have h2' := eP.injective h1'.symm
        have hdivq : q / q = 1 := Nat.div_self hq.pos
        have hmodq : q % q = 0 := Nat.mod_self q
        have hv := congrArg Fin.val h2'
        simp [halfCycle, hdivq, hmodq, Nat.mod_eq_of_lt hq.one_lt] at hv
      have hord_gS : orderOf gS = q := by
        have hdvd : orderOf gS ∣ q := orderOf_dvd_of_pow_eq_one hgS_pow_q
        rcases hq.eq_one_or_self_of_dvd _ hdvd with h1' | hq'
        · exact absurd (orderOf_eq_one_iff.mp h1') hgS_ne_one
        · exact hq'
      -- Show adjMatrix (splitDigraph H S πT) a b = 1 for all a ∈ S₀, b ∈ S₁!
      have hadj_one : ∀ a ∈ S₀, ∀ b ∈ S₁, adjMatrix (splitDigraph H S πT) a b = 1 := by
        rcases hsplit_πT.2 with ⟨R, hMR, hrowR, _⟩
        -- Automorphism gS preserves adjMatrix (splitDigraph H S πT)!
        have hadj_inv : ∀ (u v : { v : Fin (n - 1) // v ∈ S }),
            adjMatrix (splitDigraph H S πT) (gS.vPerm u) (gS.vPerm v) =
            adjMatrix (splitDigraph H S πT) u v := by
          intro u v
          change (Finset.univ.filter fun e => (splitDigraph H S πT).tail e = gS.vPerm u ∧
              (splitDigraph H S πT).head e = gS.vPerm v).card =
            (Finset.univ.filter fun e => (splitDigraph H S πT).tail e = u ∧
              (splitDigraph H S πT).head e = v).card
          refine Finset.card_bij (fun e _ => gS.aPerm.symm e) ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            constructor
            · apply gS.vPerm.injective; rw [← gS.map_tail, gS.aPerm.apply_symm_apply, he.1]
            · apply gS.vPerm.injective; rw [← gS.map_head, gS.aPerm.apply_symm_apply, he.2]
          · intro e₁ _ e₂ _ h; exact gS.aPerm.symm.injective h
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            refine ⟨gS.aPerm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
              gS.aPerm.symm_apply_apply e⟩
            · rw [gS.map_tail, he.1]
            · rw [gS.map_head, he.2]
        have hadj_inv_pow : ∀ (k : ℕ) (u v : { v : Fin (n - 1) // v ∈ S }),
            adjMatrix (splitDigraph H S πT) ((gS.vPerm ^ k) u) ((gS.vPerm ^ k) v) =
            adjMatrix (splitDigraph H S πT) u v := by
          intro k u v
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hadj_inv, ih]
        intro a ha b hb
        have hM_ab : ∀ b' ∈ S₁, adjMatrix (splitDigraph H S πT) a b' = 1 + R a b' := by
          intro b' hb'
          have hne : a.1 ≠ b'.1 := fun h =>
            Finset.disjoint_left.mp hdisj_S ha (Subtype.ext h ▸ hb')
          rw [hMR, hM_eq]
          change (allOnesMatrix (Fin (n - 1)) a.1 b'.1 + (1 : Matrix _ _ ℕ) a.1 b'.1) + R a b' = _
          simp [allOnesMatrix, Matrix.one_apply, hne]
        have hR_const : ∀ b' ∈ S₁, R a b' = R a b := by
          intro b' hb'
          obtain ⟨k, hk⟩ := hgS_trans b hb b' hb'
          have hfix_k : (gS.vPerm ^ k) a = a := by
            clear hk
            induction k with
            | zero => rfl
            | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hgS_fix a ha]
          have h1' := hadj_inv_pow k a b
          rw [hfix_k, hk, hM_ab b' hb', hM_ab b hb] at h1'
          omega
        have hrow_lt : ∑ v : { v : Fin (n - 1) // v ∈ S }, R a v < q := by
          rw [hrowR a]
          have hcard_ex : (Finset.univ.filter fun e : H.Arc => H.tail e = a.1 ∧ H.head e ∉ S).card =
              (Finset.univ.filter fun i : Fin (n - 1) => ¬ (i ∈ S)).card := by
            refine Finset.card_bij (fun e _ => H.head e) ?_ ?_ ?_
            · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩
            · intro e₁ he₁ e₂ he₂ hhead
              have h1' := (Finset.mem_filter.mp he₁).2
              have h2' := (Finset.mem_filter.mp he₂).2
              rcases e₁ with ⟨u₁, v₁, k₁⟩
              rcases e₂ with ⟨u₂, v₂, k₂⟩
              dsimp [H, ofMatrix] at h1' h2' hhead
              rcases h1' with ⟨rfl, hv1⟩
              rcases h2' with ⟨rfl, hv2⟩
              subst hhead
              have hne : a.1 ≠ v₁ := fun h => hv1 (h ▸ a.2)
              have hM1 : M a.1 v₁ = 1 := by simp [M, allOnesMatrix, Matrix.one_apply, hne]
              have hk : k₁ = k₂ := Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega)
              rw [hk]
            · intro i hi
              have hi_out : i ∉ S := (Finset.mem_filter.mp hi).2
              have hne : a.1 ≠ i := fun h => hi_out (h ▸ a.2)
              have hM1 : M a.1 i = 1 := by simp [M, allOnesMatrix, Matrix.one_apply, hne]
              exact ⟨⟨a.1, i, ⟨0, by omega⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hi_out⟩, rfl⟩
          rw [hcard_ex]; exact ht_lt_q
        have hqR_lt : q * R a b < q := by
          calc q * R a b = ∑ _b' ∈ S₁, R a b := by rw [Finset.sum_const, hcard_S₁, smul_eq_mul]
            _ = ∑ b' ∈ S₁, R a b' := Finset.sum_congr rfl fun b' hb' => (hR_const b' hb').symm
            _ ≤ ∑ v : { v : Fin (n - 1) // v ∈ S }, R a v :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₁) (fun _ _ _ => Nat.zero_le _)
            _ < q := hrow_lt
        have hRab0 : R a b = 0 := by nlinarith
        rw [hM_ab b hb, hRab0]
      -- Apply Lemma 5.4 to splitDigraph H S πT!
      have h4_S := lem_5_4_quad_S_proved (splitDigraph H S πT) q n hq hodd hlo hreg_S S₀ S₁
        hdisj_S hcov_S hcard_S₀ hcard_S₁ hpos_S hadj_one gS hord_gS hgS_fix hgS_trans
      rw [qVal_mul hq]
      calc (4 : ℕ∞) ≤ qVal q (circuitEval (adjMatrix (splitDigraph H S πT)) n) := h4_S
        _ ≤ qVal q (term πT) := hterm_val
        _ ≤ qVal q (orbCard : ℤ) + qVal q (term πT) := le_add_self

end AlonTarsi.Proofs

/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/









/-!
# Möbius Reduction, Signs, and Complete Maps for `q = n / 2`

This file proves Lemmas 6.2–6.5 of Section 6 from Lean's standard axioms alone:
* `lem_6_2_mobius`: P. Hall's Möbius reduction for any finite `q`-group acting on a finite set
  with invariant sign.
* `lem_6_3_orbred`: Rank-at-most-3 stabilizer bound and Möbius congruence for `Δ_{2q}` mod `q^6`.
* `lem_6_4_signs`: Row/column orbit sign constancy, block-permutation signs, parity of
  translations, Zolotarev's lemma, and normalizer/transposition invariance of `S(H)`.
* `lem_6_5_complete`: `τ_q = q t_q`, `t_q ≡ -1 (mod q)`, and `δ`-scaling invariance of `τ_q`.
-/

namespace AlonTarsi.Proofs

open AlonTarsi
open scoped BigOperators

/-! ### Basic Latin Square Sign & Isotopy Helpers -/

lemma delta_eq_sum_squareSign (n : ℕ) :
    delta n = ∑ L : LatinSquare n, (squareSign L : ℤ) := by
  classical
  unfold delta evenCount oddCount
  have hpart :
      (Finset.univ : Finset (LatinSquare n)) =
        Finset.univ.filter (fun L : LatinSquare n => squareSign L = 1) ∪
        Finset.univ.filter (fun L : LatinSquare n => squareSign L = -1) := by
    ext L
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact Int.units_eq_one_or (squareSign L)
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun L : LatinSquare n => squareSign L = 1))
        (Finset.univ.filter (fun L : LatinSquare n => squareSign L = -1)) := by
    rw [Finset.disjoint_filter]
    intro L _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  conv_rhs => rw [hpart, Finset.sum_union hdisj]
  have h1 :
      ∑ L ∈ Finset.univ.filter (fun L : LatinSquare n => squareSign L = 1), (squareSign L : ℤ) =
        ((Finset.univ.filter (fun L : LatinSquare n => squareSign L = 1)).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun L hL => by rw [(Finset.mem_filter.mp hL).2])]
    simp
  have h2 :
      ∑ L ∈ Finset.univ.filter (fun L : LatinSquare n => squareSign L = -1), (squareSign L : ℤ) =
        -((Finset.univ.filter (fun L : LatinSquare n => squareSign L = -1)).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun L hL => by rw [(Finset.mem_filter.mp hL).2])]
    simp
  rw [h1, h2]
  ring

lemma rowPerm_isotopyAct {n : ℕ} (σ : Isotopy n) (L : LatinSquare n) (r : Fin n) :
    rowPerm (σ • L) r = σ.2.2 * rowPerm L (σ.1.symm r) * σ.2.1⁻¹ := by
  ext c
  rfl

lemma colPerm_isotopyAct {n : ℕ} (σ : Isotopy n) (L : LatinSquare n) (c : Fin n) :
    colPerm (σ • L) c = σ.2.2 * colPerm L (σ.2.1.symm c) * σ.1⁻¹ := by
  ext r
  rfl

lemma rowSign_isotopyAct {n : ℕ} (σ : Isotopy n) (L : LatinSquare n) :
    rowSign (σ • L) = rowSign L * (Equiv.Perm.sign σ.2.1 * Equiv.Perm.sign σ.2.2) ^ n := by
  unfold rowSign
  have h1 : ∀ r : Fin n, Equiv.Perm.sign (rowPerm (σ • L) r) =
      Equiv.Perm.sign (rowPerm L (σ.1.symm r)) *
        (Equiv.Perm.sign σ.2.1 * Equiv.Perm.sign σ.2.2) := by
    intro r
    rw [rowPerm_isotopyAct, map_mul, map_mul, map_inv, Int.units_inv_eq_self]
    ac_rfl
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact Equiv.prod_comp σ.1.symm (fun r => Equiv.Perm.sign (rowPerm L r))

lemma colSign_isotopyAct {n : ℕ} (σ : Isotopy n) (L : LatinSquare n) :
    colSign (σ • L) = colSign L * (Equiv.Perm.sign σ.1 * Equiv.Perm.sign σ.2.2) ^ n := by
  unfold colSign
  have h1 : ∀ c : Fin n, Equiv.Perm.sign (colPerm (σ • L) c) =
      Equiv.Perm.sign (colPerm L (σ.2.1.symm c)) *
        (Equiv.Perm.sign σ.1 * Equiv.Perm.sign σ.2.2) := by
    intro c
    rw [colPerm_isotopyAct, map_mul, map_mul, map_inv, Int.units_inv_eq_self]
    ac_rfl
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact Equiv.prod_comp σ.2.1.symm (fun c => Equiv.Perm.sign (colPerm L c))

lemma squareSign_isotopyAct_even {n : ℕ} (heven : Even n) (σ : Isotopy n) (L : LatinSquare n) :
    squareSign (σ • L) = squareSign L := by
  unfold squareSign
  rw [rowSign_isotopyAct, colSign_isotopyAct]
  rcases heven with ⟨k, rfl⟩
  have hsq : ∀ u : ℤˣ, u ^ (k + k) = 1 := by
    intro u
    rw [← two_mul, pow_mul]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [hsq, hsq, mul_one, mul_one]

lemma squareSign_transposeSquare {n : ℕ} (L : LatinSquare n) :
    squareSign (transposeSquare L) = squareSign L := by
  unfold squareSign rowSign colSign transposeSquare
  have hrow : ∀ r, rowPerm (transposeSquare L) r = colPerm L r := fun _ => by ext _; rfl
  have hcol : ∀ c, colPerm (transposeSquare L) c = rowPerm L c := fun _ => by ext _; rfl
  change (∏ r, Equiv.Perm.sign (rowPerm (transposeSquare L) r)) *
      (∏ c, Equiv.Perm.sign (colPerm (transposeSquare L) c)) = _
  simp_rw [hrow, hcol]
  exact mul_comm _ _

/-! ### Lemma 6.2: Möbius Reduction for Finite `q`-Groups -/

section Mobius

open scoped Classical

/-- An elementary abelian `q`-subgroup of a group has a commutative group structure. -/
@[instance_reducible]
private def commGroupOfElemAbelian {G : Type*} [Group G] {q : ℕ} {U : Subgroup G}
    (hU : IsElemAbelian q U) : CommGroup U :=
  { (inferInstance : Group U) with
    mul_comm := fun a b => Subtype.ext (hU.1 a.1 a.2 b.1 b.2) }

/-- `Additive U` carries a `ZMod q`-vector space structure when `U` is elementary abelian of
exponent dividing `q` (with `q` prime). -/
@[instance_reducible]
private def zmodModuleOfElemAbelian {G : Type*} [Group G] {q : ℕ} [Fact q.Prime]
    {U : Subgroup G} (hU : IsElemAbelian q U) :
    @Module (ZMod q) (Additive U) _
      (@Additive.addCommGroup U (commGroupOfElemAbelian hU)).toAddCommMonoid := by
  letI : CommGroup U := commGroupOfElemAbelian hU
  have hq0 : ∀ x : Additive U, q • x = 0 := by
    intro x
    change Additive.ofMul ((Additive.toMul x) ^ q) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (hU.2 (Additive.toMul x).1 (Additive.toMul x).2)
  have hmod : ∀ (n : ℕ) (x : Additive U), (n % q) • x = n • x := by
    intro n x
    have hdiv := Nat.div_add_mod n q
    conv_rhs =>
      rw [← hdiv, add_nsmul, mul_comm q (n / q), mul_nsmul, hq0, zero_add]
  refine
    { smul := fun c x => c.val • x
      one_smul := fun x => by
        change (1 : ZMod q).val • x = x
        rw [ZMod.val_one, one_nsmul]
      mul_smul := fun a b x => by
        change (a * b).val • x = a.val • (b.val • x)
        rw [ZMod.val_mul, hmod, mul_comm a.val b.val, mul_nsmul]
      smul_zero := fun a => nsmul_zero a.val
      smul_add := fun a x y => nsmul_add x y a.val
      add_smul := fun a b x => by
        change (a + b).val • x = a.val • x + b.val • x
        rw [ZMod.val_add, hmod, add_nsmul]
      zero_smul := fun x => by
        change (0 : ZMod q).val • x = 0
        rw [ZMod.val_zero, zero_nsmul] }

/-- Order of an elementary abelian `q`-subgroup `U` equals `q ^ r` where `r = elemRank q U`. -/
lemma card_eq_pow_elemRank_of_elemAbelian {G : Type*} [Group G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {U : Subgroup G} (hU : IsElemAbelian q U) :
    Nat.card U = q ^ elemRank q U := by
  have : Fact q.Prime := ⟨hq⟩
  let _ : CommGroup U := commGroupOfElemAbelian hU
  let _ : Module (ZMod q) (Additive U) := zmodModuleOfElemAbelian hU
  have : Finite (Additive U) := inferInstanceAs (Finite U)
  let _ : Fintype (Additive U) := Fintype.ofFinite _
  have : Module.Finite (ZMod q) (Additive U) := Module.Finite.of_finite
  have hcard : Nat.card (Additive U) = q ^ Module.finrank (ZMod q) (Additive U) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod q) (V := Additive U),
      ZMod.card]
  rw [Nat.card_congr Additive.toMul] at hcard
  have hlog : elemRank q U = Module.finrank (ZMod q) (Additive U) := by
    unfold elemRank
    rw [hcard, Nat.log_pow hq.one_lt]
  rw [hlog, hcard]

/-- For an elementary abelian `q`-subgroup `U` containing a subgroup `C` of order `q`, the fiber
`{H ≤ U | H ⊔ C = U}` has Möbius weight sum `0`. -/
private lemma fiber_mobius_sum_eq_zero {G : Type*} [Group G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {U C : Subgroup G}
    (hU : IsElemAbelian q U) (hCU : C ≤ U) (hCcard : Nat.card C = q) :
    ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H => H ≤ U ∧ H ⊔ C = U),
      (-1 : ℤ) ^ elemRank q H * (q : ℤ) ^ (elemRank q H).choose 2 = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  let _ : CommGroup U := commGroupOfElemAbelian hU
  let _ : Module (ZMod q) (Additive U) := zmodModuleOfElemAbelian hU
  have : Finite (Additive U) := inferInstanceAs (Finite U)
  let _ : Fintype (Additive U) := Fintype.ofFinite _
  have : Module.Finite (ZMod q) (Additive U) := Module.Finite.of_finite
  -- Bijection between subgroups `H ≤ U` and `ZMod q`-submodules of `Additive U`.
  let toSubmod : { H : Subgroup G // H ≤ U } → Submodule (ZMod q) (Additive U) := fun H =>
    { carrier := { x : Additive U | (Additive.toMul x).1 ∈ H.1 }
      add_mem' := fun ha hb => H.1.mul_mem ha hb
      zero_mem' := H.1.one_mem
      smul_mem' := fun c x hx => by
        show (Additive.toMul (c.val • x)).1 ∈ H.1
        have hpow : (Additive.toMul (c.val • x)).1 = (Additive.toMul x).1 ^ c.val := rfl
        rw [hpow]
        exact H.1.pow_mem hx c.val }
  let ofSubmod : Submodule (ZMod q) (Additive U) → { H : Subgroup G // H ≤ U } := fun M =>
    ⟨{ carrier := { g : G | ∃ h : g ∈ U, Additive.ofMul (⟨g, h⟩ : U) ∈ M }
       mul_mem' := fun ⟨ha, hma⟩ ⟨hb, hmb⟩ => ⟨U.mul_mem ha hb, M.add_mem hma hmb⟩
       one_mem' := ⟨U.one_mem, M.zero_mem⟩
       inv_mem' := fun ⟨ha, hma⟩ => ⟨U.inv_mem ha, M.neg_mem hma⟩ },
     fun _ ⟨h, _⟩ => h⟩
  have hleft : Function.LeftInverse ofSubmod toSubmod := by
    intro H
    apply Subtype.ext
    ext g
    constructor
    · rintro ⟨_, hg⟩; exact hg
    · intro hg; exact ⟨H.2 hg, hg⟩
  have hright : Function.RightInverse ofSubmod toSubmod := by
    intro M
    ext x
    constructor
    · rintro ⟨_, hx⟩; exact hx
    · intro hx; exact ⟨(Additive.toMul x).2, hx⟩
  -- Monotonicity and sup preservation
  have hmono : ∀ H₁ H₂ : { H : Subgroup G // H ≤ U }, H₁.1 ≤ H₂.1 ↔ toSubmod H₁ ≤ toSubmod H₂ := by
    intro H₁ H₂
    constructor
    · intro h x hx; exact h hx
    · intro h g hg; exact h (x := Additive.ofMul ⟨g, H₁.2 hg⟩) hg
  have hsup : ∀ H₁ H₂ : { H : Subgroup G // H ≤ U },
      toSubmod ⟨H₁.1 ⊔ H₂.1, sup_le H₁.2 H₂.2⟩ = toSubmod H₁ ⊔ toSubmod H₂ := by
    intro H₁ H₂
    apply le_antisymm
    · have h1 : H₁.1 ≤ (ofSubmod (toSubmod H₁ ⊔ toSubmod H₂)).1 := by
        rw [hmono, hright]; exact le_sup_left
      have h2 : H₂.1 ≤ (ofSubmod (toSubmod H₁ ⊔ toSubmod H₂)).1 := by
        rw [hmono, hright]; exact le_sup_right
      have h12 : H₁.1 ⊔ H₂.1 ≤ (ofSubmod (toSubmod H₁ ⊔ toSubmod H₂)).1 := sup_le h1 h2
      have := (hmono ⟨H₁.1 ⊔ H₂.1, sup_le H₁.2 H₂.2⟩ (ofSubmod (toSubmod H₁ ⊔ toSubmod H₂))).mp h12
      rwa [hright] at this
    · refine sup_le ?_ ?_
      · exact (hmono H₁ ⟨H₁.1 ⊔ H₂.1, sup_le H₁.2 H₂.2⟩).mp le_sup_left
      · exact (hmono H₂ ⟨H₁.1 ⊔ H₂.1, sup_le H₁.2 H₂.2⟩).mp le_sup_right
  have htop : toSubmod ⟨U, le_rfl⟩ = ⊤ := by
    ext x
    simp [toSubmod]
  -- Card of `H` equals card of `toSubmod H`
  have hcard_eq : ∀ H : { H : Subgroup G // H ≤ U }, Nat.card H.1 = Nat.card (toSubmod H) := by
    intro H
    refine Nat.card_congr
      { toFun := fun g => ⟨Additive.ofMul ⟨g.1, H.2 g.2⟩, g.2⟩
        invFun := fun x => ⟨(Additive.toMul x.1).1, x.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  -- Dimensions of `U` and `LC = toSubmod ⟨C, hCU⟩`
  let LC : Submodule (ZMod q) (Additive U) := toSubmod ⟨C, hCU⟩
  have hLC_card : Nat.card LC = q := by
    rw [← hcard_eq ⟨C, hCU⟩, hCcard]
  have hLC_rank : Module.finrank (ZMod q) LC = 1 := by
    let _ : Fintype LC := Fintype.ofFinite _
    have hc : Nat.card LC = q ^ Module.finrank (ZMod q) LC := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod q) (V := LC), ZMod.card]
    rw [hLC_card] at hc
    have hlog := congrArg (Nat.log q) hc
    rw [Nat.log_pow hq.one_lt] at hlog
    have hlog1 : Nat.log q q = 1 := by
      simpa using Nat.log_pow hq.one_lt 1
    rw [hlog1] at hlog
    exact hlog.symm
  let r := Module.finrank (ZMod q) (Additive U)
  have hr_pos : 1 ≤ r := by
    rw [← hLC_rank]
    exact Submodule.finrank_le LC
  have hU_rank : elemRank q U = r := by
    unfold elemRank
    have hc : Nat.card (Additive U) = q ^ r := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod q) (V := Additive U),
        ZMod.card]
    rw [Nat.card_congr Additive.toMul] at hc
    rw [hc, Nat.log_pow hq.one_lt]
  -- Pick a complement `W` of `LC` in `Additive U`
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl LC
  -- Split fiber into `{U}` and complements `{H ≤ U | H ⊔ C = U ∧ H ≠ U}`
  let F := (Finset.univ : Finset (Subgroup G)).filter (fun H => H ≤ U ∧ H ⊔ C = U)
  have hU_mem : U ∈ F := by
    simp [F, sup_eq_left.mpr hCU]
  rw [← Finset.add_sum_erase _ _ hU_mem]
  -- Every `H ∈ F.erase U` corresponds to a complement `M` of `LC` in `Additive U`
  have hcompl_iff : ∀ H : { H : Subgroup G // H ≤ U },
      (H.1 ⊔ C = U ∧ H.1 ≠ U) ↔ IsCompl (toSubmod H) LC := by
    intro H
    constructor
    · rintro ⟨hsupH, hne⟩
      have hsupM : toSubmod H ⊔ LC = ⊤ := by
        rw [← hsup H ⟨C, hCU⟩]
        have heq : (⟨H.1 ⊔ C, sup_le H.2 hCU⟩ : { K : Subgroup G // K ≤ U }) = ⟨U, le_rfl⟩ :=
          Subtype.ext hsupH
        rw [heq, htop]
      have hneM : toSubmod H ≠ ⊤ := by
        intro h
        apply hne
        have := congrArg ofSubmod (h.trans htop.symm)
        rw [hleft, hleft] at this
        exact congrArg Subtype.val this
      refine ⟨?_, by rw [codisjoint_iff]; exact hsupM⟩
      rw [disjoint_iff]
      by_contra hbot
      have hle : toSubmod H ⊓ LC ≤ LC := inf_le_right
      have hfin_pos : 0 < Module.finrank (ZMod q) ↥(toSubmod H ⊓ LC) := by
        rw [Module.finrank_pos_iff]
        rw [nontrivial_iff]
        obtain ⟨x, hxmem, hx0⟩ : ∃ x ∈ toSubmod H ⊓ LC, x ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hbot
          rw [eq_bot_iff]
          exact fun x hx => hall x hx
        exact ⟨⟨x, hxmem⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩
      have hfin_le : Module.finrank (ZMod q) ↥(toSubmod H ⊓ LC) ≤ Module.finrank (ZMod q) LC :=
        Submodule.finrank_mono hle
      have hfin_eq : Module.finrank (ZMod q) ↥(toSubmod H ⊓ LC) = Module.finrank (ZMod q) LC := by
        omega
      have heqLC : toSubmod H ⊓ LC = LC :=
        Submodule.eq_of_le_of_finrank_eq hle hfin_eq
      have hLCle : LC ≤ toSubmod H := inf_eq_right.mp heqLC
      have : toSubmod H = ⊤ := by
        rw [← sup_eq_left.mpr hLCle, hsupM]
      exact hneM this
    · intro hcompl
      have hsupM : toSubmod H ⊔ LC = ⊤ := hcompl.codisjoint.eq_top
      have hsupH : H.1 ⊔ C = U := by
        have := congrArg ofSubmod ((hsup H ⟨C, hCU⟩).trans (hsupM.trans htop.symm))
        rw [hleft, hleft] at this
        exact congrArg Subtype.val this
      have hne : H.1 ≠ U := by
        intro h
        have hHtop : toSubmod H = ⊤ := by
          have : H = ⟨U, le_rfl⟩ := Subtype.ext h
          rw [this, htop]
        have hLCbot : LC = ⊥ := by
          have := hcompl.disjoint.eq_bot
          rw [hHtop, top_inf_eq] at this
          exact this
        have : Module.finrank (ZMod q) LC = 0 := by rw [hLCbot]; exact finrank_bot _ _
        omega
      exact ⟨hsupH, hne⟩
  -- Every `H ∈ F.erase U` has `elemRank q H = r - 1`
  have hrank_compl : ∀ H ∈ F.erase U, elemRank q H = r - 1 := by
    intro H hH
    have hHne : H ≠ U := (Finset.mem_erase.mp hH).1
    have hHmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hH).2).2
    have hcompl : IsCompl (toSubmod ⟨H, hHmem.1⟩) LC := (hcompl_iff ⟨H, hHmem.1⟩).mp ⟨hHmem.2, hHne⟩
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    have hfin : Module.finrank (ZMod q) (toSubmod ⟨H, hHmem.1⟩) = r - 1 := by omega
    let _ : Fintype (toSubmod ⟨H, hHmem.1⟩) := Fintype.ofFinite _
    unfold elemRank
    rw [hcard_eq ⟨H, hHmem.1⟩, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod q), ZMod.card, hfin, Nat.log_pow hq.one_lt]
  -- Count `F.erase U` via bijection with `W →ₗ[ZMod q] LC`
  let graphSubmod : (W →ₗ[ZMod q] LC) → Submodule (ZMod q) (Additive U) := fun f =>
    LinearMap.range (W.subtype + LC.subtype.comp f)
  have hgraph_compl : ∀ f : W →ₗ[ZMod q] LC, IsCompl (graphSubmod f) LC := by
    intro f
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨⟨w, rfl⟩, hxC⟩
      change (w : Additive U) + (f w : Additive U) ∈ LC at hxC
      have hwC : (w : Additive U) ∈ LC := by
        have hsub := LC.sub_mem hxC (f w).2
        simpa using hsub
      have hw0 : (w : Additive U) = 0 := by
        have hmem : (w : Additive U) ∈ LC ⊓ W := ⟨hwC, w.2⟩
        rw [hW.disjoint.eq_bot] at hmem
        exact hmem
      have hw0' : w = 0 := Subtype.ext hw0
      simp [hw0']
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x ∈ LC ⊔ W := by rw [hW.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨c, hc, w, hw, rfl⟩
      have hdecomp : c + w = ((w : Additive U) + (f ⟨w, hw⟩ : Additive U)) +
          (c - (f ⟨w, hw⟩ : Additive U)) := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨⟨w, hw⟩, rfl⟩ (LC.sub_mem hc (f ⟨w, hw⟩).2)
  have hgraph_inj : Function.Injective graphSubmod := by
    intro f₁ f₂ hEq
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have hmem : (w : Additive U) + (f₁ w : Additive U) ∈ graphSubmod f₂ := by
      rw [← hEq]; exact ⟨w, rfl⟩
    rcases hmem with ⟨w', hw'⟩
    change (w' : Additive U) + (f₂ w' : Additive U) = (w : Additive U) + (f₁ w : Additive U) at hw'
    have hdiff : (w' : Additive U) - (w : Additive U) = (f₁ w : Additive U) - (f₂ w' : Additive U) :=
      eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, hw']; abel)
    have hWmem : (w' : Additive U) - (w : Additive U) ∈ LC ⊓ W := by
      refine ⟨?_, W.sub_mem w'.2 w.2⟩
      rw [hdiff]
      exact LC.sub_mem (f₁ w).2 (f₂ w').2
    rw [hW.disjoint.eq_bot] at hWmem
    have hww' : w' = w := Subtype.ext (sub_eq_zero.mp hWmem)
    rw [hww'] at hw'
    have hfeq : (f₁ w : Additive U) = (f₂ w : Additive U) := by
      simpa using hw'.symm
    exact hfeq
  have hgraph_surj : ∀ M : Submodule (ZMod q) (Additive U), IsCompl M LC →
      ∃ f : W →ₗ[ZMod q] LC, graphSubmod f = M := by
    intro M hM
    have hex : ∀ w : W, ∃! c : LC, (w : Additive U) + (c : Additive U) ∈ M := by
      intro w
      have hw : (w : Additive U) ∈ M ⊔ LC := by rw [hM.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp hw with ⟨m, hm, c, hc, hmc⟩
      refine ⟨⟨-c, LC.neg_mem hc⟩, ?_, ?_⟩
      · change (w : Additive U) + -c ∈ M
        rw [← hmc]; simpa using hm
      · intro c' hc'
        have hsub : (c' : Additive U) - (-c) ∈ M ⊓ LC := by
          refine ⟨?_, LC.sub_mem c'.2 (LC.neg_mem hc)⟩
          have h1 : ((w : Additive U) + (c' : Additive U)) - ((w : Additive U) + -c) ∈ M :=
            M.sub_mem hc' (by rw [← hmc]; simpa using hm)
          have h2 : (c' : Additive U) - (-c) =
              ((w : Additive U) + (c' : Additive U)) - ((w : Additive U) + -c) := by abel
          rw [h2]; exact h1
        rw [hM.disjoint.eq_bot] at hsub
        exact Subtype.ext (sub_eq_zero.mp hsub)
    choose f hf huniq using hex
    let flin : W →ₗ[ZMod q] LC :=
      { toFun := f
        map_add' := fun w₁ w₂ => by
          symm
          apply huniq (w₁ + w₂)
          have h1 := M.add_mem (hf w₁) (hf w₂)
          convert h1 using 1
          simp [add_left_comm, add_comm]
        map_smul' := fun a w => by
          symm
          apply huniq (a • w)
          have h1 := M.smul_mem a (hf w)
          convert h1 using 1
          simp [smul_add] }
    refine ⟨flin, le_antisymm ?_ ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact hf w
    · intro m hm
      have hm' : m ∈ LC ⊔ W := by rw [hW.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp hm' with ⟨c, hc, w, hw, rfl⟩
      have hcEq : (⟨c, hc⟩ : LC) = flin ⟨w, hw⟩ := by
        apply huniq ⟨w, hw⟩
        change w + c ∈ M
        rw [add_comm]
        exact hm
      refine ⟨⟨w, hw⟩, ?_⟩
      change w + (flin ⟨w, hw⟩ : Additive U) = c + w
      rw [← hcEq, add_comm]
  have hcard_erase : (F.erase U).card = q ^ (r - 1) := by
    have : Finite (W →ₗ[ZMod q] LC) :=
      Finite.of_injective (fun f : W →ₗ[ZMod q] LC => (f : W → LC)) DFunLike.coe_injective
    let _ : Fintype (W →ₗ[ZMod q] LC) := Fintype.ofFinite _
    have hbij : (F.erase U).card = Fintype.card (W →ₗ[ZMod q] LC) := by
      symm
      refine Finset.card_bij (fun (f : W →ₗ[ZMod q] LC) _ => (ofSubmod (graphSubmod f)).1) ?_ ?_ ?_
      · intro f _
        have hcomp : IsCompl (toSubmod (ofSubmod (graphSubmod f))) LC := by
          rw [hright]; exact hgraph_compl f
        have hpair := (hcompl_iff (ofSubmod (graphSubmod f))).mpr hcomp
        exact Finset.mem_erase.mpr ⟨hpair.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ofSubmod (graphSubmod f)).2, hpair.1⟩⟩
      · intro f₁ _ f₂ _ hEq
        have hsub : ofSubmod (graphSubmod f₁) = ofSubmod (graphSubmod f₂) := Subtype.ext hEq
        have := congrArg toSubmod hsub
        rw [hright, hright] at this
        exact hgraph_inj this
      · intro H hH
        have hHne : H ≠ U := (Finset.mem_erase.mp hH).1
        have hHmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hH).2).2
        have hcomp : IsCompl (toSubmod ⟨H, hHmem.1⟩) LC :=
          (hcompl_iff ⟨H, hHmem.1⟩).mp ⟨hHmem.2, hHne⟩
        rcases hgraph_surj _ hcomp with ⟨f, hf⟩
        refine ⟨f, Finset.mem_univ _, ?_⟩
        rw [hf]
        exact congrArg Subtype.val (hleft ⟨H, hHmem.1⟩)
    rw [hbij]
    have hW_fin : Module.finrank (ZMod q) W = r - 1 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hW
      omega
    have hhom_fin : Module.finrank (ZMod q) (W →ₗ[ZMod q] LC) = r - 1 := by
      rw [Module.finrank_linearMap, hW_fin, hLC_rank, mul_one]
    have hcard_hom := Module.card_eq_pow_finrank (K := ZMod q) (V := W →ₗ[ZMod q] LC)
    rw [ZMod.card, hhom_fin] at hcard_hom
    exact hcard_hom
  -- Evaluate the sum!
  rw [Finset.sum_congr rfl (fun H hH => by rw [hrank_compl H hH])]
  rw [Finset.sum_const, hcard_erase, nsmul_eq_mul, hU_rank]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hr_pos
  rw [hk]
  simp only [Nat.add_sub_cancel]
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hch, pow_add, pow_succ]
  push_cast
  ring

/-- Hall's Möbius sum identity: for any finite `q`-group `K ≤ G`,
`∑_{H ≤ K, elem. ab.} (-1)^{r(H)} q^{C(r(H), 2)} = [K = ⊥]`. -/
private lemma hall_mobius_sum {G : Type*} [Group G] [Fintype G]
    {q : ℕ} (hq : q.Prime) (hp : IsPGroup q G) (K : Subgroup G) :
    ∑ H ∈ (Finset.univ : Finset (Subgroup G)).filter (fun H => H ≤ K ∧ IsElemAbelian q H),
      (-1 : ℤ) ^ elemRank q H * (q : ℤ) ^ (elemRank q H).choose 2 =
      if K = ⊥ then 1 else 0 := by
  split_ifs with hK
  · subst hK
    have hfilt :
        (Finset.univ : Finset (Subgroup G)).filter (fun H => H ≤ ⊥ ∧ IsElemAbelian q H) = {⊥} := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, le_bot_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, ⟨fun a ha b hb => by simp [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb],
          fun a ha => by simp [Subgroup.mem_bot.mp ha]⟩⟩
    rw [hfilt, Finset.sum_singleton]
    have hbot : elemRank q (⊥ : Subgroup G) = 0 := by
      unfold elemRank
      have : Nat.card (⊥ : Subgroup G) = 1 := by simp
      rw [this, Nat.log_one_right]
    simp [hbot]
  · -- `K` is a nontrivial finite `q`-group; pick a central element `c ∈ Z(K)` of order `q`.
    have : Fact q.Prime := ⟨hq⟩
    have hKp : IsPGroup q K := hp.to_subgroup K
    have : Nontrivial K := by
      rw [nontrivial_iff]
      obtain ⟨x, hxK, hx1⟩ : ∃ x ∈ K, x ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hK
        ext x
        exact ⟨fun hx => hall x hx, fun hx => by rw [hx]; exact K.one_mem⟩
      exact ⟨⟨x, hxK⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩
    have : Nontrivial (Subgroup.center K) := hKp.center_nontrivial
    have hZp : IsPGroup q (Subgroup.center K) := hKp.to_subgroup (Subgroup.center K)
    obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center K)
    obtain ⟨m, hm⟩ := hZp z
    have hord_dvd : orderOf z ∣ q ^ m := orderOf_dvd_of_pow_eq_one hm
    obtain ⟨e, _, hord_eq⟩ := (Nat.dvd_prime_pow hq).mp hord_dvd
    have he_pos : 0 < e := by
      by_contra h0
      have he0 : e = 0 := by omega
      subst he0
      rw [pow_zero] at hord_eq
      exact hz1 (orderOf_eq_one_iff.mp hord_eq)
    let c₀ : Subgroup.center K := z ^ (q ^ (e - 1))
    have hc₀_ord : orderOf c₀ = q := by
      dsimp only [c₀]
      rw [orderOf_pow, hord_eq]
      have hgcd : Nat.gcd (q ^ e) (q ^ (e - 1)) = q ^ (e - 1) :=
        Nat.gcd_eq_right (Nat.pow_dvd_pow q (Nat.sub_le e 1))
      rw [hgcd, Nat.pow_div (by omega) hq.pos, Nat.sub_sub_self he_pos, pow_one]
    let c : G := c₀.1.1
    have hcK : c ∈ K := c₀.1.2
    have hc_comm : ∀ g ∈ K, g * c = c * g := by
      intro g hg
      have h := c₀.2.comm ⟨g, hg⟩
      exact (congrArg Subtype.val h).symm
    have hc_ord : orderOf c = q := by
      have h1 : orderOf (c₀.1 : K) = orderOf c₀ := Subgroup.orderOf_coe c₀
      have h2 : orderOf (c₀.1.1 : G) = orderOf (c₀.1 : K) := Subgroup.orderOf_coe c₀.1
      exact h2.trans (h1.trans hc₀_ord)
    let C : Subgroup G := Subgroup.zpowers c
    have hCK : C ≤ K := Subgroup.zpowers_le.mpr hcK
    have hCcard : Nat.card C = q := by
      rw [Nat.card_zpowers, hc_ord]
    -- Group `SK` by `H ↦ H ⊔ C`
    let SK := (Finset.univ : Finset (Subgroup G)).filter (fun H => H ≤ K ∧ IsElemAbelian q H)
    let TK := SK.filter (fun U => C ≤ U)
    have hmaps : ∀ H ∈ SK, H ⊔ C ∈ TK := by
      intro H hH
      have ⟨hHK, hHab⟩ := (Finset.mem_filter.mp hH).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, sup_le hHK hCK, ?_⟩,
        le_sup_right⟩
      have hmem_sup : ∀ x ∈ H ⊔ C, ∃ h ∈ H, ∃ k : ℤ, x = h * c ^ k := by
        have hc_pow : ∀ k : ℤ, ∀ g ∈ K, g * c ^ k = c ^ k * g := fun k g hg =>
          Commute.zpow_right (hc_comm g hg) k
        let S : Subgroup G :=
          { carrier := { x : G | ∃ h ∈ H, ∃ k : ℤ, x = h * c ^ k }
            one_mem' := ⟨1, H.one_mem, 0, by simp⟩
            mul_mem' := by
              rintro _ _ ⟨h₁, hh₁, k₁, rfl⟩ ⟨h₂, hh₂, k₂, rfl⟩
              refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, k₁ + k₂, ?_⟩
              rw [zpow_add, mul_assoc, ← mul_assoc (c ^ k₁), ← hc_pow k₁ h₂ (hHK hh₂),
                mul_assoc, mul_assoc]
            inv_mem' := by
              rintro _ ⟨h, hh, k, rfl⟩
              refine ⟨h⁻¹, H.inv_mem hh, -k, ?_⟩
              rw [mul_inv_rev, ← zpow_neg, hc_pow (-k) h⁻¹ (hHK (H.inv_mem hh))] }
        have hle : H ⊔ C ≤ S := sup_le
          (fun h hh => ⟨h, hh, 0, by simp⟩)
          (fun _ ⟨k, hk⟩ => ⟨1, H.one_mem, k, by simp [← hk]⟩)
        exact fun x hx => hle hx
      constructor
      · intro a ha b hb
        rcases hmem_sup a ha with ⟨h₁, hh₁, k₁, rfl⟩
        rcases hmem_sup b hb with ⟨h₂, hh₂, k₂, rfl⟩
        have hc_pow : ∀ k : ℤ, ∀ g ∈ K, g * c ^ k = c ^ k * g := fun k g hg =>
          Commute.zpow_right (hc_comm g hg) k
        calc (h₁ * c ^ k₁) * (h₂ * c ^ k₂)
            = h₁ * (c ^ k₁ * h₂) * c ^ k₂ := by group
          _ = h₁ * (h₂ * c ^ k₁) * c ^ k₂ := by rw [hc_pow k₁ h₂ (hHK hh₂)]
          _ = (h₁ * h₂) * (c ^ k₁ * c ^ k₂) := by group
          _ = (h₂ * h₁) * (c ^ k₂ * c ^ k₁) := by
              rw [hHab.1 h₁ hh₁ h₂ hh₂, ← zpow_add, add_comm, zpow_add]
          _ = h₂ * (h₁ * c ^ k₂) * c ^ k₁ := by group
          _ = h₂ * (c ^ k₂ * h₁) * c ^ k₁ := by rw [hc_pow k₂ h₁ (hHK hh₁)]
          _ = (h₂ * c ^ k₂) * (h₁ * c ^ k₁) := by group
      · intro a ha
        rcases hmem_sup a ha with ⟨h, hh, k, rfl⟩
        have hcomm : Commute h (c ^ k) := Commute.zpow_right (hc_comm h (hHK hh)) k
        rw [hcomm.mul_pow, hHab.2 h hh, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm,
          zpow_mul, zpow_natCast, ← hc_ord, pow_orderOf_eq_one, one_zpow]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_eq_zero fun U hU => ?_
    have hUmem := Finset.mem_filter.mp hU
    have ⟨hUK, hUab⟩ := (Finset.mem_filter.mp hUmem.1).2
    have hCU : C ≤ U := hUmem.2
    have hfib : SK.filter (fun H => H ⊔ C = U) =
        (Finset.univ : Finset (Subgroup G)).filter (fun H => H ≤ U ∧ H ⊔ C = U) := by
      ext H
      simp only [SK, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, _⟩, hsup⟩
        exact ⟨hsup ▸ le_sup_left, hsup⟩
      · rintro ⟨hHU, hsup⟩
        exact ⟨⟨hHU.trans hUK,
          ⟨fun a ha b hb => hUab.1 a (hHU ha) b (hHU hb),
           fun a ha => hUab.2 a (hHU ha)⟩⟩, hsup⟩
    rw [hfib]
    exact fiber_mobius_sum_eq_zero hq hUab hCU hCcard

end Mobius

/-- **Lemma 6.2**: Möbius reduction for a finite `q`-group acting on a finite set with
invariant sign `ε : X → {±1}`. -/
theorem lem_6_2_mobius {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (q : ℕ) (hq : q.Prime) (hp : IsPGroup q G)
    (ε : X → ℤˣ) (hinv : ∀ g : G, ∀ x : X, ε (g • x) = ε x) :
    (∑ x : X, (ε x : ℤ)) ≡
      -(∑ H ∈ elemAbelianNontrivial (G := G) q,
        (-1 : ℤ) ^ (elemRank q H) * (q : ℤ) ^ ((elemRank q H).choose 2) *
          signedFixSum ε H) [ZMOD (Fintype.card G : ℤ)] := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let w : Subgroup G → ℤ := fun H =>
    (-1 : ℤ) ^ elemRank q H * (q : ℤ) ^ (elemRank q H).choose 2
  have hw_bot : w ⊥ = 1 := by
    dsimp only [w, elemRank]
    have : Nat.card (⊥ : Subgroup G) = 1 := by simp
    rw [this, Nat.log_one_right]
    simp
  -- Double counting `∑_x ε(x) * ∑_{H ≤ Stab(x), elemAb} w(H)`
  have hdouble :
      (∑ x ∈ Finset.univ.filter (fun x : X => MulAction.stabilizer G x = ⊥), (ε x : ℤ)) =
      (∑ x : X, (ε x : ℤ)) +
        ∑ H ∈ elemAbelianNontrivial (G := G) q, w H * signedFixSum ε H := by
    have hL :
        (∑ x ∈ Finset.univ.filter (fun x : X => MulAction.stabilizer G x = ⊥), (ε x : ℤ)) =
        ∑ x : X, (ε x : ℤ) *
          ∑ H ∈ Finset.univ.filter
              (fun H : Subgroup G => H ≤ MulAction.stabilizer G x ∧ IsElemAbelian q H),
            w H := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hhall := hall_mobius_sum hq hp (MulAction.stabilizer G x)
      have hsum_eq :
          (∑ H ∈ Finset.univ.filter
              (fun H : Subgroup G => H ≤ MulAction.stabilizer G x ∧ IsElemAbelian q H), w H) =
          if MulAction.stabilizer G x = ⊥ then 1 else 0 := by
        convert hhall
      rw [hsum_eq]
      split_ifs <;> simp
    rw [hL]
    have hswap :
        (∑ x : X, (ε x : ℤ) *
          ∑ H ∈ Finset.univ.filter
              (fun H : Subgroup G => H ≤ MulAction.stabilizer G x ∧ IsElemAbelian q H),
            w H) =
        ∑ H ∈ Finset.univ.filter (fun H : Subgroup G => IsElemAbelian q H),
          w H * signedFixSum ε H := by
      simp_rw [Finset.mul_sum]
      trans (∑ x : X, ∑ H : Subgroup G,
          if H ≤ MulAction.stabilizer G x ∧ IsElemAbelian q H then (ε x : ℤ) * w H else 0)
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
      rw [Finset.sum_comm]
      trans (∑ H : Subgroup G, if IsElemAbelian q H then w H * signedFixSum ε H else 0)
      · refine Finset.sum_congr rfl fun H _ => ?_
        split_ifs with hHab
        · unfold signedFixSum
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hiff : H ≤ MulAction.stabilizer G x ↔ x ∈ fixSet H := Iff.rfl
          simp only [hHab, and_true, hiff]
          split_ifs <;> ring
        · simp [hHab]
      · exact (Finset.sum_filter _ _).symm
    rw [hswap]
    have hbot_mem :
        (⊥ : Subgroup G) ∈ Finset.univ.filter (fun H : Subgroup G => IsElemAbelian q H) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun a ha b hb => by simp [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb],
         fun a ha => by simp [Subgroup.mem_bot.mp ha]⟩⟩
    rw [← Finset.add_sum_erase _ _ hbot_mem]
    congr 1
    · rw [hw_bot, one_mul]
      simp only [signedFixSum, fixSet, Set.mem_ofPred_eq]
      have hfix_bot : ∀ x : X, ∀ g ∈ (⊥ : Subgroup G), g • x = x := by
        intro x g hg
        rw [Subgroup.mem_bot.mp hg, one_smul]
      simp [hfix_bot]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext H
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        elemAbelianNontrivial]
  -- Show `(Fintype.card G : ℤ)` divides the sum over free points `F = {x | Stab(x) = ⊥}`
  let F : Finset X := Finset.univ.filter (fun x : X => MulAction.stabilizer G x = ⊥)
  have hfree_dvd : (Fintype.card G : ℤ) ∣ ∑ x ∈ F, (ε x : ℤ) := by
    let FreeX := { x : X // MulAction.stabilizer G x = ⊥ }
    have hstab_smul : ∀ (g : G) (x : X),
        MulAction.stabilizer G x = ⊥ → MulAction.stabilizer G (g • x) = ⊥ := by
      intro g x hx
      ext k
      simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
      constructor
      · intro hk
        have h1 : (g⁻¹ * k * g) • x = x := by
          rw [mul_smul, mul_smul, hk, inv_smul_smul]
        have h2 : g⁻¹ * k * g ∈ MulAction.stabilizer G x := h1
        rw [hx, Subgroup.mem_bot] at h2
        calc k = g * (g⁻¹ * k * g) * g⁻¹ := by group
          _ = g * 1 * g⁻¹ := by rw [h2]
          _ = 1 := by group
      · rintro rfl; exact one_smul _ _
    let _ : MulAction G FreeX :=
      { smul := fun g x => ⟨g • x.1, hstab_smul g x.1 x.2⟩
        one_smul := fun x => Subtype.ext (one_smul G x.1)
        mul_smul := fun g₁ g₂ x => Subtype.ext (mul_smul g₁ g₂ x.1) }
    have hsum_eq : (∑ x ∈ F, (ε x : ℤ)) = ∑ x : FreeX, (ε x.1 : ℤ) := by
      rw [Finset.sum_subtype (p := fun x : X => MulAction.stabilizer G x = ⊥) F (fun x => by simp [F])]
    rw [hsum_eq]
    let orbRel := MulAction.orbitRel G FreeX
    have : Fintype (Quotient orbRel) := Fintype.ofFinite _
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Quotient orbRel)))
        (g := Quotient.mk orbRel) (fun _ _ => Finset.mem_univ _)]
    refine Finset.dvd_sum fun o _ => ?_
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep o
    have hconst : ∀ y ∈ Finset.univ.filter (fun y : FreeX => Quotient.mk orbRel y = Quotient.mk orbRel x₀),
        (ε y.1 : ℤ) = (ε x₀.1 : ℤ) := by
      intro y hy
      have hrel : orbRel.r y x₀ := Quotient.exact (Finset.mem_filter.mp hy).2
      rcases hrel with ⟨g, hg⟩
      have hg' : g • x₀.1 = y.1 := congrArg Subtype.val hg
      rw [← hg', hinv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_orb :
        (Finset.univ.filter (fun y : FreeX => Quotient.mk orbRel y = Quotient.mk orbRel x₀)).card =
        Fintype.card G := by
      symm
      refine Finset.card_bij (fun (g : G) _ => g • x₀) ?_ ?_ ?_
      · intro g _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ⟨g, rfl⟩⟩
      · intro g₁ _ g₂ _ hEq
        have hEq' : g₁ • x₀.1 = g₂ • x₀.1 := congrArg Subtype.val hEq
        have h1 : (g₂⁻¹ * g₁) • x₀.1 = x₀.1 := by
          rw [mul_smul, hEq', inv_smul_smul]
        have h2 : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G x₀.1 := h1
        rw [x₀.2, Subgroup.mem_bot] at h2
        calc g₁ = g₂ * (g₂⁻¹ * g₁) := by group
          _ = g₂ * 1 := by rw [h2]
          _ = g₂ := mul_one g₂
      · intro y hy
        have hrel : orbRel.r y x₀ := Quotient.exact (Finset.mem_filter.mp hy).2
        rcases hrel with ⟨g, hg⟩
        exact ⟨g, Finset.mem_univ _, hg⟩
    rw [hcard_orb]
    exact dvd_mul_right _ _
  -- Conclude congruence
  rw [Int.modEq_iff_dvd]
  have hdiff :
      -(∑ H ∈ elemAbelianNontrivial (G := G) q, w H * signedFixSum ε H) - ∑ x : X, (ε x : ℤ) =
        -(∑ x ∈ F, (ε x : ℤ)) := by
    linarith [hdouble]
  change (Fintype.card G : ℤ) ∣
    -(∑ H ∈ elemAbelianNontrivial (G := G) q, w H * signedFixSum ε H) - ∑ x : X, (ε x : ℤ)
  rw [hdiff]
  exact dvd_neg.mpr hfree_dvd

/-! ### Sylow `q`-Subgroup `P ≅ F_q^6` Helpers & Lemma 6.3 -/

lemma blockTransPerm_apply {q : ℕ} [NeZero q] (u : Fin 2 → ZMod q) (a : Fin 2) (x : ZMod q) :
    blockTransPerm q u (blockEquiv q (a, x)) = blockEquiv q (a, x + u a) := by
  simp [blockTransPerm]

lemma blockTransPerm_injective (q : ℕ) [NeZero q] :
    Function.Injective (blockTransPerm q) := by
  intro u v h
  ext a
  have h0 := congrArg (fun σ => σ (blockEquiv q (a, 0))) h
  rw [blockTransPerm_apply, blockTransPerm_apply] at h0
  have h1 := (blockEquiv q).injective h0
  simpa using congrArg Prod.snd h1

lemma sylowHom_injective (q : ℕ) [NeZero q] :
    Function.Injective (sylowHom q) := by
  intro g₁ g₂ h
  have h1 : (sylowHom q g₁).1 = (sylowHom q g₂).1 := congrArg Prod.fst h
  have h2 : (sylowHom q g₁).2.1 = (sylowHom q g₂).2.1 := congrArg (fun p => p.2.1) h
  have h3 : (sylowHom q g₁).2.2 = (sylowHom q g₂).2.2 := congrArg (fun p => p.2.2) h
  have e1 := blockTransPerm_injective q h1
  have e2 := blockTransPerm_injective q h2
  have e3 := blockTransPerm_injective q h3
  apply Multiplicative.toAdd.injective
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- Group isomorphism `Multiplicative (SylowVec q) ≃* sylowP q`. -/
noncomputable def sylowMulEquiv (q : ℕ) [NeZero q] :
    Multiplicative (SylowVec q) ≃* sylowP q :=
  MulEquiv.ofBijective (sylowHom q).rangeRestrict
    ⟨fun _ _ h => sylowHom_injective q (congrArg Subtype.val h),
     fun ⟨_, ⟨v, hv⟩⟩ => ⟨v, Subtype.ext hv⟩⟩

lemma natCard_sylowP (q : ℕ) [NeZero q] : Nat.card (sylowP q) = q ^ 6 := by
  rw [← Nat.card_congr (sylowMulEquiv q).toEquiv]
  change Nat.card ((Fin 2 → ZMod q) × (Fin 2 → ZMod q) × (Fin 2 → ZMod q)) = q ^ 6
  rw [Nat.card_eq_fintype_card]
  simp [ZMod.card]
  ring

lemma nsmul_eq_zero_zmod {q : ℕ} [NeZero q] (x : ZMod q) : q • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma isElemAbelian_sylowP_subgroup (q : ℕ) [NeZero q] (H : Subgroup (sylowP q)) :
    IsElemAbelian q H := by
  constructor
  · intro a _ b _
    obtain ⟨va, rfl⟩ := (sylowMulEquiv q).surjective a
    obtain ⟨vb, rfl⟩ := (sylowMulEquiv q).surjective b
    rw [← map_mul, ← map_mul]
    congr 1
    exact mul_comm va vb
  · intro a _
    obtain ⟨va, rfl⟩ := (sylowMulEquiv q).surjective a
    rw [← map_pow, ← map_one (sylowMulEquiv q)]
    congr 1
    change Multiplicative.ofAdd (q • Multiplicative.toAdd va) = Multiplicative.ofAdd 0
    congr 1
    ext i <;> exact nsmul_eq_zero_zmod _

lemma isPGroup_sylowP (q : ℕ) [NeZero q] (hq : q.Prime) : IsPGroup q (sylowP q) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [IsPGroup.iff_card]
  exact ⟨6, natCard_sylowP q⟩

/-- For any Latin square `L` of positive order `n`, the autotopism group `Stab(L)` has order
dividing `n! * n`. -/
lemma card_stabilizer_isotopy_dvd {n : ℕ} (hn : 0 < n) (L : LatinSquare n) :
    Nat.card (MulAction.stabilizer (Isotopy n) L) ∣ n.factorial * n := by
  classical
  let A := MulAction.stabilizer (Isotopy n) L
  let π₁ : A →* Equiv.Perm (Fin n) :=
    { toFun := fun σ => σ.1.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let K := π₁.ker
  let _ : MulAction K (Fin n) :=
    { smul := fun σ c => σ.1.1.2.1 c
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hfree : ∀ (σ : K) (c : Fin n), σ • c = c → σ = 1 := by
    intro σ c hc
    have hrow1 : σ.1.1.1 = 1 := σ.2
    have hfix : σ.1.1 • L = L := σ.1.2
    have hcol_eq : ∀ r : Fin n, σ.1.1.2.2 (L.entry r c) = L.entry r c := by
      intro r
      have h := congrArg (fun M => M.entry r c) hfix
      change σ.1.1.2.2 (L.entry (σ.1.1.1.symm r) (σ.1.1.2.1.symm c)) = L.entry r c at h
      have hcsym : σ.1.1.2.1.symm c = c := by
        apply σ.1.1.2.1.injective
        rw [Equiv.apply_symm_apply]
        exact hc.symm
      rw [hrow1, hcsym] at h
      exact h
    have hsym1 : σ.1.1.2.2 = 1 := by
      apply Equiv.Perm.ext
      intro s
      obtain ⟨r, hr⟩ := (L.col_bijective c).2 s
      rw [← hr]
      exact hcol_eq r
    have hcol1 : σ.1.1.2.1 = 1 := by
      apply Equiv.Perm.ext
      intro c'
      have h := congrArg (fun M => M.entry ⟨0, hn⟩ (σ.1.1.2.1 c')) hfix
      change σ.1.1.2.2 (L.entry (σ.1.1.1.symm ⟨0, hn⟩) (σ.1.1.2.1.symm (σ.1.1.2.1 c'))) =
        L.entry ⟨0, hn⟩ (σ.1.1.2.1 c') at h
      rw [hrow1, hsym1, Equiv.symm_apply_apply] at h
      exact ((L.row_bijective ⟨0, hn⟩).1 h).symm
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext hrow1 (Prod.ext hcol1 hsym1)
  have hKdvd : Nat.card K ∣ n := by
    rw [Nat.card_eq_fintype_card]
    let orbRel := MulAction.orbitRel K (Fin n)
    have : Fintype (Quotient orbRel) := Fintype.ofFinite _
    have hsum : n =
        ∑ o : Quotient orbRel,
          (Finset.univ.filter (fun c : Fin n => Quotient.mk orbRel c = o)).card := by
      trans (Fintype.card (Fin n))
      · exact (Fintype.card_fin n).symm
      · rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
          (f := Quotient.mk orbRel) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    conv_rhs => rw [hsum]
    refine Finset.dvd_sum fun o _ => ?_
    obtain ⟨c₀, rfl⟩ := Quotient.exists_rep o
    have hcard_orb :
        (Finset.univ.filter (fun c : Fin n => Quotient.mk orbRel c = Quotient.mk orbRel c₀)).card =
        Fintype.card K := by
      symm
      refine Finset.card_bij (fun (σ : K) _ => σ • c₀) ?_ ?_ ?_
      · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ⟨σ, rfl⟩⟩
      · intro σ₁ _ σ₂ _ hEq
        have h1 : (σ₂⁻¹ * σ₁) • c₀ = c₀ := by rw [mul_smul, hEq, inv_smul_smul]
        have h2 := hfree _ c₀ h1
        calc σ₁ = σ₂ * (σ₂⁻¹ * σ₁) := by group
          _ = σ₂ := by rw [h2, mul_one]
      · intro c hc
        rcases Quotient.exact (Finset.mem_filter.mp hc).2 with ⟨σ, hσ⟩
        exact ⟨σ, Finset.mem_univ _, hσ⟩
    rw [hcard_orb]
  have hAcard : Nat.card A = Nat.card π₁.range * Nat.card K := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have h2 : Nat.card (A ⧸ K) = Nat.card π₁.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange π₁).toEquiv
    rw [← h2]
    exact h1
  have hRdvd : Nat.card π₁.range ∣ n.factorial := by
    have hd := Subgroup.card_subgroup_dvd_card π₁.range
    rwa [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm,
      Fintype.card_fin] at hd
  rw [hAcard]
  exact mul_dvd_mul hRdvd hKdvd

/-- **Lemma 6.3**: Every subgroup of `P ≅ F_q^6` fixing a Latin square of order `2q` has rank
at most `3`, and `Δ_{2q} ≡ ∑_{r=1} S(H) - q ∑_{r=2} S(H) + q^3 ∑_{r=3} S(H) (mod q^6)`. -/
theorem lem_6_3_orbred (q : ℕ) [NeZero q] (hq : q.Prime) (hodd : q ≠ 2) :
    (∀ H : Subgroup (sylowP q),
      (fixSet (H.map (sylowP q).subtype) : Set (LatinSquare (2 * q))).Nonempty →
        elemRank q H ≤ 3) ∧
    (delta (2 * q) ≡
      (∑ H ∈ sylowSubgroupsOfRank q 1, S_twoq q H) -
      (q : ℤ) * (∑ H ∈ sylowSubgroupsOfRank q 2, S_twoq q H) +
      (q : ℤ) ^ 3 * (∑ H ∈ sylowSubgroupsOfRank q 3, S_twoq q H) [ZMOD (q : ℤ) ^ 6]) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le; omega
  -- Part 1: rank ≤ 3 for any subgroup fixing a Latin square
  have hrank_le : ∀ H : Subgroup (sylowP q),
      (fixSet (H.map (sylowP q).subtype) : Set (LatinSquare (2 * q))).Nonempty →
        elemRank q H ≤ 3 := by
    intro H ⟨L, hL⟩
    have hHcard : Nat.card H = q ^ elemRank q H :=
      card_eq_pow_elemRank_of_elemAbelian hq (isElemAbelian_sylowP_subgroup q H)
    let Hmap := H.map (sylowP q).subtype
    have hHle : Hmap ≤ MulAction.stabilizer (Isotopy (2 * q)) L := by
      intro σ hσ
      exact hL σ hσ
    have hcard_map : Nat.card Hmap = Nat.card H := by
      exact Nat.card_congr (Equiv.ofBijective (fun x : H => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : Hmap))
        ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : Hmap => z.1) h)),
         fun ⟨_, ⟨x, hx, hxe⟩⟩ => ⟨⟨x, hx⟩, Subtype.ext hxe⟩⟩).symm
    have hH_dvd_stab : Nat.card H ∣ Nat.card (MulAction.stabilizer (Isotopy (2 * q)) L) := by
      rw [← hcard_map]
      exact Subgroup.card_dvd_of_le hHle
    have hstab_dvd : Nat.card (MulAction.stabilizer (Isotopy (2 * q)) L) ∣
        (2 * q).factorial * (2 * q) :=
      card_stabilizer_isotopy_dvd (by omega) L
    have hpow_dvd : q ^ elemRank q H ∣ (2 * q).factorial * (2 * q) := by
      rw [← hHcard]
      exact hH_dvd_stab.trans hstab_dvd
    have hval_2q_fact : multiplicity q (2 * q).factorial = 2 := by
      have hlt : Nat.log q (2 * q) < 2 := by
        rw [Nat.log_lt_iff_lt_pow hq.one_lt (by omega)]
        calc 2 * q < q * q := by nlinarith
          _ = q ^ 2 := (sq q).symm
      have hleg := padicValNat_factorial (p := q) (n := 2 * q) (b := 2) hlt
      rw [hleg, Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add]
      simp [Nat.mul_div_cancel _ hq.pos]
    have hval_2q : multiplicity q (2 * q) = 1 := by
      have hcop : ¬ (q ∣ 2) := by
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      rw [padicValNat.mul (by omega) hq.ne_zero, padicValNat.eq_zero_of_not_dvd hcop,
        padicValNat.self hq.one_lt, zero_add]
    have hval_prod : multiplicity q ((2 * q).factorial * (2 * q)) = 3 := by
      rw [padicValNat.mul (Nat.factorial_ne_zero _) (by omega), hval_2q_fact, hval_2q]
    have hle := (padicValNat_dvd_iff_le (p := q) (n := elemRank q H)
      (a := (2 * q).factorial * (2 * q))
      (mul_ne_zero (Nat.factorial_ne_zero _) (by omega))).mp hpow_dvd
    omega
  refine ⟨hrank_le, ?_⟩
  -- Part 2: Apply Lemma 6.2 to `G = sylowP q` acting on `X = LatinSquare (2 * q)`
  let _ : MulAction (sylowP q) (LatinSquare (2 * q)) :=
    { smul := fun g L => g.1 • L
      one_smul := fun L => one_smul _ L
      mul_smul := fun g₁ g₂ L => mul_smul g₁.1 g₂.1 L }
  have hinv : ∀ (g : sylowP q) (L : LatinSquare (2 * q)),
      squareSign (g • L) = squareSign L := fun g L =>
    squareSign_isotopyAct_even ⟨q, by ring⟩ g.1 L
  have hmob := lem_6_2_mobius (G := sylowP q) (X := LatinSquare (2 * q))
    q hq (isPGroup_sylowP q hq) squareSign hinv
  have hPcard : Fintype.card (sylowP q) = q ^ 6 := by
    rw [← Nat.card_eq_fintype_card, natCard_sylowP]
  rw [← delta_eq_sum_squareSign, hPcard] at hmob
  have hfix_eq : ∀ H : Subgroup (sylowP q),
      signedFixSum (G := sylowP q) (squareSign (n := 2 * q)) H = S_twoq q H := by
    intro H
    unfold S_twoq signedFixSum fixSet
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Subgroup.mem_map,
      Subgroup.coe_subtype]
    constructor
    · rintro h _ ⟨g, hg, rfl⟩; exact h g hg
    · intro h g hg; exact h g.1 ⟨g, hg, rfl⟩
  have hrank_pos : ∀ H : Subgroup (sylowP q), H ≠ ⊥ ↔ 1 ≤ elemRank q H := by
    intro H
    have hc := card_eq_pow_elemRank_of_elemAbelian hq (isElemAbelian_sylowP_subgroup q H)
    constructor
    · intro hne
      by_contra h0
      have hr0 : elemRank q H = 0 := by omega
      rw [hr0, pow_zero] at hc
      have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hc).1
      apply hne
      ext x
      simp only [Subgroup.mem_bot]
      exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1),
             fun hx => hx ▸ H.one_mem⟩
    · intro h1 hbot
      subst hbot
      have : elemRank q (⊥ : Subgroup (sylowP q)) = 0 := by
        unfold elemRank; simp
      omega
  have hzero_ge4 : ∀ H : Subgroup (sylowP q), 4 ≤ elemRank q H → S_twoq q H = 0 := by
    intro H h4
    unfold S_twoq signedFixSum
    refine Finset.sum_eq_zero fun L hL => ?_
    have hne : (fixSet (H.map (sylowP q).subtype) : Set (LatinSquare (2 * q))).Nonempty :=
      ⟨L, (Finset.mem_filter.mp hL).2⟩
    have := hrank_le H hne
    omega
  have hsum_split :
      -(∑ H ∈ elemAbelianNontrivial (G := sylowP q) q,
        (-1 : ℤ) ^ elemRank q H * (q : ℤ) ^ (elemRank q H).choose 2 *
          signedFixSum (G := sylowP q) (squareSign (n := 2 * q)) H) =
      (∑ H ∈ sylowSubgroupsOfRank q 1, S_twoq q H) -
      (q : ℤ) * (∑ H ∈ sylowSubgroupsOfRank q 2, S_twoq q H) +
      (q : ℤ) ^ 3 * (∑ H ∈ sylowSubgroupsOfRank q 3, S_twoq q H) := by
    simp_rw [hfix_eq]
    have : Finite (Subgroup (sylowP q)) :=
      Finite.of_injective (fun H : Subgroup (sylowP q) => (H : Set (sylowP q))) SetLike.coe_injective
    let _ : Fintype (Subgroup (sylowP q)) := Fintype.ofFinite _
    have hdisj12 : Disjoint (sylowSubgroupsOfRank q 1) (sylowSubgroupsOfRank q 2) := by
      rw [Finset.disjoint_left]; intro H h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    have hdisj123 : Disjoint (sylowSubgroupsOfRank q 1 ∪ sylowSubgroupsOfRank q 2)
        (sylowSubgroupsOfRank q 3) := by
      rw [Finset.disjoint_left]; intro H h12 h3
      have e3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have e1 := (Finset.mem_filter.mp h1).2; omega
      · have e2 := (Finset.mem_filter.mp h2).2; omega
    have hsub : (sylowSubgroupsOfRank q 1 ∪ sylowSubgroupsOfRank q 2) ∪ sylowSubgroupsOfRank q 3 ⊆
        elemAbelianNontrivial (G := sylowP q) q := by
      intro H hH
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, isElemAbelian_sylowP_subgroup q H⟩
      rw [hrank_pos]
      rcases Finset.mem_union.mp hH with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      · have := (Finset.mem_filter.mp h3).2; omega
    have hrest :
        ∑ H ∈ elemAbelianNontrivial (G := sylowP q) q,
          (-1 : ℤ) ^ elemRank q H * (q : ℤ) ^ (elemRank q H).choose 2 * S_twoq q H =
        ∑ H ∈ (sylowSubgroupsOfRank q 1 ∪ sylowSubgroupsOfRank q 2) ∪ sylowSubgroupsOfRank q 3,
          (-1 : ℤ) ^ elemRank q H * (q : ℤ) ^ (elemRank q H).choose 2 * S_twoq q H := by
      symm
      refine Finset.sum_subset hsub fun H hH hnot => ?_
      have hne : H ≠ ⊥ := (Finset.mem_filter.mp hH).2.1
      have h1 : 1 ≤ elemRank q H := (hrank_pos H).mp hne
      have hne1 : elemRank q H ≠ 1 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      have hne2 : elemRank q H ≠ 2 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      have hne3 : elemRank q H ≠ 3 := fun h => hnot (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [hzero_ge4 H (by omega), mul_zero]
    rw [hrest, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    have s1 :
        ∑ H ∈ sylowSubgroupsOfRank q 1,
          (-1 : ℤ) ^ elemRank q H * (q : ℤ) ^ (elemRank q H).choose 2 * S_twoq q H =
        -(∑ H ∈ sylowSubgroupsOfRank q 1, S_twoq q H) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [(Finset.mem_filter.mp hH).2]
      norm_num
    have s2 :
        ∑ H ∈ sylowSubgroupsOfRank q 2,
          (-1 : ℤ) ^ elemRank q H * (q : ℤ) ^ (elemRank q H).choose 2 * S_twoq q H =
        (q : ℤ) * (∑ H ∈ sylowSubgroupsOfRank q 2, S_twoq q H) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [(Finset.mem_filter.mp hH).2]
      norm_num
    have s3 :
        ∑ H ∈ sylowSubgroupsOfRank q 3,
          (-1 : ℤ) ^ elemRank q H * (q : ℤ) ^ (elemRank q H).choose 2 * S_twoq q H =
        -((q : ℤ) ^ 3 * (∑ H ∈ sylowSubgroupsOfRank q 3, S_twoq q H)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [(Finset.mem_filter.mp hH).2]
      have hch3 : Nat.choose 3 2 = 3 := by decide
      rw [hch3]
      ring
    rw [s1, s2, s3]
    ring
  rw [← hsum_split]
  simpa using hmob

/-! ### Lemma 6.4: Signs, Block Permutations, and Zolotarev's Lemma -/

/-- A translation `x ↦ x + t` on `ZMod q` is an even permutation for odd `q`. -/
lemma sign_addRight_eq_one {q : ℕ} [NeZero q] (hodd : Odd q) (t : ZMod q) :
    Equiv.Perm.sign (Equiv.addRight t) = 1 := by
  have hpow : (Equiv.addRight t) ^ q = 1 := by
    ext x
    have hiter : ∀ k : ℕ, ((Equiv.addRight t) ^ k) x = x + k • t := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, succ_nsmul]
        change (x + k • t) + t = x + (k • t + t)
        rw [add_assoc]
    rw [hiter q, nsmul_eq_zero_zmod, add_zero]
    rfl
  have hs : (Equiv.Perm.sign (Equiv.addRight t)) ^ q = 1 := by
    rw [← map_pow, hpow, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight t)) with h | h
  · exact h
  · rw [h, hodd.neg_one_pow] at hs
    exact absurd hs (by decide)

/-- Block permutation `(b, y) ↦ (ϖ b, φ b y)` on `Fin 2 × ZMod q` has sign
`(if ϖ = 1 then 1 else -1) * sgn(φ 0) * sgn(φ 1)` for odd `q`. -/
lemma sign_blockPerm {q : ℕ} [NeZero q] (hodd : Odd q)
    (ϖ : Equiv.Perm (Fin 2)) (φ : Fin 2 → Equiv.Perm (ZMod q)) :
    Equiv.Perm.sign
      ((blockEquiv q).symm.trans <|
        ({ toFun := fun p => (ϖ p.1, φ p.1 p.2)
           invFun := fun p => (ϖ.symm p.1, (φ (ϖ.symm p.1)).symm p.2)
           left_inv := fun p => by ext <;> simp
           right_inv := fun p => by ext <;> simp } : Equiv.Perm (Fin 2 × ZMod q)).trans
        (blockEquiv q)) =
      (if ϖ = 1 then 1 else -1) * Equiv.Perm.sign (φ 0) * Equiv.Perm.sign (φ 1) := by
  let P : Equiv.Perm (Fin 2 × ZMod q) :=
    { toFun := fun p => (ϖ p.1, φ p.1 p.2)
      invFun := fun p => (ϖ.symm p.1, (φ (ϖ.symm p.1)).symm p.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  have hconj : Equiv.Perm.sign ((blockEquiv q).symm.trans (P.trans (blockEquiv q))) =
      Equiv.Perm.sign P :=
    Equiv.Perm.sign_permCongr (blockEquiv q) P
  rw [hconj]
  let Pswap : Equiv.Perm (Fin 2 × ZMod q) := Equiv.prodCongr ϖ (Equiv.refl (ZMod q))
  let P0 : Equiv.Perm (Fin 2 × ZMod q) :=
    { toFun := fun p => (p.1, if p.1 = 0 then φ 0 p.2 else p.2)
      invFun := fun p => (p.1, if p.1 = 0 then (φ 0).symm p.2 else p.2)
      left_inv := fun p => Prod.ext rfl (by dsimp; split_ifs <;> simp)
      right_inv := fun p => Prod.ext rfl (by dsimp; split_ifs <;> simp) }
  let P1 : Equiv.Perm (Fin 2 × ZMod q) :=
    { toFun := fun p => (p.1, if p.1 = 1 then φ 1 p.2 else p.2)
      invFun := fun p => (p.1, if p.1 = 1 then (φ 1).symm p.2 else p.2)
      left_inv := fun p => Prod.ext rfl (by dsimp; split_ifs <;> simp)
      right_inv := fun p => Prod.ext rfl (by dsimp; split_ifs <;> simp) }
  have hfac : P = Pswap * (P0 * P1) := by
    ext ⟨b, y⟩
    · simp [P, Pswap, P0, P1]
    · fin_cases b <;> simp [P, Pswap, P0, P1]
  rw [hfac, map_mul, map_mul]
  have hP0 : Equiv.Perm.sign P0 = Equiv.Perm.sign (φ 0) := by
    let e : ZMod q ⊕ ZMod q ≃ Fin 2 × ZMod q :=
      { toFun := Sum.elim (fun y => (0, y)) (fun y => (1, y))
        invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
        left_inv := fun x => by cases x <;> simp
        right_inv := fun ⟨b, y⟩ => by fin_cases b <;> simp }
    have hcongr : e.permCongr (Equiv.Perm.sumCongr (φ 0) 1) = P0 := by
      ext ⟨b, y⟩ <;> fin_cases b <;> simp [e, P0]
    rw [← hcongr, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, mul_one]
  have hP1 : Equiv.Perm.sign P1 = Equiv.Perm.sign (φ 1) := by
    let e : ZMod q ⊕ ZMod q ≃ Fin 2 × ZMod q :=
      { toFun := Sum.elim (fun y => (0, y)) (fun y => (1, y))
        invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
        left_inv := fun x => by cases x <;> simp
        right_inv := fun ⟨b, y⟩ => by fin_cases b <;> simp }
    have hcongr : e.permCongr (Equiv.Perm.sumCongr 1 (φ 1)) = P1 := by
      ext ⟨b, y⟩ <;> fin_cases b <;> simp [e, P1]
    rw [← hcongr, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, one_mul]
  have hPswap : Equiv.Perm.sign Pswap = if ϖ = 1 then 1 else -1 := by
    split_ifs with h1
    · subst h1
      have : Pswap = 1 := by ext ⟨b, y⟩ <;> rfl
      rw [this, map_one]
    · have hϖ : ϖ = Equiv.swap (0 : Fin 2) 1 := by
        have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
        have h0 : ϖ 0 = 1 := by
          rcases hfin2 (ϖ 0) with h00 | h01
          · exfalso
            have h11 : ϖ 1 = 1 := by
              rcases hfin2 (ϖ 1) with h10 | h11
              · exact absurd (ϖ.injective (h10.trans h00.symm)) (by decide)
              · exact h11
            apply h1; ext c; fin_cases c <;> simp [h00, h11]
          · exact h01
        have h1' : ϖ 1 = 0 := by
          rcases hfin2 (ϖ 1) with h10 | h11
          · exact h10
          · exact absurd (ϖ.injective (h11.trans h0.symm)) (by decide)
        ext b
        fin_cases b <;> simp [h0, h1']
      -- Express `Pswap` as a `List.prod` of `q` disjoint transpositions
      let sw : ZMod q → Equiv.Perm (Fin 2 × ZMod q) := fun y =>
        Equiv.swap ((0 : Fin 2), y) ((1 : Fin 2), y)
      have hL : ∀ (L : List (ZMod q)), L.Nodup → ∀ (b : Fin 2) (y : ZMod q),
          (L.map sw).prod (b, y) = if y ∈ L then (Equiv.swap (0 : Fin 2) 1 b, y) else (b, y) := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ih =>
          intro hnd b y
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih hnd.2]
          by_cases hy : y = a
          · subst hy
            simp only [hnd.1, ↓reduceIte, List.mem_cons, true_or]
            fin_cases b <;> simp [sw, Equiv.swap_apply_left, Equiv.swap_apply_right]
          · have hne0 : (b, y) ≠ ((0 : Fin 2), a) := fun h => hy (congrArg Prod.snd h)
            have hne1 : (b, y) ≠ ((1 : Fin 2), a) := fun h => hy (congrArg Prod.snd h)
            have hne0' : (Equiv.swap (0 : Fin 2) 1 b, y) ≠ ((0 : Fin 2), a) :=
              fun h => hy (congrArg Prod.snd h)
            have hne1' : (Equiv.swap (0 : Fin 2) 1 b, y) ≠ ((1 : Fin 2), a) :=
              fun h => hy (congrArg Prod.snd h)
            by_cases hytl : y ∈ tl
            · simp only [hytl, ↓reduceIte, List.mem_cons, hy, false_or]
              exact Equiv.swap_apply_of_ne_of_ne hne0' hne1'
            · simp only [hytl, ↓reduceIte, List.mem_cons, hy, or_self]
              exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
      let L : List (ZMod q) := (Finset.univ : Finset (ZMod q)).toList
      have hprod : Pswap = (L.map sw).prod := by
        apply Equiv.Perm.ext
        rintro ⟨b, y⟩
        rw [hL L (Finset.nodup_toList _)]
        have hyL : y ∈ L := Finset.mem_toList.mpr (Finset.mem_univ y)
        simp [Pswap, hϖ, hyL]
      rw [hprod, map_list_prod]
      have hmap : (L.map sw).map Equiv.Perm.sign = List.replicate L.length (-1 : ℤˣ) := by
        rw [List.map_map]
        refine List.eq_replicate_iff.mpr ⟨by simp, fun u hu => ?_⟩
        rcases List.mem_map.mp hu with ⟨y, _, rfl⟩
        exact Equiv.Perm.sign_swap (fun h => Fin.zero_ne_one (congrArg Prod.fst h))
      rw [hmap, List.prod_replicate]
      have hlen : L.length = q := by
        simp [L, ZMod.card]
      rw [hlen, hodd.neg_one_pow]
  rw [hPswap, hP0, hP1, mul_assoc]

lemma sign_blockTransPerm {q : ℕ} [NeZero q] (hodd : Odd q) (u : Fin 2 → ZMod q) :
    Equiv.Perm.sign (blockTransPerm q u) = 1 := by
  have h := sign_blockPerm hodd 1 (fun a => Equiv.addRight (u a))
  simp only [↓reduceIte, sign_addRight_eq_one hodd, mul_one] at h
  convert h using 2
  ext k
  simp [blockTransPerm]

/-- Multiplicativity of `legendreSym q (x.val : ℤ)` on `ZMod q`. -/
lemma legendreSym_val_mul {q : ℕ} [Fact q.Prime] (a b : ZMod q) :
    legendreSym q ((a * b).val : ℤ) =
      legendreSym q (a.val : ℤ) * legendreSym q (b.val : ℤ) := by
  rw [← legendreSym.mul, legendreSym.mod q ((a * b).val : ℤ),
    legendreSym.mod q ((a.val : ℤ) * (b.val : ℤ))]
  congr 1
  rw [ZMod.val_mul, Int.natCast_emod, Nat.cast_mul, Int.emod_emod]

/-- **Zolotarev's Lemma**: for an odd prime `q` and `λ ∈ (ZMod q)ˣ`, the sign of `y ↦ λ * y` on
`ZMod q` equals the Legendre symbol `legendreSym q λ`. -/
lemma sign_mulLeft_eq_legendreSym {q : ℕ} [Fact q.Prime] (hodd : q ≠ 2) (lam : (ZMod q)ˣ) :
    (Equiv.Perm.sign (Equiv.mulLeft₀ lam.1 (Units.ne_zero lam)) : ℤ) =
      legendreSym q (lam.1.val : ℤ) := by
  have hq : q.Prime := Fact.out
  have hq_odd : Odd q := hq.odd_of_ne_two hodd
  let φ₁ : (ZMod q)ˣ →* ℤˣ :=
    { toFun := fun u => Equiv.Perm.sign (Equiv.mulLeft₀ u.1 (Units.ne_zero u))
      map_one' := by
        have : Equiv.mulLeft₀ (1 : ZMod q) one_ne_zero = 1 := by ext x; simp
        change Equiv.Perm.sign (Equiv.mulLeft₀ (1 : ZMod q) _) = 1
        rw [this, map_one]
      map_mul' := fun u v => by
        rw [← map_mul]
        congr 1
        ext x
        simp [mul_assoc] }
  let φ₂ : (ZMod q)ˣ →* ℤˣ :=
    { toFun := fun u =>
        if legendreSym q (u.1.val : ℤ) = 1 then 1 else -1
      map_one' := by
        have h1 : legendreSym q ((1 : ZMod q).val : ℤ) = 1 := by
          rw [ZMod.val_one, Nat.cast_one, legendreSym.at_one]
        change (if legendreSym q ((1 : ZMod q).val : ℤ) = 1 then (1 : ℤˣ) else -1) = 1
        rw [h1]; rfl
      map_mul' := fun u v => by
        have hval : ∀ w : (ZMod q)ˣ, legendreSym q (w.1.val : ℤ) = 1 ∨
            legendreSym q (w.1.val : ℤ) = -1 := by
          intro w
          have hsq : legendreSym q (w.1.val : ℤ) ^ 2 = 1 :=
            legendreSym.sq_one q (by simp)
          exact sq_eq_one_iff.mp hsq
        change (if legendreSym q ((u.1 * v.1).val : ℤ) = 1 then (1 : ℤˣ) else -1) =
          (if legendreSym q (u.1.val : ℤ) = 1 then (1 : ℤˣ) else -1) *
          (if legendreSym q (v.1.val : ℤ) = 1 then (1 : ℤˣ) else -1)
        rw [legendreSym_val_mul]
        rcases hval u with hu | hu <;> rcases hval v with hv | hv <;>
          rw [hu, hv] <;> decide }
  have hφ₂_coe : ∀ u : (ZMod q)ˣ, (φ₂ u : ℤ) = legendreSym q (u.1.val : ℤ) := by
    intro u
    have hsq : legendreSym q (u.1.val : ℤ) ^ 2 = 1 :=
      legendreSym.sq_one q (by simp)
    dsimp only [φ₂, MonoidHom.coe_mk, OneHom.coe_mk]
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] <;> decide
  rw [← hφ₂_coe lam]
  suffices h : φ₁ = φ₂ by
    change (φ₁ lam : ℤ) = (φ₂ lam : ℤ)
    rw [h]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord_g : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hφ₂_g : φ₂ g = -1 := by
    have hnsq : ¬ IsSquare ((g.1.val : ℤ) : ZMod q) := by
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        intro h0; subst h0; simp at hy
      let uy : (ZMod q)ˣ := Units.mk0 y hy0
      have hgu : g = uy ^ 2 := by ext; simp [uy, hy, sq]
      have hpow : g ^ ((q - 1) / 2) = 1 := by
        rw [hgu, ← pow_mul]
        have hev : 2 * ((q - 1) / 2) = q - 1 := by rcases hq_odd with ⟨k, rfl⟩; omega
        rw [hev, ← ZMod.card_units q]
        exact pow_card_eq_one
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      rw [hord_g] at hdvd
      have hpos : 0 < (q - 1) / 2 := by have := hq.two_le; omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    have hleg : legendreSym q (g.1.val : ℤ) = -1 := (legendreSym.eq_neg_one_iff q).mpr hnsq
    change (if legendreSym q (g.1.val : ℤ) = 1 then (1 : ℤˣ) else -1) = -1
    rw [hleg]; decide
  have hφ₁_g : φ₁ g = -1 := by
    let σ : Equiv.Perm (ZMod q) := Equiv.mulLeft₀ g.1 (Units.ne_zero g)
    have hcyc : σ.IsCycle := by
      refine ⟨1, ?_, ?_⟩
      · change g.1 * 1 ≠ 1
        rw [mul_one]
        intro h1
        have hg1 : g = 1 := Units.ext h1
        rw [hg1, orderOf_one] at hord_g
        have := hq.two_le; omega
      · intro y hy
        have hy0 : y ≠ 0 := by intro h0; subst h0; simp [σ] at hy
        let uy : (ZMod q)ˣ := Units.mk0 y hy0
        obtain ⟨k, hk⟩ := hg uy
        have hk' : g ^ k = uy := hk
        refine ⟨k, ?_⟩
        have hiter : ∀ (m : ℤ) (z : ZMod q), (σ ^ m) z = (g ^ m).1 * z := by
          intro m
          induction m using Int.induction_on with
          | zero => intro z; simp
          | succ n ih =>
            intro z
            rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one]
            simp [σ, mul_assoc]
          | pred n ih =>
            intro z
            rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one]
            change (g ^ (-(n : ℤ))).1 * (g.1⁻¹ * z) = _
            rw [← mul_assoc, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [hiter, hk', mul_one]
        rfl
    have hsupp : σ.support = Finset.univ.erase 0 := by
      ext x
      simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      constructor
      · intro hx h0; subst h0; simp [σ] at hx
      · intro hx0 heq
        have hg1 : g.1 = 1 := mul_right_cancel₀ hx0 (by simpa [σ] using heq)
        have : g = 1 := Units.ext hg1
        rw [this, orderOf_one] at hord_g
        have := hq.two_le; omega
    rw [show φ₁ g = Equiv.Perm.sign σ from rfl, hcyc.sign, hsupp,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rcases hq_odd with ⟨k, rfl⟩
    simp [pow_mul]
  ext u
  obtain ⟨k, rfl⟩ := hg u
  rw [map_zpow, map_zpow, hφ₁_g, hφ₂_g]

/-- Helper: conjugating a block translation by `blockSwapPerm` swaps the two shift components. -/
lemma blockSwapPerm_conj_blockTransPerm {q : ℕ} [NeZero q] (u : Fin 2 → ZMod q) :
    blockSwapPerm q * blockTransPerm q u * (blockSwapPerm q)⁻¹ =
      blockTransPerm q (fun a => u (1 - a)) := by
  apply Equiv.Perm.ext; intro k
  obtain ⟨⟨a, x⟩, rfl⟩ := (blockEquiv q).surjective k
  have h1 : (1 : Fin 2) - (1 - a) = a := by fin_cases a <;> rfl
  change blockSwapPerm q (blockTransPerm q u ((blockSwapPerm q).symm (blockEquiv q (a, x)))) = _
  simp only [blockSwapPerm, blockTransPerm, Equiv.symm_trans_apply, Equiv.trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  congr 1; exact Prod.ext h1 rfl

/-- Helper: conjugating a block translation by `blockScalePerm` scales the `a₀`-th shift by `lam`. -/
lemma blockScalePerm_conj_blockTransPerm {q : ℕ} [NeZero q] (a₀ : Fin 2) (lam : (ZMod q)ˣ)
    (u : Fin 2 → ZMod q) :
    blockScalePerm q a₀ lam * blockTransPerm q u * (blockScalePerm q a₀ lam)⁻¹ =
      blockTransPerm q (fun a => if a = a₀ then lam.1 * u a else u a) := by
  apply Equiv.Perm.ext; intro k
  obtain ⟨⟨a, x⟩, rfl⟩ := (blockEquiv q).surjective k
  change blockScalePerm q a₀ lam
      (blockTransPerm q u ((blockScalePerm q a₀ lam).symm (blockEquiv q (a, x)))) = _
  simp only [blockScalePerm, blockTransPerm, Equiv.symm_trans_apply, Equiv.trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  congr 1
  ext
  · rfl
  · by_cases ha : a = a₀
    · simp only [ha, ↓reduceIte, mul_add, ← mul_assoc, Units.mul_inv, one_mul]
    · simp only [ha, ↓reduceIte]

/-- Helper: for any subgroup `H ≤ sylowP q` acting on `Fin (2 * q)` via a coordinate projection
`proj` (rows or columns) that factors through `blockTransPerm`, every orbit has size `1` or `q`,
and the product of an `H`-invariant `ℤˣ`-valued function over `Fin (2 * q)` equals the product
over any complete set of orbit representatives. -/
private lemma orbit_size_and_rep_prod {q : ℕ} [Fact q.Prime] (hodd : q ≠ 2)
    (H : Subgroup (sylowP q))
    (proj : Isotopy (2 * q) →* Equiv.Perm (Fin (2 * q)))
    (hproj : ∀ v : SylowVec q, ∃ u : Fin 2 → ZMod q,
      proj (sylowHom q (Multiplicative.ofAdd v)) = blockTransPerm q u) :
    (∀ i : Fin (2 * q),
      Nat.card { j : Fin (2 * q) // ∃ g ∈ H, proj g.1 i = j } = 1 ∨
      Nat.card { j : Fin (2 * q) // ∃ g ∈ H, proj g.1 i = j } = q) ∧
    (∀ (f : Fin (2 * q) → ℤˣ),
      (∀ g ∈ H, ∀ i, f (proj g.1 i) = f i) →
      ∀ (R : Finset (Fin (2 * q))),
        (∀ i : Fin (2 * q), ∃! r₀ ∈ R, ∃ g ∈ H, proj g.1 r₀ = i) →
        (∏ i : Fin (2 * q), f i) = ∏ r₀ ∈ R, f r₀) := by
  classical
  have hq : q.Prime := Fact.out
  have hq_odd : Odd q := hq.odd_of_ne_two hodd
  have hcoord : ∀ (g : sylowP q), ∃ u : Fin 2 → ZMod q, proj g.1 = blockTransPerm q u := by
    intro g
    rcases g.2 with ⟨v, hv⟩
    rw [← hv]
    exact hproj (Multiplicative.toAdd v)
  have horb_card : ∀ i : Fin (2 * q),
      Nat.card { j : Fin (2 * q) // ∃ g ∈ H, proj g.1 i = j } = 1 ∨
      Nat.card { j : Fin (2 * q) // ∃ g ∈ H, proj g.1 i = j } = q := by
    intro i
    obtain ⟨⟨a, x⟩, rfl⟩ := (blockEquiv q).surjective i
    -- Define hom `φ : H →* Multiplicative (ZMod q)` reading the shift on block `a`
    have hshift : ∀ g : H, ∃! t : ZMod q,
        proj g.1.1 (blockEquiv q (a, x)) = blockEquiv q (a, x + t) := by
      intro g
      obtain ⟨u, hu⟩ := hcoord g.1
      refine ⟨u a, by rw [hu, blockTransPerm_apply], fun t ht => ?_⟩
      rw [hu, blockTransPerm_apply] at ht
      have h2 : x + u a = x + t := congrArg Prod.snd ((blockEquiv q).injective ht)
      exact (add_left_cancel h2).symm
    let φ : H →* Multiplicative (ZMod q) :=
      { toFun := fun g => Multiplicative.ofAdd (hshift g).choose
        map_one' := by
          have h1 : (hshift 1).choose = 0 := by
            apply (hshift 1).unique (hshift 1).choose_spec.1
            simp
          change Multiplicative.ofAdd (hshift 1).choose = Multiplicative.ofAdd 0
          rw [h1]
        map_mul' := fun g₁ g₂ => by
          obtain ⟨u₁, hu₁⟩ := hcoord g₁.1
          obtain ⟨u₂, hu₂⟩ := hcoord g₂.1
          have ht1 : (hshift g₁).choose = u₁ a :=
            (hshift g₁).unique (hshift g₁).choose_spec.1 (by rw [hu₁, blockTransPerm_apply])
          have ht2 : (hshift g₂).choose = u₂ a :=
            (hshift g₂).unique (hshift g₂).choose_spec.1 (by rw [hu₂, blockTransPerm_apply])
          have ht12 : (hshift (g₁ * g₂)).choose = u₁ a + u₂ a := by
            apply (hshift (g₁ * g₂)).unique (hshift (g₁ * g₂)).choose_spec.1
            change proj (g₁.1.1 * g₂.1.1) (blockEquiv q (a, x)) = _
            rw [map_mul, Equiv.Perm.mul_apply, hu₂, hu₁, blockTransPerm_apply,
              blockTransPerm_apply]
            congr 1; exact Prod.ext rfl (by ring)
          change Multiplicative.ofAdd (hshift (g₁ * g₂)).choose =
            Multiplicative.ofAdd ((hshift g₁).choose + (hshift g₂).choose)
          rw [ht1, ht2, ht12] }
    have hbij : Nat.card { j : Fin (2 * q) // ∃ g ∈ H, proj g.1 (blockEquiv q (a, x)) = j } =
        Nat.card φ.range := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype]
      symm
      refine Finset.card_bij (fun (t : Multiplicative (ZMod q)) _ =>
          blockEquiv q (a, x + Multiplicative.toAdd t)) ?_ ?_ ?_
      · intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨g, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.1, g.2, (hshift g).choose_spec.1⟩
      · intro t₁ _ t₂ _ hEq
        exact Multiplicative.toAdd.injective
          (add_left_cancel (show x + Multiplicative.toAdd t₁ = x + Multiplicative.toAdd t₂ from
            congrArg Prod.snd ((blockEquiv q).injective hEq)))
      · intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨g, hg, rfl⟩
        refine ⟨φ ⟨g, hg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨g, hg⟩, rfl⟩⟩, ?_⟩
        exact ((hshift ⟨g, hg⟩).choose_spec.1).symm
    rw [hbij]
    have hdvd : Nat.card φ.range ∣ Nat.card (Multiplicative (ZMod q)) :=
      Subgroup.card_subgroup_dvd_card φ.range
    have hcard_z : Nat.card (Multiplicative (ZMod q)) = q := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rw [hcard_z] at hdvd
    exact (Nat.dvd_prime hq).mp hdvd
  refine ⟨horb_card, fun f hfinv R hR => ?_⟩
  have hR' : ∀ i : Fin (2 * q), ∃ r₀, r₀ ∈ R ∧ (∃ g ∈ H, proj g.1 r₀ = i) ∧
      ∀ r₁, r₁ ∈ R ∧ (∃ g ∈ H, proj g.1 r₁ = i) → r₁ = r₀ := fun i => by
    rcases hR i with ⟨r₀, ⟨hr₀R, hr₀orb⟩, huniq⟩
    exact ⟨r₀, hr₀R, hr₀orb, huniq⟩
  choose rep hrep_mem hrep_orb hrep_uniq using hR'
  rw [← Finset.prod_fiberwise_of_maps_to (t := R) (g := rep) (fun i _ => hrep_mem i)]
  refine Finset.prod_congr rfl fun r₀ hr₀ => ?_
  have hfib_eq :
      (Finset.univ.filter fun i : Fin (2 * q) => rep i = r₀) =
      (Finset.univ.filter fun i : Fin (2 * q) => ∃ g ∈ H, proj g.1 r₀ = i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [← h]; exact hrep_orb i
    · intro horb; exact (hrep_uniq i r₀ ⟨hr₀, horb⟩).symm
  rw [hfib_eq]
  have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * q) => ∃ g ∈ H, proj g.1 r₀ = i),
      f i = f r₀ := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨g, hg, rfl⟩
    exact hfinv g hg r₀
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hcard_eq :
      (Finset.univ.filter fun i : Fin (2 * q) => ∃ g ∈ H, proj g.1 r₀ = i).card =
      Nat.card { j : Fin (2 * q) // ∃ g ∈ H, proj g.1 r₀ = j } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_eq]
  rcases horb_card r₀ with h1 | hq1
  · rw [h1, pow_one]
  · rw [hq1]
    rcases Int.units_eq_one_or (f r₀) with hu | hu
    · rw [hu, one_pow]
    · rw [hu, hq_odd.neg_one_pow]

/-- **Lemma 6.4**: Orbit sign constancy and orbit-representative product formula, block
permutation / Zolotarev signs, block-swap and block-scale normalizers of `P`, and
sign-preserving bijections on `Fix(H)` under normalizers and transposition. -/
theorem lem_6_4_signs (q : ℕ) [Fact q.Prime] (hodd : q ≠ 2) :
    (∀ (H : Subgroup (sylowP q)) (L : LatinSquare (2 * q)),
      L ∈ fixSet (H.map (sylowP q).subtype) →
        (∀ g ∈ H,
          (∀ r : Fin (2 * q), Equiv.Perm.sign (rowPerm L (g.1.1 r)) =
            Equiv.Perm.sign (rowPerm L r)) ∧
          (∀ c : Fin (2 * q), Equiv.Perm.sign (colPerm L (g.1.2.1 c)) =
            Equiv.Perm.sign (colPerm L c))) ∧
        (∀ r : Fin (2 * q),
          Nat.card { r' : Fin (2 * q) // ∃ g ∈ H, g.1.1 r = r' } = 1 ∨
          Nat.card { r' : Fin (2 * q) // ∃ g ∈ H, g.1.1 r = r' } = q) ∧
        (∀ c : Fin (2 * q),
          Nat.card { c' : Fin (2 * q) // ∃ g ∈ H, g.1.2.1 c = c' } = 1 ∨
          Nat.card { c' : Fin (2 * q) // ∃ g ∈ H, g.1.2.1 c = c' } = q) ∧
        (∀ (R C : Finset (Fin (2 * q))),
          (∀ r : Fin (2 * q), ∃! r₀ ∈ R, ∃ g ∈ H, g.1.1 r₀ = r) →
          (∀ c : Fin (2 * q), ∃! c₀ ∈ C, ∃ g ∈ H, g.1.2.1 c₀ = c) →
          squareSign L =
            (∏ r ∈ R, Equiv.Perm.sign (rowPerm L r)) *
            (∏ c ∈ C, Equiv.Perm.sign (colPerm L c)))) ∧
    (∀ (ϖ : Equiv.Perm (Fin 2)) (φ : Fin 2 → Equiv.Perm (ZMod q)),
      Equiv.Perm.sign
        ((blockEquiv q).symm.trans <|
          ({ toFun := fun p => (ϖ p.1, φ p.1 p.2)
             invFun := fun p => (ϖ.symm p.1, (φ (ϖ.symm p.1)).symm p.2)
             left_inv := fun p => by ext <;> simp
             right_inv := fun p => by ext <;> simp } : Equiv.Perm (Fin 2 × ZMod q)).trans
          (blockEquiv q)) =
        (if ϖ = 1 then 1 else -1) * Equiv.Perm.sign (φ 0) * Equiv.Perm.sign (φ 1)) ∧
    (∀ t : ZMod q, Equiv.Perm.sign (Equiv.addRight t) = 1) ∧
    (∀ lam : (ZMod q)ˣ,
      (Equiv.Perm.sign (Equiv.mulLeft₀ lam.1 (Units.ne_zero lam)) : ℤ) =
        (legendreSym q (lam.1.val : ℤ))) ∧
    ((∀ g ∈ sylowP q, (blockSwapPerm q, 1, 1) * g * (blockSwapPerm q, 1, 1)⁻¹ ∈ sylowP q) ∧
     (∀ g ∈ sylowP q, (1, blockSwapPerm q, 1) * g * (1, blockSwapPerm q, 1)⁻¹ ∈ sylowP q) ∧
     (∀ g ∈ sylowP q, (1, 1, blockSwapPerm q) * g * (1, 1, blockSwapPerm q)⁻¹ ∈ sylowP q) ∧
     (∀ (a₀ : Fin 2) (lam : (ZMod q)ˣ),
       (∀ g ∈ sylowP q,
         (blockScalePerm q a₀ lam, 1, 1) * g * (blockScalePerm q a₀ lam, 1, 1)⁻¹ ∈ sylowP q) ∧
       (∀ g ∈ sylowP q,
         (1, blockScalePerm q a₀ lam, 1) * g * (1, blockScalePerm q a₀ lam, 1)⁻¹ ∈ sylowP q) ∧
       (∀ g ∈ sylowP q,
         (1, 1, blockScalePerm q a₀ lam) * g * (1, 1, blockScalePerm q a₀ lam)⁻¹ ∈ sylowP q))) ∧
    (∀ ψ : Isotopy (2 * q),
      (∀ g ∈ sylowP q, ψ * g * ψ⁻¹ ∈ sylowP q) →
      (∀ L : LatinSquare (2 * q), squareSign (ψ • L) = squareSign L) ∧
      ∀ H : Subgroup (sylowP q),
        Set.BijOn (fun L : LatinSquare (2 * q) => ψ • L)
          (fixSet (H.map (sylowP q).subtype))
          (fixSet ((H.map (sylowP q).subtype).map (MulAut.conj ψ).toMonoidHom)) ∧
        signedFixSum (squareSign (n := 2 * q))
          ((H.map (sylowP q).subtype).map (MulAut.conj ψ).toMonoidHom) = S_twoq q H) ∧
    ((∀ L : LatinSquare (2 * q), squareSign (transposeSquare L) = squareSign L) ∧
     ∀ (H : Subgroup (sylowP q)),
      Set.BijOn (transposeSquare (n := 2 * q))
        (fixSet (H.map (sylowP q).subtype))
        (fixSet ((transposeSubgroup H).map (sylowP q).subtype)) ∧
      S_twoq q (transposeSubgroup H) = S_twoq q H) := by
  have hq : q.Prime := Fact.out
  have hq_odd : Odd q := hq.odd_of_ne_two hodd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H L hL
    have hconst : ∀ g ∈ H,
        (∀ r : Fin (2 * q), Equiv.Perm.sign (rowPerm L (g.1.1 r)) =
          Equiv.Perm.sign (rowPerm L r)) ∧
        (∀ c : Fin (2 * q), Equiv.Perm.sign (colPerm L (g.1.2.1 c)) =
          Equiv.Perm.sign (colPerm L c)) := by
      intro g hg
      have hgfix : g.1 • L = L := hL g.1 ⟨g, hg, rfl⟩
      obtain ⟨v, hv⟩ := g.2
      have hsign_col : Equiv.Perm.sign g.1.2.1 = 1 := by
        rw [← hv]; exact sign_blockTransPerm hq_odd (Multiplicative.toAdd v).2.1
      have hsign_row : Equiv.Perm.sign g.1.1 = 1 := by
        rw [← hv]; exact sign_blockTransPerm hq_odd (Multiplicative.toAdd v).1
      have hsign_sym : Equiv.Perm.sign g.1.2.2 = 1 := by
        rw [← hv]; exact sign_blockTransPerm hq_odd (Multiplicative.toAdd v).2.2
      constructor
      · intro r
        have h := congrArg (fun M => rowPerm M (g.1.1 r)) hgfix
        rw [rowPerm_isotopyAct, Equiv.symm_apply_apply] at h
        rw [← h, map_mul, map_mul, map_inv, hsign_sym, hsign_col, inv_one, one_mul, mul_one]
      · intro c
        have h := congrArg (fun M => colPerm M (g.1.2.1 c)) hgfix
        rw [colPerm_isotopyAct, Equiv.symm_apply_apply] at h
        rw [← h, map_mul, map_mul, map_inv, hsign_sym, hsign_row, inv_one, one_mul, mul_one]
    let projRow : Isotopy (2 * q) →* Equiv.Perm (Fin (2 * q)) :=
      { toFun := fun σ => σ.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
    let projCol : Isotopy (2 * q) →* Equiv.Perm (Fin (2 * q)) :=
      { toFun := fun σ => σ.2.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hrow := orbit_size_and_rep_prod hodd H projRow (fun v => ⟨v.1, rfl⟩)
    have hcol := orbit_size_and_rep_prod hodd H projCol (fun v => ⟨v.2.1, rfl⟩)
    refine ⟨hconst, hrow.1, hcol.1, fun R C hR hC => ?_⟩
    unfold squareSign rowSign colSign
    rw [hrow.2 (fun r => Equiv.Perm.sign (rowPerm L r)) (fun g hg r => (hconst g hg).1 r) R hR,
      hcol.2 (fun c => Equiv.Perm.sign (colPerm L c)) (fun g hg c => (hconst g hg).2 c) C hC]
  · exact sign_blockPerm hq_odd
  · exact sign_addRight_eq_one hq_odd
  · exact sign_mulLeft_eq_legendreSym hodd
  · refine ⟨?_, ?_, ?_, fun a₀ lam => ⟨?_, ?_, ?_⟩⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨Multiplicative.ofAdd (fun a => (Multiplicative.toAdd v).1 (1 - a),
        (Multiplicative.toAdd v).2.1, (Multiplicative.toAdd v).2.2), ?_⟩
      refine Prod.ext (blockSwapPerm_conj_blockTransPerm _).symm (Prod.ext ?_ ?_) <;>
        simp [sylowHom]
    · rintro _ ⟨v, rfl⟩
      refine ⟨Multiplicative.ofAdd ((Multiplicative.toAdd v).1,
        fun a => (Multiplicative.toAdd v).2.1 (1 - a), (Multiplicative.toAdd v).2.2), ?_⟩
      refine Prod.ext ?_ (Prod.ext (blockSwapPerm_conj_blockTransPerm _).symm ?_) <;>
        simp [sylowHom]
    · rintro _ ⟨v, rfl⟩
      refine ⟨Multiplicative.ofAdd ((Multiplicative.toAdd v).1,
        (Multiplicative.toAdd v).2.1, fun a => (Multiplicative.toAdd v).2.2 (1 - a)), ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ (blockSwapPerm_conj_blockTransPerm _).symm) <;>
        simp [sylowHom]
    · rintro _ ⟨v, rfl⟩
      refine ⟨Multiplicative.ofAdd
        (fun a => if a = a₀ then lam.1 * (Multiplicative.toAdd v).1 a else (Multiplicative.toAdd v).1 a,
        (Multiplicative.toAdd v).2.1, (Multiplicative.toAdd v).2.2), ?_⟩
      refine Prod.ext (blockScalePerm_conj_blockTransPerm a₀ lam _).symm (Prod.ext ?_ ?_) <;>
        simp [sylowHom]
    · rintro _ ⟨v, rfl⟩
      refine ⟨Multiplicative.ofAdd ((Multiplicative.toAdd v).1,
        fun a => if a = a₀ then lam.1 * (Multiplicative.toAdd v).2.1 a else (Multiplicative.toAdd v).2.1 a,
        (Multiplicative.toAdd v).2.2), ?_⟩
      refine Prod.ext ?_ (Prod.ext (blockScalePerm_conj_blockTransPerm a₀ lam _).symm ?_) <;>
        simp [sylowHom]
    · rintro _ ⟨v, rfl⟩
      refine ⟨Multiplicative.ofAdd ((Multiplicative.toAdd v).1,
        (Multiplicative.toAdd v).2.1,
        fun a => if a = a₀ then lam.1 * (Multiplicative.toAdd v).2.2 a else (Multiplicative.toAdd v).2.2 a), ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ (blockScalePerm_conj_blockTransPerm a₀ lam _).symm) <;>
        simp [sylowHom]
  · intro ψ _
    refine ⟨fun L => squareSign_isotopyAct_even ⟨q, by ring⟩ ψ L, fun H => ?_⟩
    have hbij : Set.BijOn (fun L : LatinSquare (2 * q) => ψ • L)
        (fixSet (H.map (sylowP q).subtype))
        (fixSet ((H.map (sylowP q).subtype).map (MulAut.conj ψ).toMonoidHom)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro L hL
        rintro _ ⟨σ, hσ, rfl⟩
        change (ψ * σ * ψ⁻¹) • (ψ • L) = ψ • L
        rw [mul_smul, mul_smul, inv_smul_smul, hL σ hσ]
      · intro L₁ _ L₂ _ hEq
        have := congrArg (ψ⁻¹ • ·) hEq
        simpa using this
      · intro L hL
        refine ⟨ψ⁻¹ • L, ?_, smul_inv_smul ψ L⟩
        intro σ hσ
        have h1 := hL (ψ * σ * ψ⁻¹) ⟨σ, hσ, rfl⟩
        have h2 := congrArg (ψ⁻¹ • ·) h1
        rw [← mul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_smul] at h2
        exact h2
    refine ⟨hbij, ?_⟩
    classical
    unfold S_twoq signedFixSum
    symm
    refine Finset.sum_bij (fun (L : LatinSquare (2 * q)) _ => ψ • L) ?_ ?_ ?_ ?_
    · intro L hL
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbij.mapsTo (Finset.mem_filter.mp hL).2⟩
    · intro L₁ h₁ L₂ h₂ hEq
      exact hbij.injOn (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hEq
    · intro L hL
      rcases hbij.surjOn (Finset.mem_filter.mp hL).2 with ⟨L₀, hL₀, rfl⟩
      exact ⟨L₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL₀⟩, rfl⟩
    · intro L _
      rw [squareSign_isotopyAct_even ⟨q, by ring⟩]
  · refine ⟨fun L => squareSign_transposeSquare L, fun H => ?_⟩
    have hbij : Set.BijOn (transposeSquare (n := 2 * q))
        (fixSet (H.map (sylowP q).subtype))
        (fixSet ((transposeSubgroup H).map (sylowP q).subtype)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro L hL
        rintro σ ⟨g', hg', rfl⟩
        rcases hg' with ⟨g, hg, hge⟩
        have hσ : g'.1 = (g.1.2.1, g.1.1, g.1.2.2) := (congrArg Subtype.val hge).symm
        have h1 := hL g.1 ⟨g, hg, rfl⟩
        apply LatinSquare.ext
        funext r c
        change (g'.1 • transposeSquare L).entry r c = (transposeSquare L).entry r c
        rw [hσ]
        exact congrArg (fun M => M.entry c r) h1
      · intro L₁ _ L₂ _ hEq
        apply LatinSquare.ext
        funext r c
        exact congrArg (fun M => M.entry c r) hEq
      · intro L hL
        refine ⟨transposeSquare L, ?_, LatinSquare.ext rfl⟩
        rintro _ ⟨g, hg, rfl⟩
        have h1 := hL (g.1.2.1, g.1.1, g.1.2.2) ⟨⟨(g.1.2.1, g.1.1, g.1.2.2), by
          rcases g.2 with ⟨v, hv⟩
          refine ⟨Multiplicative.ofAdd
            ((Multiplicative.toAdd v).2.1, (Multiplicative.toAdd v).1, (Multiplicative.toAdd v).2.2),
            ?_⟩
          rw [← hv]; rfl⟩, ⟨g, hg, rfl⟩, rfl⟩
        apply LatinSquare.ext
        funext r c
        exact congrArg (fun M => M.entry c r) h1
    refine ⟨hbij, ?_⟩
    classical
    unfold S_twoq signedFixSum
    symm
    refine Finset.sum_bij (fun (L : LatinSquare (2 * q)) _ => transposeSquare L) ?_ ?_ ?_ ?_
    · intro L hL
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbij.mapsTo (Finset.mem_filter.mp hL).2⟩
    · intro L₁ h₁ L₂ h₂ hEq
      exact hbij.injOn (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hEq
    · intro L hL
      rcases hbij.surjOn (Finset.mem_filter.mp hL).2 with ⟨L₀, hL₀, rfl⟩
      exact ⟨L₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL₀⟩, rfl⟩
    · intro L _
      rw [squareSign_transposeSquare]

/-! ### Jacobsthal Identity & Lemma 6.5 (Complete Maps) -/

/-- Sum of Legendre symbols over `ZMod q` vanishes for odd prime `q`. -/
lemma sum_legendreSym_eq_zero {q : ℕ} [Fact q.Prime] (hodd : q ≠ 2) :
    ∑ x : ZMod q, legendreSym q (x.val : ℤ) = 0 := by
  have hq : q.Prime := Fact.out
  have hq_odd : Odd q := hq.odd_of_ne_two hodd
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord_g : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hleg_g : legendreSym q (g.1.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff q]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by intro h0; subst h0; simp at hy
    let uy : (ZMod q)ˣ := Units.mk0 y hy0
    have hgu : g = uy ^ 2 := by ext; simp [uy, hy, sq]
    have hpow : g ^ ((q - 1) / 2) = 1 := by
      rw [hgu, ← pow_mul]
      have hev : 2 * ((q - 1) / 2) = q - 1 := by rcases hq_odd with ⟨k, rfl⟩; omega
      rw [hev, ← ZMod.card_units q]
      exact pow_card_eq_one
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rw [hord_g] at hdvd
    have hpos : 0 < (q - 1) / 2 := by have := hq.two_le; omega
    have := Nat.le_of_dvd hpos hdvd
    omega
  have hmul : ∀ x : ZMod q,
      legendreSym q ((g.1 * x).val : ℤ) = -legendreSym q (x.val : ℤ) := by
    intro x
    rw [legendreSym_val_mul, hleg_g, neg_one_mul]
  have hsum := Equiv.sum_comp (Equiv.mulLeft₀ g.1 (Units.ne_zero g))
    (fun x : ZMod q => legendreSym q (x.val : ℤ))
  simp only [Equiv.mulLeft₀_apply, hmul, Finset.sum_neg_distrib] at hsum
  linarith

/-- Classical Jacobsthal identity: `∑_{x ∈ F_q} χ(x (x + c)) = -1` for `c ≠ 0`. -/
lemma jacobsthal_sum {q : ℕ} [Fact q.Prime] (hodd : q ≠ 2) {c : ZMod q} (hc : c ≠ 0) :
    ∑ x : ZMod q, legendreSym q ((x * (x + c)).val : ℤ) = -1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have h0 : legendreSym q (((0 : ZMod q) * (0 + c)).val : ℤ) = 0 := by
    simp [legendreSym.at_zero]
  rw [h0, zero_add]
  have hterm : ∀ x ∈ (Finset.univ : Finset (ZMod q)).erase 0,
      legendreSym q ((x * (x + c)).val : ℤ) = legendreSym q ((1 + c * x⁻¹).val : ℤ) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have heq : x * (x + c) = (x * x) * (1 + c * x⁻¹) := by
      field_simp [hx0]
    rw [heq, legendreSym_val_mul, legendreSym_val_mul]
    have hsq : legendreSym q (x.val : ℤ) * legendreSym q (x.val : ℤ) = 1 := by
      rw [← sq]
      exact legendreSym.sq_one q (by simpa using hx0)
    rw [hsq, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hbij :
      ∑ x ∈ (Finset.univ : Finset (ZMod q)).erase 0, legendreSym q ((1 + c * x⁻¹).val : ℤ) =
      ∑ y ∈ (Finset.univ : Finset (ZMod q)).erase 1, legendreSym q (y.val : ℤ) := by
    refine Finset.sum_bij (fun x _ => 1 + c * x⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h1
      have : c * x⁻¹ = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with hc0 | hxi
      · exact hc hc0
      · exact hx0 (inv_eq_zero.mp hxi)
    · intro x₁ _ x₂ _ hEq
      have h1 : c * x₁⁻¹ = c * x₂⁻¹ := by linear_combination hEq
      have h2 : x₁⁻¹ = x₂⁻¹ := mul_left_cancel₀ hc h1
      exact inv_injective h2
    · intro y hy
      have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
      have hsub : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
      refine ⟨c * (y - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hc (inv_ne_zero hsub),
        Finset.mem_univ _⟩, ?_⟩
      field_simp [hc, hsub]
      ring
  rw [hbij]
  have htot := sum_legendreSym_eq_zero (q := q) hodd
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod q))] at htot
  have h1 : legendreSym q ((1 : ZMod q).val : ℤ) = 1 := by
    rw [ZMod.val_one, Nat.cast_one, legendreSym.at_one]
  linarith

/-- **Lemma 6.5**: For odd prime `q`, `τ_q = q * t_q`, `t_q ≡ -1 (mod q)`, and the
`δ`-scaled complete-map signed sum equals `τ_q` for every `δ ≠ 0`. -/
theorem lem_6_5_complete (q : ℕ) [NeZero q] (hq : q.Prime) (hodd : q ≠ 2) :
    tauQ q = (q : ℤ) * tQ q ∧
    tQ q ≡ -1 [ZMOD (q : ℤ)] ∧
    ∀ δ : ZMod q, δ ≠ 0 →
      (∑ h : { h : Equiv.Perm (ZMod q) // Function.Bijective (fun x => h x - δ * x) },
        (Equiv.Perm.sign h.1 : ℤ) *
          (Equiv.Perm.sign (Equiv.ofBijective (fun x => h.1 x - δ * x) h.2) : ℤ)) =
      tauQ q := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hq_odd : Odd q := hq.odd_of_ne_two hodd
  let CM := { h : Equiv.Perm (ZMod q) // IsCompleteMap h }
  let wt : CM → ℤ := fun h =>
    (Equiv.Perm.sign h.1 : ℤ) *
      (Equiv.Perm.sign (Equiv.ofBijective (fun x => h.1 x - x) h.2) : ℤ)
  -- Action of `Multiplicative (ZMod q × ZMod q)` on `CM`: `(a, b) • h = x ↦ h (x - a) + b`
  let shiftCM (a b : ZMod q) (h : CM) : CM :=
    ⟨(Equiv.addRight (-a)).trans (h.1.trans (Equiv.addRight b)), by
      have hbij : (fun x : ZMod q => (h.1 (x + -a) + b) - x) =
          (fun y => y + (b - a)) ∘ (fun z => h.1 z - z) ∘ (fun x => x + -a) := by
        ext x; simp only [Function.comp_apply]; ring
      change Function.Bijective (fun x : ZMod q => (h.1 (x + -a) + b) - x)
      rw [hbij]
      exact (Equiv.addRight (b - a)).bijective.comp
        (h.2.comp (Equiv.addRight (-a)).bijective)⟩
  have hwt_shift : ∀ (a b : ZMod q) (h : CM), wt (shiftCM a b h) = wt h := by
    intro a b h
    dsimp only [wt]
    have h1 : Equiv.Perm.sign (shiftCM a b h).1 = Equiv.Perm.sign h.1 := by
      change Equiv.Perm.sign (Equiv.addRight b * (h.1 * Equiv.addRight (-a))) = _
      rw [map_mul, map_mul, sign_addRight_eq_one hq_odd, sign_addRight_eq_one hq_odd,
        one_mul, mul_one]
    have h2 : Equiv.ofBijective (fun x : ZMod q => (shiftCM a b h).1 x - x) (shiftCM a b h).2 =
        Equiv.addRight (b - a) *
          (Equiv.ofBijective (fun z => h.1 z - z) h.2 * Equiv.addRight (-a)) := by
      apply Equiv.Perm.ext
      intro x
      change (h.1 (x + -a) + b) - x = (h.1 (x + -a) - (x + -a)) + (b - a)
      ring
    rw [h1, h2, map_mul, map_mul, sign_addRight_eq_one hq_odd, sign_addRight_eq_one hq_odd,
      one_mul, mul_one]
  -- Part 1: `tauQ q = q * tQ q`
  have hpart1 : tauQ q = (q : ℤ) * tQ q := by
    change ∑ h : CM, wt h = (q : ℤ) * ∑ h ∈ Finset.univ.filter (fun h : CM => h.1 0 = 0), wt h
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod q)))
      (g := fun h : CM => h.1 0) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ c : ZMod q,
        ∑ h ∈ Finset.univ.filter (fun h : CM => h.1 0 = c), wt h =
        ∑ h ∈ Finset.univ.filter (fun h : CM => h.1 0 = 0), wt h := by
      intro c
      refine Finset.sum_bij (fun h _ => shiftCM 0 (-c) h) ?_ ?_ ?_ ?_
      · intro h hh
        have hc := (Finset.mem_filter.mp hh).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change h.1 (0 + -0) + -c = 0
        rw [neg_zero, add_zero, hc, add_neg_cancel]
      · intro h₁ _ h₂ _ hEq
        apply Subtype.ext; ext x
        have hx := congrArg (fun k => k.1 x) hEq
        change h₁.1 (x + -0) + -c = h₂.1 (x + -0) + -c at hx
        simpa using hx
      · intro h hh
        have h0 := (Finset.mem_filter.mp hh).2
        refine ⟨shiftCM 0 c h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change h.1 (0 + -0) + c = c; simp [h0]
        · apply Subtype.ext; ext x
          change (h.1 ((x + -0) + -0) + c) + -c = h.1 x
          simp
      · intro h _; exact (hwt_shift 0 (-c) h).symm
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  -- Part 2: `tQ q ≡ -1 [ZMOD q]` via the `F_q^2` action
  have hpart2 : tQ q ≡ -1 [ZMOD (q : ℤ)] := by
    let G := Multiplicative (ZMod q × ZMod q)
    let _ : MulAction G CM :=
      { smul := fun g h => shiftCM (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2 h
        one_smul := fun h => by
          apply Subtype.ext; ext x; change h.1 (x + -0) + 0 = h.1 x; simp
        mul_smul := fun g₁ g₂ h => by
          apply Subtype.ext; ext x
          change h.1 (x + -((Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1)) +
            ((Multiplicative.toAdd g₁).2 + (Multiplicative.toAdd g₂).2) =
            h.1 ((x + -(Multiplicative.toAdd g₁).1) + -(Multiplicative.toAdd g₂).1) +
              (Multiplicative.toAdd g₂).2 + (Multiplicative.toAdd g₁).2
          have h1 : x + -((Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1) =
              (x + -(Multiplicative.toAdd g₁).1) + -(Multiplicative.toAdd g₂).1 := by ring
          rw [h1]; ring }
    let isAff : CM → Prop := fun h => ∃ (lam e : ZMod q), ∀ x, h.1 x = lam * x + e
    have hsplit : tauQ q =
        (∑ h ∈ Finset.univ.filter isAff, wt h) +
        (∑ h ∈ Finset.univ.filter (fun h => ¬ isAff h), wt h) := by
      change ∑ h : CM, wt h = _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isAff wt]
    have hnonaff_free : ∀ h : CM, ¬ isAff h → MulAction.stabilizer G h = ⊥ := by
      intro h hna
      ext g
      simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
      constructor
      · intro hg
        by_contra hg1
        let a := (Multiplicative.toAdd g).1
        let b := (Multiplicative.toAdd g).2
        have hstep : ∀ x : ZMod q, h.1 (x - a) + b = h.1 x := by
          intro x
          have hx : (g • h).1 x = h.1 x := congrArg (fun k => k.1 x) hg
          change h.1 (x + -a) + b = h.1 x at hx
          rwa [← sub_eq_add_neg] at hx
        have ha0 : a ≠ 0 := by
          intro ha
          have hb0 : b ≠ 0 := by
            intro hb
            apply hg1
            apply Multiplicative.toAdd.injective
            exact Prod.ext ha hb
          have h0 := hstep 0
          rw [ha, sub_zero] at h0
          have : b = 0 := by linear_combination h0
          exact hb0 this
        have hlin : ∀ k : ℕ, h.1 ((k : ZMod q) * a) = (k : ZMod q) * b + h.1 0 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hs := hstep (((k : ZMod q) + 1) * a)
            have hsub : ((k : ZMod q) + 1) * a - a = (k : ZMod q) * a := by ring
            rw [hsub, ih] at hs
            push_cast
            linear_combination -hs
        apply hna
        refine ⟨b * a⁻¹, h.1 0, fun x => ?_⟩
        let y : ZMod q := x * a⁻¹
        have hy : ((y.val : ℕ) : ZMod q) = y := ZMod.natCast_zmod_val y
        have hxa : x = ((y.val : ℕ) : ZMod q) * a := by
          rw [hy]; dsimp only [y]; field_simp [ha0]
        rw [hxa, hlin y.val, hy]
        dsimp only [y]
        field_simp [ha0]
      · rintro rfl; exact one_smul _ _
    have hnonaff_dvd : (q : ℤ) ^ 2 ∣ ∑ h ∈ Finset.univ.filter (fun h => ¬ isAff h), wt h := by
      let NA := { h : CM // ¬ isAff h }
      have hna_smul : ∀ (g : G) (h : CM), ¬ isAff h → ¬ isAff (g • h) := by
        intro g h hna ⟨lam, e, hle⟩
        apply hna
        refine ⟨lam, e - (Multiplicative.toAdd g).2 + lam * (Multiplicative.toAdd g).1, fun x => ?_⟩
        have hx := hle (x + (Multiplicative.toAdd g).1)
        change h.1 ((x + (Multiplicative.toAdd g).1) + -(Multiplicative.toAdd g).1) +
            (Multiplicative.toAdd g).2 = _ at hx
        simp only [add_neg_cancel_right] at hx
        linear_combination hx
      let _ : MulAction G NA :=
        { smul := fun g h => ⟨g • h.1, hna_smul g h.1 h.2⟩
          one_smul := fun h => Subtype.ext (one_smul _ _)
          mul_smul := fun g₁ g₂ h => Subtype.ext (mul_smul _ _ _) }
      have hsum_na : (∑ h ∈ Finset.univ.filter (fun h => ¬ isAff h), wt h) =
          ∑ h : NA, wt h.1 := by
        rw [Finset.sum_subtype (p := fun h => ¬ isAff h)
          (Finset.univ.filter (fun h => ¬ isAff h)) (fun _ => by simp)]
      rw [hsum_na]
      let orbRel := MulAction.orbitRel G NA
      have : Fintype (Quotient orbRel) := Fintype.ofFinite _
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Quotient orbRel)))
        (g := Quotient.mk orbRel) (fun _ _ => Finset.mem_univ _)]
      refine Finset.dvd_sum fun o _ => ?_
      obtain ⟨h₀, rfl⟩ := Quotient.exists_rep o
      have hconst : ∀ y ∈ Finset.univ.filter (fun y : NA => Quotient.mk orbRel y = Quotient.mk orbRel h₀),
          wt y.1 = wt h₀.1 := by
        intro y hy
        rcases Quotient.exact (Finset.mem_filter.mp hy).2 with ⟨g, hg⟩
        have hg' : g • h₀.1 = y.1 := congrArg Subtype.val hg
        rw [← hg']
        exact hwt_shift _ _ _
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_orb :
          (Finset.univ.filter (fun y : NA => Quotient.mk orbRel y = Quotient.mk orbRel h₀)).card =
          q ^ 2 := by
        have hGcard : Fintype.card G = q ^ 2 := by
          rw [Fintype.card_congr Multiplicative.toAdd]
          simp [ZMod.card, sq]
        rw [← hGcard]
        symm
        refine Finset.card_bij (fun (g : G) _ => g • h₀) ?_ ?_ ?_
        · intro g _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ⟨g, rfl⟩⟩
        · intro g₁ _ g₂ _ hEq
          have hEq' : g₁ • h₀.1 = g₂ • h₀.1 := congrArg Subtype.val hEq
          have h1 : (g₂⁻¹ * g₁) • h₀.1 = h₀.1 := by
            rw [mul_smul, hEq', inv_smul_smul]
          have h2 : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G h₀.1 := h1
          rw [hnonaff_free h₀.1 h₀.2, Subgroup.mem_bot] at h2
          calc g₁ = g₂ * (g₂⁻¹ * g₁) := (mul_inv_cancel_left g₂ g₁).symm
            _ = g₂ := by rw [h2, mul_one]
        · intro y hy
          rcases Quotient.exact (Finset.mem_filter.mp hy).2 with ⟨g, hg⟩
          exact ⟨g, Finset.mem_univ _, hg⟩
      rw [hcard_orb]
      exact dvd_mul_right _ _
    -- Affine complete maps sum to `-q`
    have haff_sum : (∑ h ∈ Finset.univ.filter isAff, wt h) = -(q : ℤ) := by
      let P := (Finset.univ : Finset (ZMod q × ZMod q)).filter (fun p => p.1 ≠ 0 ∧ p.1 ≠ 1)
      have hbij_aff : ∀ p : ZMod q × ZMod q, p.1 ≠ 1 →
          Function.Bijective (fun x : ZMod q => (p.1 * x + p.2) - x) := by
        intro p hne1
        have hsub : p.1 - 1 ≠ 0 := sub_ne_zero.mpr hne1
        have heq : (fun x : ZMod q => (p.1 * x + p.2) - x) =
            (fun y => y + p.2) ∘ (fun x => (p.1 - 1) * x) := by
          ext x; simp only [Function.comp_apply]; ring
        rw [heq]
        exact (Equiv.addRight p.2).bijective.comp (Equiv.mulLeft₀ (p.1 - 1) hsub).bijective
      have hbij : (∑ h ∈ Finset.univ.filter isAff, wt h) =
          ∑ p ∈ P, legendreSym q ((p.1 * (p.1 - 1)).val : ℤ) := by
        symm
        refine Finset.sum_bij
          (fun p hp =>
            let hne0 : p.1 ≠ 0 := (Finset.mem_filter.mp hp).2.1
            let hne1 : p.1 ≠ 1 := (Finset.mem_filter.mp hp).2.2
            ⟨(Equiv.mulLeft₀ p.1 hne0).trans (Equiv.addRight p.2), hbij_aff p hne1⟩)
          ?_ ?_ ?_ ?_
        · intro p _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, p.2, fun _ => rfl⟩
        · intro p₁ _ p₂ _ hEq
          have h0 := congrArg (fun k => k.1 0) hEq
          have h1 := congrArg (fun k => k.1 1) hEq
          change p₁.1 * 0 + p₁.2 = p₂.1 * 0 + p₂.2 at h0
          change p₁.1 * 1 + p₁.2 = p₂.1 * 1 + p₂.2 at h1
          simp only [mul_zero, zero_add, mul_one] at h0 h1
          exact Prod.ext (by linear_combination h1 - h0) h0
        · intro h hh
          rcases (Finset.mem_filter.mp hh).2 with ⟨lam, e, hle⟩
          have hne0 : lam ≠ 0 := by
            intro h0
            have h01 : (0 : ZMod q) = 1 :=
              h.1.injective (by rw [hle 0, hle 1, h0]; simp)
            exact zero_ne_one h01
          have hne1 : lam ≠ 1 := by
            intro h1
            have h01 : (0 : ZMod q) = 1 :=
              h.2.1 (by change h.1 0 - 0 = h.1 1 - 1; rw [hle 0, hle 1, h1]; ring)
            exact zero_ne_one h01
          refine ⟨(lam, e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, hne1⟩, ?_⟩
          apply Subtype.ext; ext x
          exact (hle x).symm
        · intro p hp
          have hne0 : p.1 ≠ 0 := (Finset.mem_filter.mp hp).2.1
          have hne1 : p.1 ≠ 1 := (Finset.mem_filter.mp hp).2.2
          have hsub : p.1 - 1 ≠ 0 := sub_ne_zero.mpr hne1
          dsimp only [wt]
          have hs1 : (Equiv.Perm.sign ((Equiv.mulLeft₀ p.1 hne0).trans (Equiv.addRight p.2)) : ℤ) =
              legendreSym q (p.1.val : ℤ) := by
            change (Equiv.Perm.sign (Equiv.addRight p.2 * Equiv.mulLeft₀ p.1 hne0) : ℤ) = _
            rw [map_mul, sign_addRight_eq_one hq_odd, one_mul]
            exact sign_mulLeft_eq_legendreSym hodd (Units.mk0 p.1 hne0)
          have hs2 :
              (Equiv.Perm.sign (Equiv.ofBijective
                (fun x : ZMod q =>
                  ((Equiv.mulLeft₀ p.1 hne0).trans (Equiv.addRight p.2)) x - x)
                (hbij_aff p hne1)) : ℤ) =
              legendreSym q ((p.1 - 1).val : ℤ) := by
            have heq : Equiv.ofBijective
                (fun x : ZMod q =>
                  ((Equiv.mulLeft₀ p.1 hne0).trans (Equiv.addRight p.2)) x - x)
                (hbij_aff p hne1) =
                Equiv.addRight p.2 * Equiv.mulLeft₀ (p.1 - 1) hsub := by
              apply Equiv.Perm.ext
              intro x
              change (p.1 * x + p.2) - x = (p.1 - 1) * x + p.2
              ring
            rw [heq, map_mul, sign_addRight_eq_one hq_odd, one_mul]
            exact sign_mulLeft_eq_legendreSym hodd (Units.mk0 (p.1 - 1) hsub)
          rw [hs1, hs2, legendreSym_val_mul]
      rw [hbij]
      have hP : P = (Finset.univ.filter (fun lam : ZMod q => lam ≠ 0 ∧ lam ≠ 1)) ×ˢ
          (Finset.univ : Finset (ZMod q)) := by
        ext ⟨lam, e⟩; simp [P]
      rw [hP, Finset.sum_product]
      simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
      have hjac := jacobsthal_sum (q := q) hodd (c := -1) (by simp)
      have hfull :
          ∑ lam ∈ Finset.univ.filter (fun lam : ZMod q => lam ≠ 0 ∧ lam ≠ 1),
            legendreSym q ((lam * (lam - 1)).val : ℤ) =
          ∑ lam : ZMod q, legendreSym q ((lam * (lam + -1)).val : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [sub_eq_add_neg]
        split_ifs with h
        · rfl
        · push Not at h
          by_cases h0 : lam = 0
          · subst h0
            have : ((0 : ZMod q) * (0 + -1)).val = 0 := by simp
            rw [this, Nat.cast_zero, legendreSym.at_zero]
          · have h1 := h h0; subst h1
            have : ((1 : ZMod q) * (1 + -1)).val = 0 := by simp
            rw [this, Nat.cast_zero, legendreSym.at_zero]
      rw [hfull, hjac]
      ring
    rw [hpart1, haff_sum] at hsplit
    rcases hnonaff_dvd with ⟨k, hk⟩
    rw [hk] at hsplit
    rw [Int.modEq_iff_dvd]
    refine ⟨-k, ?_⟩
    have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    apply mul_left_cancel₀ hq0
    linarith
  -- Part 3: `δ`-scaled sum equals `tauQ q`
  refine ⟨hpart1, hpart2, fun δ hδ => ?_⟩
  have hsqδ : (Equiv.Perm.sign (Equiv.mulLeft₀ δ hδ) : ℤ) *
      (Equiv.Perm.sign (Equiv.mulLeft₀ δ hδ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.mulLeft₀ δ hδ)) with h | h <;> simp [h]
  change _ = ∑ h : CM, wt h
  let scaleBij : { h : Equiv.Perm (ZMod q) // Function.Bijective (fun x => h x - δ * x) } → CM :=
    fun h =>
      ⟨h.1.trans (Equiv.mulLeft₀ δ hδ).symm, by
        have heq : (fun x : ZMod q => (h.1.trans (Equiv.mulLeft₀ δ hδ).symm) x - x) =
            (Equiv.mulLeft₀ δ hδ).symm ∘ (fun x => h.1 x - δ * x) := by
          ext x
          change δ⁻¹ * h.1 x - x = δ⁻¹ * (h.1 x - δ * x)
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
        change Function.Bijective (fun x : ZMod q => (h.1.trans (Equiv.mulLeft₀ δ hδ).symm) x - x)
        rw [heq]
        exact (Equiv.mulLeft₀ δ hδ).symm.bijective.comp h.2⟩
  refine Finset.sum_bij (fun h _ => scaleBij h) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro h₁ _ h₂ _ hEq
    apply Subtype.ext; ext x
    have hx := congrArg (fun k => k.1 x) hEq
    exact (Equiv.mulLeft₀ δ hδ).symm.injective hx
  · intro h₁ _
    refine ⟨⟨h₁.1.trans (Equiv.mulLeft₀ δ hδ), by
      change Function.Bijective (fun x : ZMod q => δ * h₁.1 x - δ * x)
      have heq : (fun x : ZMod q => δ * h₁.1 x - δ * x) =
          (Equiv.mulLeft₀ δ hδ) ∘ (fun x => h₁.1 x - x) := by
        ext x; simp [mul_sub]
      rw [heq]
      exact (Equiv.mulLeft₀ δ hδ).bijective.comp h₁.2⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext; ext x
    change δ⁻¹ * (δ * h₁.1 x) = h₁.1 x
    rw [← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
  · intro h _
    dsimp only [wt]
    have hs1 : Equiv.Perm.sign (scaleBij h).1 =
        Equiv.Perm.sign (Equiv.mulLeft₀ δ hδ) * Equiv.Perm.sign h.1 := by
      change Equiv.Perm.sign ((Equiv.mulLeft₀ δ hδ)⁻¹ * h.1) = _
      rw [map_mul, map_inv, Int.units_inv_eq_self]
    have heq2 : Equiv.ofBijective (fun x : ZMod q => (scaleBij h).1 x - x) (scaleBij h).2 =
        (Equiv.mulLeft₀ δ hδ)⁻¹ * Equiv.ofBijective (fun x => h.1 x - δ * x) h.2 := by
      apply Equiv.Perm.ext
      intro x
      change δ⁻¹ * h.1 x - x = δ⁻¹ * (h.1 x - δ * x)
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
    rw [hs1, heq2, map_mul, map_inv, Int.units_inv_eq_self]
    push_cast
    calc (Equiv.Perm.sign h.1 : ℤ) *
          (Equiv.Perm.sign (Equiv.ofBijective (fun x => h.1 x - δ * x) h.2) : ℤ)
        = ((Equiv.Perm.sign (Equiv.mulLeft₀ δ hδ) : ℤ) *
            (Equiv.Perm.sign (Equiv.mulLeft₀ δ hδ) : ℤ)) *
          ((Equiv.Perm.sign h.1 : ℤ) *
            (Equiv.Perm.sign (Equiv.ofBijective (fun x => h.1 x - δ * x) h.2) : ℤ)) := by
          rw [hsqδ, one_mul]
      _ = ((Equiv.Perm.sign (Equiv.mulLeft₀ δ hδ) : ℤ) * (Equiv.Perm.sign h.1 : ℤ)) *
          ((Equiv.Perm.sign (Equiv.mulLeft₀ δ hδ) : ℤ) *
            (Equiv.Perm.sign (Equiv.ofBijective (fun x => h.1 x - δ * x) h.2) : ℤ)) := by ring

end AlonTarsi.Proofs

/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/






/-!
# Self-Contained Proof of Drisko (1997)

Proves Drisko's congruence directly from Lean's standard axioms alone (using `lem_6_5_complete`
from `TwoQMobius.lean`):
For every odd prime `p`, `Δ_{p+1} ≡ (-1)^((p+1)/2) * p^2 [ZMOD p^3]`.
-/

namespace AlonTarsi.Proofs

open AlonTarsi
open scoped BigOperators

/-- Equivalence between `Fin (p + 1)` and `Option (ZMod p)` (`Fin.last p ↔ none`,
`Fin.castSucc i ↔ some i`). -/
private def finSuccEquivOption (p : ℕ) [NeZero p] : Fin (p + 1) ≃ Option (ZMod p) :=
  (finSuccEquivLast p).trans
    { toFun := fun s => match s with
        | Sum.inl i => some (ZMod.finEquiv p i)
        | Sum.inr () => none
      invFun := fun o => match o with
        | some x => Sum.inl ((ZMod.finEquiv p).symm x)
        | none => Sum.inr ()
      left_inv := fun s => by rcases s with i | ⟨⟩ <;> simp
      right_inv := fun o => by rcases o with _ | x <;> simp }
where
  finSuccEquivLast (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit :=
    { toFun := fun i =>
        if h : i.val < n then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
      invFun := fun s => match s with
        | Sum.inl j => ⟨j.val, by omega⟩
        | Sum.inr () => ⟨n, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val < n
        · simp [h]
        · have hi : i.val = n := by have := i.isLt; omega
          simp [h]
          exact Fin.ext hi.symm
      right_inv := fun s => by
        rcases s with j | ⟨⟩
        · simp [j.isLt]
        · simp }

/-- Lift a permutation of `ZMod p` to `Fin (p + 1)` fixing the last element. -/
private def liftZModPerm (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) :
    Equiv.Perm (Fin (p + 1)) :=
  (finSuccEquivOption p).symm.permCongr
    { toFun := fun o => o.map π
      invFun := fun o => o.map π.symm
      left_inv := fun o => by cases o <;> simp
      right_inv := fun o => by cases o <;> simp }

private lemma liftZModPerm_mul (p : ℕ) [NeZero p] (π₁ π₂ : Equiv.Perm (ZMod p)) :
    liftZModPerm p (π₁ * π₂) = liftZModPerm p π₁ * liftZModPerm p π₂ := by
  apply Equiv.ext; intro i
  unfold liftZModPerm
  simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply]
  cases finSuccEquivOption p i <;> rfl

private lemma liftZModPerm_one (p : ℕ) [NeZero p] :
    liftZModPerm p 1 = 1 := by
  apply Equiv.ext; intro i
  unfold liftZModPerm
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.Perm.coe_one]
  cases h : finSuccEquivOption p i with
  | none =>
    change (finSuccEquivOption p).symm none = i
    rw [← h, (finSuccEquivOption p).symm_apply_apply]
  | some x =>
    change (finSuccEquivOption p).symm (some x) = i
    rw [← h, (finSuccEquivOption p).symm_apply_apply]

private lemma sign_liftZModPerm (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) :
    Equiv.Perm.sign (liftZModPerm p π) = Equiv.Perm.sign π := by
  unfold liftZModPerm
  rw [Equiv.Perm.sign_permCongr]
  let emb : ZMod p ↪ Option (ZMod p) := ⟨Option.some, Option.some_injective _⟩
  let e : ZMod p ≃ Set.range emb := Equiv.ofInjective emb emb.injective
  have heq :
      ({ toFun := fun o : Option (ZMod p) => o.map π
         invFun := fun o => o.map π.symm
         left_inv := fun o => by cases o <;> simp
         right_inv := fun o => by cases o <;> simp } : Equiv.Perm (Option (ZMod p))) =
      π.extendDomain e := by
    apply Equiv.ext; intro o
    cases o with
    | none =>
      have hnot : (none : Option (ZMod p)) ∉ Set.range emb := by
        rintro ⟨x, hx⟩; cases hx
      rw [Equiv.Perm.extendDomain_apply_not_subtype π e hnot]
      rfl
    | some x =>
      have h1 : π.extendDomain e (some x) = (e (π x)).1 :=
        Equiv.Perm.extendDomain_apply_image π e x
      rw [h1]; rfl
  rw [heq, Equiv.Perm.sign_extendDomain]

/-- Sign of `x ↦ -x` on `ZMod p` for odd prime `p` is `(-1)^((p - 1) / 2)`. -/
private lemma sign_neg_zmod (p : ℕ) [NeZero p] (hp : p.Prime) (hodd : p ≠ 2) :
    Equiv.Perm.sign (Equiv.neg (ZMod p)) = (-1 : ℤˣ) ^ ((p - 1) / 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let half : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p => 0 < x.val ∧ 2 * x.val < p
  have hneg_val : ∀ x : ZMod p, x ≠ 0 → (-x).val = p - x.val := by
    intro x hx
    have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h =>
      hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
    have hpos' : 0 < (-x).val := Nat.pos_of_ne_zero fun h =>
      (neg_ne_zero.mpr hx) (by rw [← ZMod.natCast_zmod_val (-x), h, Nat.cast_zero])
    have hsum : ((-x).val + x.val) % p = 0 := by
      rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
    have hlt1 : x.val < p := x.val_lt
    have hlt2 : (-x).val < p := (-x).val_lt
    rcases Nat.dvd_of_mod_eq_zero hsum with ⟨k, hk⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · have : 2 * p ≤ p * (k + 1 + 1) := by nlinarith
      omega
  have hcard : half.card = (p - 1) / 2 := by
    have hbi : half.card = Fintype.card (Fin ((p - 1) / 2)) := by
      refine Finset.card_bij (fun x hx => ⟨x.val - 1, by
          have h := (Finset.mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        have hv : x₁.val = x₂.val := by
          have := congrArg Fin.val heq; dsimp at this; omega
        exact ZMod.val_injective p hv
      · intro j _
        have hjlt : j.val + 1 < p := by have := j.isLt; omega
        refine ⟨((j.val + 1 : ℕ) : ZMod p), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjlt]; omega
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjlt]
            have := j.isLt
            rcases hp.odd_of_ne_two hodd with ⟨k, hk⟩
            omega
        · apply Fin.ext; dsimp
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjlt]; omega
    rw [hbi, Fintype.card_fin]
  let swapOn : Finset (ZMod p) → Equiv.Perm (ZMod p) := fun s =>
    { toFun := fun x => if x ∈ s ∨ -x ∈ s then -x else x
      invFun := fun x => if x ∈ s ∨ -x ∈ s then -x else x
      left_inv := fun x => by dsimp; split_ifs with h1 h2 <;> simp_all [or_comm]
      right_inv := fun x => by dsimp; split_ifs with h1 h2 <;> simp_all [or_comm] }
  have hsub : ∀ s : Finset (ZMod p), s ⊆ half →
      Equiv.Perm.sign (swapOn s) = (-1 : ℤˣ) ^ s.card := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      have h1 : swapOn ∅ = 1 := by apply Equiv.ext; intro x; simp [swapOn]
      rw [h1, map_one, Finset.card_empty, pow_zero]
    | @insert a s ha ih =>
      have hs' : s ⊆ half := fun x hx => hs (Finset.mem_insert_of_mem hx)
      have ha_mem : a ∈ half := hs (Finset.mem_insert_self a s)
      have ha_prop := (Finset.mem_filter.mp ha_mem).2
      have ha_ne0 : a ≠ 0 := fun h => by rw [h, ZMod.val_zero] at ha_prop; omega
      have ha_ne_neg : a ≠ -a := fun h => by
        have hv := hneg_val a ha_ne0
        have := congrArg ZMod.val h
        omega
      have hneg_not_half : -a ∉ half := by
        intro hm
        have h2 := (Finset.mem_filter.mp hm).2
        have hv := hneg_val a ha_ne0
        omega
      have hmul : swapOn (insert a s) = Equiv.swap a (-a) * swapOn s := by
        apply Equiv.ext; intro x
        change (if x ∈ insert a s ∨ -x ∈ insert a s then -x else x) =
          Equiv.swap a (-a) (if x ∈ s ∨ -x ∈ s then -x else x)
        by_cases hxa : x = a
        · subst hxa
          have hnot : ¬ (x ∈ s ∨ -x ∈ s) := by
            rintro (h | h)
            · exact ha h
            · exact hneg_not_half (hs' h)
          simp [hnot]
        · by_cases hxa' : x = -a
          · subst hxa'
            have hnot : ¬ (-a ∈ s ∨ a ∈ s) := by
              rintro (h | h)
              · exact hneg_not_half (hs' h)
              · exact ha h
            simp [hnot]
          · have hneg_ne1 : -x ≠ a := fun h => hxa' (by rw [← h, neg_neg])
            have hneg_ne2 : -x ≠ -a := fun h => hxa (neg_inj.mp h)
            by_cases hxs : x ∈ s ∨ -x ∈ s
            · have hmem : x ∈ insert a s ∨ -x ∈ insert a s :=
                hxs.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
              rw [if_pos hmem, if_pos hxs, Equiv.swap_apply_of_ne_of_ne hneg_ne1 hneg_ne2]
            · have hnot : ¬ (x ∈ insert a s ∨ -x ∈ insert a s) := by
                rintro (h | h) <;> simp only [Finset.mem_insert] at h
                · rcases h with rfl | h
                  · exact hxa rfl
                  · exact hxs (Or.inl h)
                · rcases h with h | h
                  · exact hneg_ne1 h
                  · exact hxs (Or.inr h)
              rw [if_neg hnot, if_neg hxs, Equiv.swap_apply_of_ne_of_ne hxa hxa']
      rw [hmul, map_mul, Equiv.Perm.sign_swap ha_ne_neg, ih hs', Finset.card_insert_of_notMem ha,
        pow_succ, mul_comm]
  have heq : Equiv.neg (ZMod p) = swapOn half := by
    apply Equiv.ext; intro x
    change -x = if x ∈ half ∨ -x ∈ half then -x else x
    by_cases hx0 : x = 0
    · subst hx0
      have hnot : ¬ ((0 : ZMod p) ∈ half ∨ -(0 : ZMod p) ∈ half) := by
        simp [half]
      simp [hnot]
    · have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h =>
        hx0 (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
      have hvneg := hneg_val x hx0
      have hlt : x.val < p := x.val_lt
      have hmem : x ∈ half ∨ -x ∈ half := by
        by_cases h2 : 2 * x.val < p
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxpos, h2⟩)
        · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩)
          rcases hp.odd_of_ne_two hodd with ⟨k, hk⟩
          omega
      simp [hmem]
  rw [heq, hsub half (Finset.Subset.refl _), hcard]

private abbrev DriskoG (p : ℕ) := Multiplicative (ZMod p × ZMod p × ZMod p)

/-- **Drisko (1997)**: For every odd prime `p`,
`Δ_{p+1} ≡ (-1)^((p+1)/2) * p^2 [ZMOD p^3]`. -/
theorem drisko_1997_proved (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    delta (p + 1) ≡ (-1 : ℤ) ^ ((p + 1) / 2) * (p : ℤ) ^ 2 [ZMOD (p : ℤ) ^ 3] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have heven : Even (p + 1) := by
    rcases hp.odd_of_ne_two hodd with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  -- Define the translation group DriskoG p = Multiplicative ((ZMod p) × (ZMod p) × (ZMod p))
  let eOpt := finSuccEquivOption p
  let transPerm (a : ZMod p) : Equiv.Perm (Fin (p + 1)) :=
    liftZModPerm p (Equiv.addRight a)
  have htrans_one : transPerm 0 = 1 := by
    have h1 : Equiv.addRight (0 : ZMod p) = 1 := by ext x; simp
    simp [transPerm, h1, liftZModPerm_one]
  have htrans_add : ∀ a b : ZMod p, transPerm (a + b) = transPerm a * transPerm b := by
    intro a b
    have h1 : Equiv.addRight (a + b) = Equiv.addRight a * Equiv.addRight b := by
      ext x; simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight]; ring
    simp [transPerm, h1, liftZModPerm_mul]
  let gHom : DriskoG p →* Isotopy (p + 1) :=
    { toFun := fun g =>
        let t := Multiplicative.toAdd g
        (transPerm t.1, transPerm t.2.1, transPerm t.2.2)
      map_one' := by
        change (transPerm 0, transPerm 0, transPerm 0) = (1, 1, 1)
        simp [htrans_one]
      map_mul' := fun g₁ g₂ => by
        change (transPerm (_ + _), transPerm (_ + _), transPerm (_ + _)) =
          (transPerm _ * transPerm _, transPerm _ * transPerm _, transPerm _ * transPerm _)
        simp [htrans_add] }
  have hgHom_inj : Function.Injective gHom := by
    intro g₁ g₂ h
    have htrans_inj : Function.Injective transPerm := by
      intro a b hab
      have h1 := congrArg (fun σ : Equiv.Perm (Fin (p + 1)) => eOpt (σ (eOpt.symm (some 0)))) hab
      simp [transPerm, liftZModPerm, eOpt] at h1
      exact h1
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x : Isotopy (p + 1) => x.2.1) h
    have h3 := congrArg (fun x : Isotopy (p + 1) => x.2.2) h
    have ha := htrans_inj h1
    have hb := htrans_inj h2
    have hc := htrans_inj h3
    apply Multiplicative.toAdd.injective
    exact Prod.ext ha (Prod.ext hb hc)
  letI : MulAction (DriskoG p) (LatinSquare (p + 1)) := MulAction.compHom (LatinSquare (p + 1)) gHom
  -- Action of DriskoG p on LatinSquare (p + 1) preserves squareSign since p + 1 is even
  have hsign_inv : ∀ (g : DriskoG p) (L : LatinSquare (p + 1)), squareSign (g • L) = squareSign L :=
    fun g L => (eq_isotopy_proved (p + 1) (gHom g) L).2.2 heven
  -- Helper: transPerm a on eOpt.symm none and eOpt.symm (some x)
  have htrans_none : ∀ a : ZMod p, transPerm a (eOpt.symm none) = eOpt.symm none := fun a => by
    simp [transPerm, liftZModPerm, eOpt]
  have htrans_some : ∀ a x : ZMod p, transPerm a (eOpt.symm (some x)) = eOpt.symm (some (x + a)) :=
    fun a x => by simp [transPerm, liftZModPerm, eOpt]
  have htrans_symm_none : ∀ a : ZMod p, (transPerm a).symm (eOpt.symm none) = eOpt.symm none :=
    fun a => by
      apply (transPerm a).injective; rw [(transPerm a).apply_symm_apply, htrans_none]
  have htrans_symm_some : ∀ a x : ZMod p,
      (transPerm a).symm (eOpt.symm (some x)) = eOpt.symm (some (x - a)) := fun a x => by
    apply (transPerm a).injective
    rw [(transPerm a).apply_symm_apply, htrans_some, sub_add_cancel]
  -- Entry formula for g • L = L
  have hfix_iff : ∀ (a b c : ZMod p) (L : LatinSquare (p + 1)),
      Multiplicative.ofAdd (a, b, c) • L = L ↔
        (∀ r c' : Fin (p + 1),
          transPerm c (L.entry r c') = L.entry (transPerm a r) (transPerm b c')) := by
    intro a b c L
    constructor
    · intro h r c'
      have h1 := congrArg (fun M : LatinSquare (p + 1) => M.entry (transPerm a r) (transPerm b c')) h
      change transPerm c (L.entry ((transPerm a).symm (transPerm a r))
        ((transPerm b).symm (transPerm b c'))) = L.entry (transPerm a r) (transPerm b c') at h1
      simpa using h1
    · intro h
      apply LatinSquare.ext; funext r c'
      change transPerm c (L.entry ((transPerm a).symm r) ((transPerm b).symm c')) = L.entry r c'
      have h1 := h ((transPerm a).symm r) ((transPerm b).symm c')
      simpa using h1
  -- Crucial structural lemma: ANY nontrivial stabilizer element (a, b, c) has a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0!
  have hstab_nonzero : ∀ (L : LatinSquare (p + 1)) (a b c : ZMod p),
      Multiplicative.ofAdd (a, b, c) • L = L → (a, b, c) ≠ (0, 0, 0) →
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
    intro L a b c hfix hne
    have hf := (hfix_iff a b c L).mp hfix
    have htrans_fix_only_none : ∀ (x : ZMod p) (u : Fin (p + 1)),
        x ≠ 0 → transPerm x u = u → u = eOpt.symm none := by
      intro x u hx hu
      cases ho : eOpt u with
      | none => rw [← ho, eOpt.symm_apply_apply]
      | some z =>
        exfalso
        have hu' : u = eOpt.symm (some z) := by rw [← ho, eOpt.symm_apply_apply]
        rw [hu', htrans_some] at hu
        have h2 := Option.some.inj (eOpt.symm.injective hu)
        exact hx (by simpa using h2)
    have ha0 : a ≠ 0 := by
      intro ha; subst ha
      by_cases hc0 : c = 0
      · subst hc0
        have hb0 : b ≠ 0 := fun hb => hne (by simp [hb])
        -- L(r, c + b) = L(r, c) for all r, c, contradicting row injectivity!
        have h1 := hf (eOpt.symm none) (eOpt.symm (some 0))
        rw [htrans_one, htrans_some, zero_add] at h1
        have h2 := (L.row_bijective (eOpt.symm none)).1 h1
        have h3 := Option.some.inj (eOpt.symm.injective h2)
        exact hb0 h3.symm
      · -- c ≠ 0, a = 0: for EVERY r, L(r, none) is fixed by transPerm c, so L(r, none) = none!
        -- Contradicts col_bijective at none since p + 1 ≥ 2!
        have hall : ∀ r : Fin (p + 1), L.entry r (eOpt.symm none) = eOpt.symm none := by
          intro r
          have h1 := hf r (eOpt.symm none)
          rw [htrans_one, htrans_none] at h1
          exact htrans_fix_only_none c _ hc0 h1
        have h01 := (L.col_bijective (eOpt.symm none)).1
          ((hall (eOpt.symm none)).trans (hall (eOpt.symm (some 0))).symm)
        have := eOpt.symm.injective h01
        cases this
    have hb0 : b ≠ 0 := by
      intro hb; subst hb
      by_cases hc0 : c = 0
      · subst hc0
        have h1 := hf (eOpt.symm (some 0)) (eOpt.symm none)
        rw [htrans_one, htrans_some, zero_add] at h1
        have h2 := (L.col_bijective (eOpt.symm none)).1 h1
        have h3 := Option.some.inj (eOpt.symm.injective h2)
        exact ha0 h3.symm
      · have hall : ∀ c' : Fin (p + 1), L.entry (eOpt.symm none) c' = eOpt.symm none := by
          intro c'
          have h1 := hf (eOpt.symm none) c'
          rw [htrans_one, htrans_none] at h1
          exact htrans_fix_only_none c _ hc0 h1
        have h01 := (L.row_bijective (eOpt.symm none)).1
          ((hall (eOpt.symm none)).trans (hall (eOpt.symm (some 0))).symm)
        have := eOpt.symm.injective h01
        cases this
    have hc0 : c ≠ 0 := by
      intro hc; subst hc
      -- a ≠ 0, b ≠ 0, c = 0: L(none, c + b) = L(none, c) contradicts row_bijective at none!
      have h1 := hf (eOpt.symm none) (eOpt.symm (some 0))
      rw [htrans_one, htrans_none, htrans_some, zero_add] at h1
      have h2 := (L.row_bijective (eOpt.symm none)).1 h1
      have h3 := Option.some.inj (eOpt.symm.injective h2)
      exact hb0 h3.symm
    exact ⟨ha0, hb0, hc0⟩
  -- For each pair (lam, mu) ∈ (ZMod p)ˣ × (ZMod p)ˣ, define the rank-1 subgroup line L_{lam, mu}
  let lineGen (lam mu : (ZMod p)ˣ) : DriskoG p := Multiplicative.ofAdd ((1 : ZMod p), lam.1, mu.1)
  let lineSub (lam mu : (ZMod p)ˣ) : Subgroup (DriskoG p) := Subgroup.zpowers (lineGen lam mu)
  let FixLine (lam mu : (ZMod p)ˣ) : Finset (LatinSquare (p + 1)) :=
    Finset.univ.filter fun L : LatinSquare (p + 1) => lineGen lam mu • L = L
  -- Every L with nontrivial stabilizer belongs to a UNIQUE FixLine lam mu!
  have hfix_unique : ∀ L : LatinSquare (p + 1),
      (∃ g : DriskoG p, g ≠ 1 ∧ g • L = L) →
      ∃! pair : (ZMod p)ˣ × (ZMod p)ˣ, L ∈ FixLine pair.1 pair.2 := by
    intro L ⟨g, hg1, hgf⟩
    rcases hgeq : Multiplicative.toAdd g with ⟨a, b, c⟩
    have hne : (a, b, c) ≠ (0, 0, 0) := fun h =>
      hg1 (Multiplicative.toAdd.injective (by rw [hgeq, h]; rfl))
    have hg_eq : g = Multiplicative.ofAdd (a, b, c) :=
      Multiplicative.toAdd.injective (by simpa using hgeq)
    rw [hg_eq] at hgf
    obtain ⟨ha, hb, hc⟩ := hstab_nonzero L a b c hgf hne
    let lam : (ZMod p)ˣ := Units.mk0 (b * a⁻¹) (mul_ne_zero hb (inv_ne_zero ha))
    let mu : (ZMod p)ˣ := Units.mk0 (c * a⁻¹) (mul_ne_zero hc (inv_ne_zero ha))
    have hpow_gen : ∀ (k : ℕ) (x y z : ZMod p),
        (Multiplicative.ofAdd (x, y, z) : DriskoG p) ^ k =
        Multiplicative.ofAdd ((k : ZMod p) * x, (k : ZMod p) * y, (k : ZMod p) * z) := by
      intro k x y z
      induction k with
      | zero => apply Multiplicative.toAdd.injective; simp; rfl
      | succ k ih =>
        rw [pow_succ, ih]
        apply Multiplicative.toAdd.injective
        simp [Prod.mk_add_mk, add_mul, one_mul]
    have hsmul_pow : ∀ (k : ℕ) (x : DriskoG p), x • L = L → (x ^ k) • L = L := by
      intro k x hx
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, ih, hx]
    have hmem : L ∈ FixLine lam mu := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := hsmul_pow a⁻¹.val (Multiplicative.ofAdd (a, b, c)) hgf
      rw [hpow_gen, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha] at h1
      simpa [lineGen, lam, mu, mul_comm] using h1
    refine ⟨(lam, mu), hmem, fun ⟨lam', mu'⟩ hmem' => ?_⟩
    have h1 : lineGen lam mu • L = L := (Finset.mem_filter.mp hmem).2
    have h2 : lineGen lam' mu' • L = L := (Finset.mem_filter.mp hmem').2
    have hdiff : (lineGen lam' mu' * (lineGen lam mu)⁻¹) • L = L := by
      rw [mul_smul]
      have hinv : (lineGen lam mu)⁻¹ • L = L := by
        rw [inv_smul_eq_iff]; exact h1.symm
      rw [hinv, h2]
    have hdiff_eq : lineGen lam' mu' * (lineGen lam mu)⁻¹ =
        Multiplicative.ofAdd ((0 : ZMod p), lam'.1 - lam.1, mu'.1 - mu.1) := by
      apply Multiplicative.toAdd.injective
      simp [lineGen, Prod.mk_add_mk, sub_eq_add_neg]
    rw [hdiff_eq] at hdiff
    by_contra hneq
    have htuple_ne : ((0 : ZMod p), lam'.1 - lam.1, mu'.1 - mu.1) ≠ (0, 0, 0) := by
      intro heq
      apply hneq
      have hlam : lam'.1 = lam.1 := sub_eq_zero.mp (congrArg (fun x => x.2.1) heq)
      have hmu : mu'.1 = mu.1 := sub_eq_zero.mp (congrArg (fun x => x.2.2) heq)
      exact Prod.ext (Units.ext hlam) (Units.ext hmu)
    exact (hstab_nonzero L 0 (lam'.1 - lam.1) (mu'.1 - mu.1) hdiff htuple_ne).1 rfl
  -- Step 1: Orbit congruence Δ_{p+1} ≡ ∑_{lam, mu} ∑_{L ∈ FixLine lam mu} squareSign L [ZMOD p^3]
  have hcong1 : delta (p + 1) ≡
      ∑ pair : (ZMod p)ˣ × (ZMod p)ˣ, ∑ L ∈ FixLine pair.1 pair.2, (squareSign L : ℤ)
      [ZMOD (p : ℤ) ^ 3] := by
    rw [delta_eq_sum]
    let NonTriv := Finset.univ.filter fun L : LatinSquare (p + 1) => ∃ g : DriskoG p, g ≠ 1 ∧ g • L = L
    let Triv := Finset.univ.filter fun L : LatinSquare (p + 1) => ¬ (∃ g : DriskoG p, g ≠ 1 ∧ g • L = L)
    have hsplit : (∑ L : LatinSquare (p + 1), (squareSign L : ℤ)) =
        (∑ L ∈ NonTriv, (squareSign L : ℤ)) + (∑ L ∈ Triv, (squareSign L : ℤ)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hcardG : Fintype.card (DriskoG p) = p ^ 3 := by
      rw [Fintype.card_of_bijective Multiplicative.toAdd.bijective, Fintype.card_prod, Fintype.card_prod,
        ZMod.card, pow_succ, pow_two]
      ring
    -- Sum over Triv is divisible by |DriskoG p| = p^3 (every orbit in Triv has size |DriskoG p|!)
    have htriv_dvd : (p : ℤ) ^ 3 ∣ ∑ L ∈ Triv, (squareSign L : ℤ) := by
      -- Group all of LatinSquare (p+1) into orbits, restrict to orbits with trivial stabilizer
      let f : LatinSquare (p + 1) → ℤ := fun L => if L ∈ Triv then (squareSign L : ℤ) else 0
      have hfinv : ∀ g : DriskoG p, ∀ L : LatinSquare (p + 1), f (g • L) = f L := by
        intro g L
        have hmem_iff : g • L ∈ Triv ↔ L ∈ Triv := by
          simp only [Triv, Finset.mem_filter, Finset.mem_univ, true_and]
          refine not_congr ⟨?_, ?_⟩
          · rintro ⟨h, hne, hfix⟩
            refine ⟨g⁻¹ * h * g, ?_, ?_⟩
            · intro h1; apply hne
              have := congrArg (fun x => g * x * g⁻¹) h1
              simpa [mul_assoc] using this
            · rw [mul_smul, mul_smul, hfix, inv_smul_smul]
          · rintro ⟨h, hne, hfix⟩
            refine ⟨g * h * g⁻¹, ?_, ?_⟩
            · intro h1; apply hne
              have := congrArg (fun x => g⁻¹ * x * g) h1
              simpa [mul_assoc] using this
            · rw [mul_smul, mul_smul, inv_smul_smul, hfix]
        dsimp only [f]
        by_cases hL : L ∈ Triv
        · rw [if_pos (hmem_iff.mpr hL), if_pos hL, hsign_inv]
        · rw [if_neg (fun h => hL (hmem_iff.mp h)), if_neg hL]
      have hsum_f : (∑ L ∈ Triv, (squareSign L : ℤ)) = ∑ L : LatinSquare (p + 1), f L := by
        simp only [f, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum_f, sum_eq_sum_orbits f hfinv]
      refine Finset.dvd_sum fun ω _ => ?_
      set L := Quotient.out ω
      by_cases hL : L ∈ Triv
      · have hstab1 : Fintype.card (MulAction.stabilizer (DriskoG p) L) = 1 := by
          rw [Fintype.card_eq_one_iff]
          refine ⟨1, fun ⟨g, hg⟩ => Subtype.ext ?_⟩
          have hno : ¬ ∃ g : DriskoG p, g ≠ 1 ∧ g • L = L := (Finset.mem_filter.mp hL).2
          by_contra hne; exact hno ⟨g, hne, hg⟩
        have horb_eq : (Finset.univ.filter fun x : LatinSquare (p + 1) =>
            Quotient.mk (MulAction.orbitRel (DriskoG p) (LatinSquare (p + 1))) x = ω).card = p ^ 3 := by
          rw [card_orbit_fiber_eq ω]
          have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (DriskoG p) L
          rw [hstab1, mul_one, hcardG] at hmul
          exact hmul
        rw [horb_eq]
        exact dvd_mul_right _ _
      · dsimp only [f]; rw [if_neg hL, mul_zero]; exact dvd_zero _
    -- Sum over NonTriv equals ∑_{pair} ∑_{L ∈ FixLine pair} squareSign L
    have hnontriv_eq : (∑ L ∈ NonTriv, (squareSign L : ℤ)) =
        ∑ pair : (ZMod p)ˣ × (ZMod p)ˣ, ∑ L ∈ FixLine pair.1 pair.2, (squareSign L : ℤ) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext L
        simp only [NonTriv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          FixLine]
        constructor
        · intro h
          obtain ⟨pair, hpair, _⟩ := hfix_unique L h
          exact ⟨pair, (Finset.mem_filter.mp hpair).2⟩
        · rintro ⟨⟨lam, mu⟩, hL⟩
          refine ⟨lineGen lam mu, ?_, hL⟩
          intro h1
          have := congrArg (fun x => (Multiplicative.toAdd x).1) h1
          exact one_ne_zero this
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro L hL₁ hL₂
        have hex : ∃ g : DriskoG p, g ≠ 1 ∧ g • L = L :=
          ⟨lineGen p₁.1 p₁.2, fun h1 => one_ne_zero (congrArg (fun x => (Multiplicative.toAdd x).1) h1),
            (Finset.mem_filter.mp hL₁).2⟩
        obtain ⟨pair, _, huniq⟩ := hfix_unique L hex
        exact hne ((huniq p₁ hL₁).trans (huniq p₂ hL₂).symm)
    rw [hsplit, hnontriv_eq]
    have hmod : (∑ L ∈ Triv, (squareSign L : ℤ)) ≡ 0 [ZMOD (p : ℤ) ^ 3] :=
      Int.modEq_zero_iff_dvd.mpr htriv_dvd
    simpa using hmod.add_left
      (∑ pair : (ZMod p)ˣ × (ZMod p)ˣ, ∑ L ∈ FixLine pair.1 pair.2, (squareSign L : ℤ))
  -- Step 2: Rescaling shows every FixLine lam mu has the SAME signed sum as FixLine 1 1!
  have hscale_eq : ∀ lam mu : (ZMod p)ˣ,
      (∑ L ∈ FixLine lam mu, (squareSign L : ℤ)) =
      ∑ L ∈ FixLine 1 1, (squareSign L : ℤ) := by
    intro lam mu
    let scCol : Equiv.Perm (Fin (p + 1)) := liftZModPerm p (Equiv.mulLeft₀ lam.1 (Units.ne_zero lam))
    let scSym : Equiv.Perm (Fin (p + 1)) := liftZModPerm p (Equiv.mulLeft₀ mu.1 (Units.ne_zero mu))
    let ψ : Isotopy (p + 1) := (1, scCol, scSym)
    have hconj : ∀ (u : (ZMod p)ˣ) (a : ZMod p),
        liftZModPerm p (Equiv.mulLeft₀ u.1 (Units.ne_zero u)) * transPerm a *
          (liftZModPerm p (Equiv.mulLeft₀ u.1 (Units.ne_zero u)))⁻¹ =
        transPerm (u.1 * a) := by
      intro u a
      have hinv_eq : (liftZModPerm p (Equiv.mulLeft₀ u.1 (Units.ne_zero u)))⁻¹ =
          liftZModPerm p (Equiv.mulLeft₀ u.1 (Units.ne_zero u))⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        rw [← liftZModPerm_mul, mul_inv_cancel, liftZModPerm_one]
      rw [hinv_eq]
      change liftZModPerm p (Equiv.mulLeft₀ u.1 (Units.ne_zero u)) *
          liftZModPerm p (Equiv.addRight a) *
          liftZModPerm p (Equiv.mulLeft₀ u.1 (Units.ne_zero u))⁻¹ =
        liftZModPerm p (Equiv.addRight (u.1 * a))
      rw [← liftZModPerm_mul, ← liftZModPerm_mul]
      congr 1
      apply Equiv.ext; intro x
      simp only [Equiv.Perm.mul_apply, Equiv.mulLeft₀_apply, Equiv.coe_addRight]
      have hsymm : (Equiv.mulLeft₀ u.1 (Units.ne_zero u))⁻¹ x = u.1⁻¹ * x := by
        apply (Equiv.mulLeft₀ u.1 (Units.ne_zero u)).injective
        change (Equiv.mulLeft₀ u.1 (Units.ne_zero u)) ((Equiv.mulLeft₀ u.1 (Units.ne_zero u)).symm x) =
          u.1 * (u.1⁻¹ * x)
        rw [Equiv.apply_symm_apply, mul_inv_cancel_left₀ (Units.ne_zero u)]
      rw [hsymm, mul_add, mul_inv_cancel_left₀ (Units.ne_zero u)]
    have hbij : ∀ L : LatinSquare (p + 1), L ∈ FixLine 1 1 ↔ ψ • L ∈ FixLine lam mu := by
      intro L
      simp only [FixLine, Finset.mem_filter, Finset.mem_univ, true_and]
      change gHom (lineGen 1 1) • L = L ↔ gHom (lineGen lam mu) • (ψ • L) = ψ • L
      have hconj_iso : ψ * gHom (lineGen 1 1) * ψ⁻¹ = gHom (lineGen lam mu) := by
        apply Prod.ext
        · simp [ψ, gHom, lineGen]
        · apply Prod.ext
          · simpa [ψ, scCol, gHom, lineGen] using hconj lam 1
          · simpa [ψ, scSym, gHom, lineGen] using hconj mu 1
      constructor
      · intro hL
        rw [← hconj_iso, mul_smul, mul_smul, inv_smul_smul, hL]
      · intro hψL
        rw [← hconj_iso, mul_smul, mul_smul, inv_smul_smul] at hψL
        have := congrArg (ψ⁻¹ • ·) hψL
        simpa [inv_smul_smul] using this
    symm
    refine Finset.sum_bij (fun L _ => ψ • L) ?_ ?_ ?_ ?_
    · intro L hL; exact (hbij L).mp hL
    · intro L₁ _ L₂ _ h
      have := congrArg (ψ⁻¹ • ·) h
      simpa [inv_smul_smul] using this
    · intro L hL
      refine ⟨ψ⁻¹ • L, (hbij (ψ⁻¹ • L)).mpr (by simpa using hL), smul_inv_smul ψ L⟩
    · intro L _
      exact congrArg Units.val ((eq_isotopy_proved (p + 1) ψ L).2.2 heven).symm
  -- Step 3: Evaluate ∑_{L ∈ FixLine 1 1} squareSign L = p * (-1)^((p - 1)/2) * tauQ p!
  let Comp := { h : Equiv.Perm (ZMod p) // IsCompleteMap h }
  let buildLS (d₀ : ZMod p) (h : Comp) : LatinSquare (p + 1) :=
    let c₀ : ZMod p := h.1 d₀ - d₀
    let r₀ : ZMod p := h.1 d₀
    let fOpt (r c : Option (ZMod p)) : Option (ZMod p) :=
      match r, c with
      | none, none => none
      | none, some y => some (y + c₀)
      | some x, none => some (x + r₀)
      | some x, some y => if y - x = d₀ then none else some (x + h.1 (y - x))
    { entry := fun r c => eOpt.symm (fOpt (eOpt r) (eOpt c))
      row_bijective := fun r => by
        refine Finite.injective_iff_bijective.mp fun c₁ c₂ heq => ?_
        have hfeq : fOpt (eOpt r) (eOpt c₁) = fOpt (eOpt r) (eOpt c₂) := eOpt.symm.injective heq
        apply eOpt.injective
        cases hr : eOpt r with
        | none =>
          rw [hr] at hfeq
          cases hc1 : eOpt c₁ <;> cases hc2 : eOpt c₂ <;> simp [fOpt, hc1, hc2] at hfeq ⊢
          exact hfeq
        | some x =>
          rw [hr] at hfeq
          cases hc1 : eOpt c₁ with
          | none =>
            cases hc2 : eOpt c₂ with
            | none => rfl
            | some y₂ =>
              simp only [fOpt, hc1, hc2] at hfeq
              by_cases hd : y₂ - x = d₀
              · simp [hd] at hfeq
              · rw [if_neg hd] at hfeq
                have h1 := Option.some.inj hfeq
                have h2 : h.1 d₀ = h.1 (y₂ - x) := add_left_cancel h1
                exact absurd (h.1.injective h2).symm hd
          | some y₁ =>
            cases hc2 : eOpt c₂ with
            | none =>
              simp only [fOpt, hc1, hc2] at hfeq
              by_cases hd : y₁ - x = d₀
              · simp [hd] at hfeq
              · rw [if_neg hd] at hfeq
                have h1 := Option.some.inj hfeq
                have h2 : h.1 (y₁ - x) = h.1 d₀ := add_left_cancel h1
                exact absurd (h.1.injective h2) hd
            | some y₂ =>
              simp only [fOpt, hc1, hc2] at hfeq
              by_cases hd1 : y₁ - x = d₀ <;> by_cases hd2 : y₂ - x = d₀
              · congr 1; exact sub_left_inj.mp (hd1.trans hd2.symm)
              · simp [hd1, hd2] at hfeq
              · simp [hd1, hd2] at hfeq
              · rw [if_neg hd1, if_neg hd2] at hfeq
                have h1 : h.1 (y₁ - x) = h.1 (y₂ - x) := add_left_cancel (Option.some.inj hfeq)
                congr 1; exact sub_left_inj.mp (h.1.injective h1)
      col_bijective := fun c => by
        refine Finite.injective_iff_bijective.mp fun r₁ r₂ heq => ?_
        have hfeq : fOpt (eOpt r₁) (eOpt c) = fOpt (eOpt r₂) (eOpt c) := eOpt.symm.injective heq
        apply eOpt.injective
        cases hc : eOpt c with
        | none =>
          rw [hc] at hfeq
          cases hr1 : eOpt r₁ <;> cases hr2 : eOpt r₂ <;> simp [fOpt, hr1, hr2] at hfeq ⊢
          exact hfeq
        | some y =>
          rw [hc] at hfeq
          cases hr1 : eOpt r₁ with
          | none =>
            cases hr2 : eOpt r₂ with
            | none => rfl
            | some x₂ =>
              simp only [fOpt, hr1, hr2] at hfeq
              by_cases hd : y - x₂ = d₀
              · simp [hd] at hfeq
              · rw [if_neg hd] at hfeq
                have h1 := Option.some.inj hfeq
                have h2 : h.1 d₀ - d₀ = h.1 (y - x₂) - (y - x₂) := by
                  have : y + (h.1 d₀ - d₀) = y + (h.1 (y - x₂) - (y - x₂)) := by
                    calc y + (h.1 d₀ - d₀) = x₂ + h.1 (y - x₂) := h1
                      _ = y + (h.1 (y - x₂) - (y - x₂)) := by ring
                  exact add_left_cancel this
                exact absurd (h.2.1 h2).symm hd
          | some x₁ =>
            cases hr2 : eOpt r₂ with
            | none =>
              simp only [fOpt, hr1, hr2] at hfeq
              by_cases hd : y - x₁ = d₀
              · simp [hd] at hfeq
              · rw [if_neg hd] at hfeq
                have h1 := Option.some.inj hfeq
                have h2 : h.1 (y - x₁) - (y - x₁) = h.1 d₀ - d₀ := by
                  have : y + (h.1 (y - x₁) - (y - x₁)) = y + (h.1 d₀ - d₀) := by
                    calc y + (h.1 (y - x₁) - (y - x₁)) = x₁ + h.1 (y - x₁) := by ring
                      _ = y + (h.1 d₀ - d₀) := h1
                  exact add_left_cancel this
                exact absurd (h.2.1 h2) hd
            | some x₂ =>
              simp only [fOpt, hr1, hr2] at hfeq
              by_cases hd1 : y - x₁ = d₀ <;> by_cases hd2 : y - x₂ = d₀
              · congr 1
                have : y - x₁ = y - x₂ := hd1.trans hd2.symm
                exact sub_right_inj.mp this
              · simp [hd1, hd2] at hfeq
              · simp [hd1, hd2] at hfeq
              · rw [if_neg hd1, if_neg hd2] at hfeq
                have h1 := Option.some.inj hfeq
                have h2 : h.1 (y - x₁) - (y - x₁) = h.1 (y - x₂) - (y - x₂) := by
                  have : y + (h.1 (y - x₁) - (y - x₁)) = y + (h.1 (y - x₂) - (y - x₂)) := by
                    calc y + (h.1 (y - x₁) - (y - x₁)) = x₁ + h.1 (y - x₁) := by ring
                      _ = x₂ + h.1 (y - x₂) := h1
                      _ = y + (h.1 (y - x₂) - (y - x₂)) := by ring
                  exact add_left_cancel this
                congr 1; exact sub_right_inj.mp (h.2.1 h2) }
  have hbuild_mem : ∀ (d₀ : ZMod p) (h : Comp), buildLS d₀ h ∈ FixLine 1 1 := by
    intro d₀ h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [show lineGen 1 1 = Multiplicative.ofAdd ((1 : ZMod p), (1 : ZMod p), (1 : ZMod p)) from rfl,
      hfix_iff]
    intro r c
    cases hr : eOpt r with
    | none =>
      have hr' : r = eOpt.symm none := by rw [← hr, eOpt.symm_apply_apply]
      subst hr'
      cases hc : eOpt c with
      | none =>
        have hc' : c = eOpt.symm none := by rw [← hc, eOpt.symm_apply_apply]
        subst hc'; simp [buildLS, htrans_none, eOpt]
      | some y =>
        have hc' : c = eOpt.symm (some y) := by rw [← hc, eOpt.symm_apply_apply]
        subst hc'; simp [buildLS, htrans_none, htrans_some, eOpt]; ring
    | some x =>
      have hr' : r = eOpt.symm (some x) := by rw [← hr, eOpt.symm_apply_apply]
      subst hr'
      cases hc : eOpt c with
      | none =>
        have hc' : c = eOpt.symm none := by rw [← hc, eOpt.symm_apply_apply]
        subst hc'; simp [buildLS, htrans_none, htrans_some, eOpt]; ring
      | some y =>
        have hc' : c = eOpt.symm (some y) := by rw [← hc, eOpt.symm_apply_apply]
        subst hc'
        have hsub : y + 1 - (x + 1) = y - x := by ring
        simp only [buildLS, htrans_some, Equiv.apply_symm_apply, hsub]
        split_ifs with hd
        · exact htrans_none 1
        · rw [htrans_some]; congr 2; ring
  have hbuild_sign : ∀ (d₀ : ZMod p) (h : Comp),
      (squareSign (buildLS d₀ h) : ℤ) =
      (-1 : ℤ) ^ ((p - 1) / 2) * (Equiv.Perm.sign h.1 : ℤ) *
        (Equiv.Perm.sign (Equiv.ofBijective (fun x => h.1 x - x) h.2) : ℤ) := by
    intro d₀ h
    set L := buildLS d₀ h
    have hL_fix : lineGen 1 1 • L = L := (Finset.mem_filter.mp (hbuild_mem d₀ h)).2
    have hL_pow : ∀ k : ℕ, (lineGen 1 1 ^ k) • L = L := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, ih, hL_fix]
    have htrans_sign : ∀ a : ZMod p, Equiv.Perm.sign (transPerm a) = 1 := by
      intro a
      rw [show transPerm a = liftZModPerm p (Equiv.addRight a) from rfl, sign_liftZModPerm]
      exact (lem_6_4_signs p hodd).2.2.1 a
    have hgen_pow : ∀ x : ZMod p,
        gHom (lineGen 1 1 ^ x.val) = (transPerm x, transPerm x, transPerm x) := by
      intro x
      have h1 : ∀ k : ℕ, gHom (lineGen 1 1 ^ k) =
          (transPerm (k : ZMod p), transPerm (k : ZMod p), transPerm (k : ZMod p)) := by
        intro k; induction k with
        | zero =>
          rw [pow_zero, map_one, Nat.cast_zero, htrans_one]; rfl
        | succ k ih =>
          rw [pow_succ, map_mul, ih]
          change (transPerm (k : ZMod p) * transPerm 1, transPerm (k : ZMod p) * transPerm 1,
            transPerm (k : ZMod p) * transPerm 1) = _
          simp [← htrans_add]
      rw [h1 x.val, ZMod.natCast_zmod_val]
    -- All rows (some x) have the same sign as row (some 0)
    have hrow_const : ∀ x : ZMod p,
        Equiv.Perm.sign (rowPerm L (eOpt.symm (some x))) =
        Equiv.Perm.sign (rowPerm L (eOpt.symm (some 0))) := by
      intro x
      have h1 : rowPerm ((gHom (lineGen 1 1 ^ x.val)) • L) (transPerm x (eOpt.symm (some 0))) =
          transPerm x * rowPerm L (eOpt.symm (some 0)) * (transPerm x)⁻¹ := by
        have hsm := rowPerm_smul (gHom (lineGen 1 1 ^ x.val)) L (eOpt.symm (some 0))
        simpa [hgen_pow x] using hsm
      have hfix' : (gHom (lineGen 1 1 ^ x.val)) • L = L := hL_pow x.val
      rw [hfix', htrans_some, zero_add] at h1
      rw [h1, map_mul, map_mul, map_inv, htrans_sign, one_mul, inv_one, mul_one]
    -- Row (none) is a translation, so sign = 1
    have hrow_none : Equiv.Perm.sign (rowPerm L (eOpt.symm none)) = 1 := by
      have heq : rowPerm L (eOpt.symm none) = transPerm (h.1 d₀ - d₀) := by
        apply Equiv.ext; intro c
        cases hc : eOpt c with
        | none =>
          have hc' : c = eOpt.symm none := by rw [← hc, eOpt.symm_apply_apply]
          subst hc'; simp [rowPerm, L, buildLS, htrans_none, eOpt]
        | some y =>
          have hc' : c = eOpt.symm (some y) := by rw [← hc, eOpt.symm_apply_apply]
          subst hc'; simp [rowPerm, L, buildLS, htrans_some, eOpt]
      rw [heq, htrans_sign]
    -- Row (some 0) = swap none (some (h d₀)) * liftZModPerm p h.1
    have hrow_zero : Equiv.Perm.sign (rowPerm L (eOpt.symm (some 0))) = -Equiv.Perm.sign h.1 := by
      let sw : Equiv.Perm (Fin (p + 1)) := Equiv.swap (eOpt.symm none) (eOpt.symm (some (h.1 d₀)))
      have hne_sw : eOpt.symm none ≠ eOpt.symm (some (h.1 d₀)) := fun heq => by
        have := eOpt.symm.injective heq; cases this
      have heq : rowPerm L (eOpt.symm (some 0)) = sw * liftZModPerm p h.1 := by
        apply Equiv.ext; intro c
        cases hc : eOpt c with
        | none =>
          have hc' : c = eOpt.symm none := by rw [← hc, eOpt.symm_apply_apply]
          subst hc'
          simp only [rowPerm, Equiv.ofBijective_apply, L, buildLS, Equiv.apply_symm_apply,
            Equiv.Perm.mul_apply, liftZModPerm, Equiv.permCongr_apply, Equiv.symm_symm,
            Equiv.coe_fn_mk, Option.map_none, eOpt, zero_add]
          simp [sw, eOpt]
        | some y =>
          have hc' : c = eOpt.symm (some y) := by rw [← hc, eOpt.symm_apply_apply]
          subst hc'
          simp only [rowPerm, Equiv.ofBijective_apply, L, buildLS, Equiv.apply_symm_apply,
            Equiv.Perm.mul_apply, liftZModPerm, Equiv.permCongr_apply, Equiv.symm_symm,
            Equiv.coe_fn_mk, Option.map_some, eOpt, sub_zero, zero_add]
          by_cases hd : y = d₀
          · subst hd; simp [sw, eOpt]
          · have h1 : eOpt.symm (some (h.1 y)) ≠ eOpt.symm none := fun eq => by
              have := eOpt.symm.injective eq; cases this
            have h2 : eOpt.symm (some (h.1 y)) ≠ eOpt.symm (some (h.1 d₀)) := fun eq =>
              hd (h.1.injective (Option.some.inj (eOpt.symm.injective eq)))
            simp [hd, sw, eOpt, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [heq, map_mul, Equiv.Perm.sign_swap hne_sw, sign_liftZModPerm, neg_one_mul]
    -- All columns (some y) have the same sign as column (some 0)
    have hcol_const : ∀ y : ZMod p,
        Equiv.Perm.sign (colPerm L (eOpt.symm (some y))) =
        Equiv.Perm.sign (colPerm L (eOpt.symm (some 0))) := by
      intro y
      have h1 : colPerm ((gHom (lineGen 1 1 ^ y.val)) • L) (transPerm y (eOpt.symm (some 0))) =
          transPerm y * colPerm L (eOpt.symm (some 0)) * (transPerm y)⁻¹ := by
        have hsm := colPerm_smul (gHom (lineGen 1 1 ^ y.val)) L (eOpt.symm (some 0))
        simpa [hgen_pow y] using hsm
      have hfix' : (gHom (lineGen 1 1 ^ y.val)) • L = L := hL_pow y.val
      rw [hfix', htrans_some, zero_add] at h1
      rw [h1, map_mul, map_mul, map_inv, htrans_sign, one_mul, inv_one, mul_one]
    -- Column (none) is a translation, so sign = 1
    have hcol_none : Equiv.Perm.sign (colPerm L (eOpt.symm none)) = 1 := by
      have heq : colPerm L (eOpt.symm none) = transPerm (h.1 d₀) := by
        apply Equiv.ext; intro r
        cases hr : eOpt r with
        | none =>
          have hr' : r = eOpt.symm none := by rw [← hr, eOpt.symm_apply_apply]
          subst hr'; simp [colPerm, L, buildLS, htrans_none, eOpt]
        | some x =>
          have hr' : r = eOpt.symm (some x) := by rw [← hr, eOpt.symm_apply_apply]
          subst hr'; simp [colPerm, L, buildLS, htrans_some, eOpt]
      rw [heq, htrans_sign]
    -- Column (some 0) = swap none (some (h d₀ - d₀)) * liftZModPerm p (h' * neg)
    let h' : Equiv.Perm (ZMod p) := Equiv.ofBijective (fun x => h.1 x - x) h.2
    have hcol_zero : Equiv.Perm.sign (colPerm L (eOpt.symm (some 0))) =
        -Equiv.Perm.sign h' * (-1 : ℤˣ) ^ ((p - 1) / 2) := by
      let sw : Equiv.Perm (Fin (p + 1)) := Equiv.swap (eOpt.symm none) (eOpt.symm (some (h' d₀)))
      have hne_sw : eOpt.symm none ≠ eOpt.symm (some (h' d₀)) := fun heq => by
        have := eOpt.symm.injective heq; cases this
      have heq : colPerm L (eOpt.symm (some 0)) = sw * liftZModPerm p (h' * Equiv.neg (ZMod p)) := by
        apply Equiv.ext; intro r
        cases hr : eOpt r with
        | none =>
          have hr' : r = eOpt.symm none := by rw [← hr, eOpt.symm_apply_apply]
          subst hr'
          simp only [colPerm, Equiv.ofBijective_apply, L, buildLS, Equiv.apply_symm_apply,
            Equiv.Perm.mul_apply, liftZModPerm, Equiv.permCongr_apply, Equiv.symm_symm,
            Equiv.coe_fn_mk, Option.map_none, eOpt, zero_add]
          simp only [sw, eOpt, Equiv.swap_apply_left, h']; rfl
        | some x =>
          have hr' : r = eOpt.symm (some x) := by rw [← hr, eOpt.symm_apply_apply]
          subst hr'
          simp only [colPerm, Equiv.ofBijective_apply, L, buildLS, Equiv.apply_symm_apply,
            Equiv.Perm.mul_apply, liftZModPerm, Equiv.permCongr_apply, Equiv.symm_symm,
            Equiv.coe_fn_mk, Option.map_some, Equiv.neg_apply, eOpt]
          have hsub0 : (0 : ZMod p) - x = -x := zero_sub x
          have hval : x + h.1 (-x) = h' (-x) := by
            change x + h.1 (-x) = h.1 (-x) - (-x); ring
          rw [hsub0, hval]
          by_cases hd : -x = d₀
          · rw [if_pos hd, hd]; simp [sw, eOpt]
          · have h1 : eOpt.symm (some (h' (-x))) ≠ eOpt.symm none := fun eq => by
              have := eOpt.symm.injective eq; cases this
            have h2 : eOpt.symm (some (h' (-x))) ≠ eOpt.symm (some (h' d₀)) := fun eq =>
              hd (h'.injective (Option.some.inj (eOpt.symm.injective eq)))
            rw [if_neg hd]
            simpa [sw, eOpt] using (Equiv.swap_apply_of_ne_of_ne h1 h2).symm
      rw [heq, map_mul, Equiv.Perm.sign_swap hne_sw, sign_liftZModPerm, map_mul,
        sign_neg_zmod p hp hodd, neg_one_mul, neg_mul]
    -- Multiply all row signs and column signs!
    have hunit_pow : ∀ u : ℤˣ, u ^ p = u := by
      intro u
      rcases hp.odd_of_ne_two hodd with ⟨k, hk⟩
      rw [hk, pow_succ, pow_mul]
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    have hrowSign : rowSign L = -Equiv.Perm.sign h.1 := by
      unfold rowSign
      rw [← Equiv.prod_comp eOpt.symm (fun r => Equiv.Perm.sign (rowPerm L r)),
        Fintype.prod_option, hrow_none, one_mul]
      simp_rw [hrow_const, Finset.prod_const, Finset.card_univ, ZMod.card, hrow_zero]
      exact hunit_pow _
    have hcolSign : colSign L = -Equiv.Perm.sign h' * (-1 : ℤˣ) ^ ((p - 1) / 2) := by
      unfold colSign
      rw [← Equiv.prod_comp eOpt.symm (fun c => Equiv.Perm.sign (colPerm L c)),
        Fintype.prod_option, hcol_none, one_mul]
      simp_rw [hcol_const, Finset.prod_const, Finset.card_univ, ZMod.card, hcol_zero]
      exact hunit_pow _
    unfold squareSign
    rw [hrowSign, hcolSign]
    push_cast
    ring
  -- Bijection ZMod p × Comp ≃ FixLine 1 1 via buildLS!
  have hsum_11 : (∑ L ∈ FixLine 1 1, (squareSign L : ℤ)) =
      (p : ℤ) * (-1 : ℤ) ^ ((p - 1) / 2) * tauQ p := by
    have hbij : (∑ L ∈ FixLine 1 1, (squareSign L : ℤ)) =
        ∑ x : ZMod p × Comp, (squareSign (buildLS x.1 x.2) : ℤ) := by
      symm
      refine Finset.sum_bij (fun x _ => buildLS x.1 x.2) ?_ ?_ ?_ ?_
      · intro x _; exact hbuild_mem x.1 x.2
      · intro ⟨d₁, h₁⟩ _ ⟨d₂, h₂⟩ _ heq
        have hd : d₁ = d₂ := by
          have h1 := congrArg (fun M : LatinSquare (p + 1) => eOpt (M.entry (eOpt.symm (some 0)) (eOpt.symm (some d₁)))) heq
          simp only [buildLS, Equiv.apply_symm_apply, sub_zero, ↓reduceIte] at h1
          by_contra hne
          rw [if_neg hne] at h1
          cases h1
        subst hd
        refine Prod.ext rfl (Subtype.ext (Equiv.ext fun d => ?_))
        by_cases hdd : d = d₁
        · subst hdd
          have h1 := congrArg (fun M : LatinSquare (p + 1) => eOpt (M.entry (eOpt.symm (some 0)) (eOpt.symm none))) heq
          simp only [buildLS, Equiv.apply_symm_apply, zero_add] at h1
          exact Option.some.inj h1
        · have h1 := congrArg (fun M : LatinSquare (p + 1) => eOpt (M.entry (eOpt.symm (some 0)) (eOpt.symm (some d)))) heq
          simp only [buildLS, Equiv.apply_symm_apply, sub_zero, if_neg hdd, zero_add] at h1
          exact Option.some.inj h1
      · intro L hL
        have hfix := (hfix_iff 1 1 1 L).mp (Finset.mem_filter.mp hL).2
        have hfix_t : ∀ t : ZMod p, ∀ r c : Fin (p + 1),
            transPerm t (L.entry r c) = L.entry (transPerm t r) (transPerm t c) := by
          intro t
          have h1 : ∀ k : ℕ, ∀ r c : Fin (p + 1),
              transPerm (k : ZMod p) (L.entry r c) =
              L.entry (transPerm (k : ZMod p) r) (transPerm (k : ZMod p) c) := by
            intro k; induction k with
            | zero => intro r c; simp [htrans_one]
            | succ k ih =>
              intro r c
              rw [Nat.cast_succ, htrans_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                Equiv.Perm.mul_apply, hfix, ih]
          simpa [ZMod.natCast_zmod_val] using h1 t.val
        -- L(none, none) must be none (since fixed by transPerm 1)
        have hnn : L.entry (eOpt.symm none) (eOpt.symm none) = eOpt.symm none := by
          have h1 := hfix (eOpt.symm none) (eOpt.symm none)
          rw [htrans_none] at h1
          cases ho : eOpt (L.entry (eOpt.symm none) (eOpt.symm none)) with
          | none => exact eOpt.injective (ho.trans (eOpt.apply_symm_apply none).symm)
          | some z =>
            exfalso
            have hu : L.entry (eOpt.symm none) (eOpt.symm none) = eOpt.symm (some z) := by
              rw [← ho, eOpt.symm_apply_apply]
            rw [hu, htrans_some] at h1
            have := Option.some.inj (eOpt.symm.injective h1)
            simp at this
        -- Extract r₀, c₀, d₀
        have hr0_ne : eOpt (L.entry (eOpt.symm (some 0)) (eOpt.symm none)) ≠ none := by
          intro h0
          have heq' : L.entry (eOpt.symm (some 0)) (eOpt.symm none) = eOpt.symm none :=
            eOpt.injective (h0.trans (eOpt.apply_symm_apply none).symm)
          have := (L.col_bijective (eOpt.symm none)).1 (heq'.trans hnn.symm)
          have := eOpt.symm.injective this; cases this
        obtain ⟨r₀, hr₀⟩ := Option.ne_none_iff_exists'.mp hr0_ne
        have hc0_ne : eOpt (L.entry (eOpt.symm none) (eOpt.symm (some 0))) ≠ none := by
          intro h0
          have heq' : L.entry (eOpt.symm none) (eOpt.symm (some 0)) = eOpt.symm none :=
            eOpt.injective (h0.trans (eOpt.apply_symm_apply none).symm)
          have := (L.row_bijective (eOpt.symm none)).1 (heq'.trans hnn.symm)
          have := eOpt.symm.injective this; cases this
        obtain ⟨c₀, hc₀⟩ := Option.ne_none_iff_exists'.mp hc0_ne
        -- Find d₀ such that L(some 0, some d₀) = none
        obtain ⟨col_d, hcol_d⟩ := (L.row_bijective (eOpt.symm (some 0))).2 (eOpt.symm none)
        have hd_ne : eOpt col_d ≠ none := by
          intro h0
          have hc' : col_d = eOpt.symm none := by rw [← h0, eOpt.symm_apply_apply]
          rw [hc'] at hcol_d
          have := congrArg eOpt hcol_d
          rw [hr₀, eOpt.apply_symm_apply] at this; cases this
        obtain ⟨d₀, hd₀⟩ := Option.ne_none_iff_exists'.mp hd_ne
        have hL_d0 : L.entry (eOpt.symm (some 0)) (eOpt.symm (some d₀)) = eOpt.symm none := by
          have : col_d = eOpt.symm (some d₀) := by rw [← hd₀, eOpt.symm_apply_apply]
          rwa [← this]
        -- Define h : ZMod p → ZMod p by h(d₀) = r₀ and for d ≠ d₀, some (h d) = eOpt (L(some 0, some d))
        have hrow0_some : ∀ d : ZMod p, d ≠ d₀ →
            ∃ y : ZMod p, eOpt (L.entry (eOpt.symm (some 0)) (eOpt.symm (some d))) = some y := by
          intro d hd
          apply Option.ne_none_iff_exists'.mp
          intro h0
          have heq' : L.entry (eOpt.symm (some 0)) (eOpt.symm (some d)) = eOpt.symm none := by
            rw [← h0, eOpt.symm_apply_apply]
          have := (L.row_bijective (eOpt.symm (some 0))).1 (heq'.trans hL_d0.symm)
          exact hd (Option.some.inj (eOpt.symm.injective this))
        let hfun : ZMod p → ZMod p := fun d =>
          if hd : d = d₀ then r₀ else (hrow0_some d hd).choose
        have hhfun_spec : ∀ d : ZMod p, d ≠ d₀ →
            L.entry (eOpt.symm (some 0)) (eOpt.symm (some d)) = eOpt.symm (some (hfun d)) := by
          intro d hd
          have h1 := (hrow0_some d hd).choose_spec
          have h2 : hfun d = (hrow0_some d hd).choose := dif_neg hd
          rw [h2, ← h1, eOpt.symm_apply_apply]
        have hhfun_inj : Function.Injective hfun := by
          intro d₁ d₂ heq'
          by_cases h1 : d₁ = d₀ <;> by_cases h2 : d₂ = d₀
          · exact h1.trans h2.symm
          · exfalso
            have hr1 : L.entry (eOpt.symm (some 0)) (eOpt.symm none) = eOpt.symm (some r₀) := by
              rw [← hr₀, eOpt.symm_apply_apply]
            have hr2 := hhfun_spec d₂ h2
            have heq'' : r₀ = hfun d₂ := by rwa [show hfun d₁ = r₀ from dif_pos h1] at heq'
            rw [← heq'', ← hr1] at hr2
            have := (L.row_bijective (eOpt.symm (some 0))).1 hr2
            have := eOpt.symm.injective this; cases this
          · exfalso
            have hr1 : L.entry (eOpt.symm (some 0)) (eOpt.symm none) = eOpt.symm (some r₀) := by
              rw [← hr₀, eOpt.symm_apply_apply]
            have hr2 := hhfun_spec d₁ h1
            have heq'' : hfun d₁ = r₀ := by rwa [show hfun d₂ = r₀ from dif_pos h2] at heq'
            rw [heq'', ← hr1] at hr2
            have := (L.row_bijective (eOpt.symm (some 0))).1 hr2
            have := eOpt.symm.injective this; cases this
          · have hr1 := hhfun_spec d₁ h1
            have hr2 := hhfun_spec d₂ h2
            rw [heq', ← hr2] at hr1
            exact Option.some.inj (eOpt.symm.injective ((L.row_bijective (eOpt.symm (some 0))).1 hr1))
        let hPerm : Equiv.Perm (ZMod p) :=
          Equiv.ofBijective hfun (Finite.injective_iff_bijective.mp hhfun_inj)
        -- Check complete map property & c₀ = r₀ - d₀!
        have hcol0_val : ∀ d : ZMod p, d ≠ d₀ →
            L.entry (eOpt.symm (some (-d))) (eOpt.symm (some 0)) = eOpt.symm (some (hfun d - d)) := by
          intro d hd
          have h1 := hfix_t (-d) (eOpt.symm (some 0)) (eOpt.symm (some d))
          rw [hhfun_spec d hd, htrans_some, htrans_some, htrans_some, zero_add, add_neg_cancel] at h1
          simpa [sub_eq_add_neg] using h1.symm
        have hdiff_inj : Function.Injective (fun d : ZMod p => hfun d - d) := by
          have hdiff_ne : ∀ d₁ d₂ : ZMod p, d₁ ≠ d₀ → d₂ ≠ d₀ →
              hfun d₁ - d₁ = hfun d₂ - d₂ → d₁ = d₂ := by
            intro d₁ d₂ hd1 hd2 heq'
            have h1 := hcol0_val d₁ hd1
            have h2 := hcol0_val d₂ hd2
            rw [heq', ← h2] at h1
            have h3 := (L.col_bijective (eOpt.symm (some 0))).1 h1
            exact neg_inj.mp (Option.some.inj (eOpt.symm.injective h3))
          -- Sum of (hfun d - d) over all d ∈ ZMod p is 0, and over d ≠ d₀ is ∑_{y ≠ c₀} y = -c₀!
          have hsum_all : ∑ d : ZMod p, (hfun d - d) = 0 := by
            have h1 : ∑ d : ZMod p, hfun d = ∑ d : ZMod p, d :=
              Fintype.sum_equiv hPerm _ _ (fun _ => rfl)
            rw [Finset.sum_sub_distrib, h1, sub_self]
          have hmiss : ∀ d : ZMod p, d ≠ d₀ → hfun d - d ≠ c₀ := by
            intro d hd heq'
            have h1 := hcol0_val d hd
            have h2 : L.entry (eOpt.symm none) (eOpt.symm (some 0)) = eOpt.symm (some c₀) := by
              rw [← hc₀, eOpt.symm_apply_apply]
            rw [heq', ← h2] at h1
            have := (L.col_bijective (eOpt.symm (some 0))).1 h1
            have := eOpt.symm.injective this; cases this
          have hc0_eq : hfun d₀ - d₀ = c₀ := by
            have himg : (Finset.univ.erase d₀).image (fun d => hfun d - d) = Finset.univ.erase c₀ := by
              apply Finset.eq_of_subset_of_card_le
              · intro y hy
                rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
                exact Finset.mem_erase.mpr ⟨hmiss d (Finset.mem_erase.mp hd).1, Finset.mem_univ _⟩
              · rw [Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ h =>
                    hdiff_ne d₁ d₂ (Finset.mem_erase.mp hd₁).1 (Finset.mem_erase.mp hd₂).1 h),
                  Finset.card_erase_of_mem (Finset.mem_univ d₀),
                  Finset.card_erase_of_mem (Finset.mem_univ c₀)]
            have hsum_erase : ∑ d ∈ Finset.univ.erase d₀, (hfun d - d) =
                ∑ y ∈ Finset.univ.erase c₀, y := by
              rw [← himg, Finset.sum_image (fun d₁ hd₁ d₂ hd₂ h =>
                hdiff_ne d₁ d₂ (Finset.mem_erase.mp hd₁).1 (Finset.mem_erase.mp hd₂).1 h)]
            have h1 := Finset.add_sum_erase Finset.univ (fun d : ZMod p => hfun d - d) (Finset.mem_univ d₀)
            have h2 := Finset.add_sum_erase Finset.univ (fun y : ZMod p => y) (Finset.mem_univ c₀)
            have hsum_zmod : ∑ y : ZMod p, y = 0 := by
              have hneg : ∑ y : ZMod p, (-y) = ∑ y : ZMod p, y :=
                Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)
              rw [Finset.sum_neg_distrib] at hneg
              have h2s : (2 : ZMod p) * ∑ y : ZMod p, y = 0 := by
                calc (2 : ZMod p) * ∑ y : ZMod p, y
                    = (∑ y : ZMod p, y) + (∑ y : ZMod p, y) := two_mul _
                  _ = -(∑ y : ZMod p, y) + (∑ y : ZMod p, y) := by rw [hneg]
                  _ = 0 := neg_add_cancel _
              have h2ne : (2 : ZMod p) ≠ 0 := by
                intro h20
                have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
                have hle := Nat.le_of_dvd (by norm_num) hdvd
                have := hp.two_le; omega
              exact (mul_eq_zero.mp h2s).resolve_left h2ne
            rw [hsum_all] at h1
            rw [hsum_zmod, ← hsum_erase] at h2
            linear_combination h1 - h2
          intro d₁ d₂ heq'
          dsimp only at heq'
          by_cases h1 : d₁ = d₀ <;> by_cases h2 : d₂ = d₀
          · exact h1.trans h2.symm
          · exfalso; rw [h1, hc0_eq] at heq'; exact hmiss d₂ h2 heq'.symm
          · exfalso; rw [h2, hc0_eq] at heq'; exact hmiss d₁ h1 heq'
          · exact hdiff_ne d₁ d₂ h1 h2 heq'
        have hcomp : IsCompleteMap hPerm := Finite.injective_iff_bijective.mp hdiff_inj
        refine ⟨(d₀, ⟨hPerm, hcomp⟩), Finset.mem_univ _, ?_⟩
        -- Verify buildLS d₀ ⟨hPerm, hcomp⟩ = L entrywise!
        have hc0_eq : hPerm d₀ - d₀ = c₀ := by
          -- Re-derive quickly: if hPerm d₀ - d₀ ≠ c₀, then c₀ = hPerm d - d for some d ≠ d₀, impossible!
          obtain ⟨d, hd⟩ := hcomp.2 c₀
          by_cases hdd : d = d₀
          · rwa [← hdd]
          · exfalso
            have h1 := hcol0_val d hdd
            have h2 : L.entry (eOpt.symm none) (eOpt.symm (some 0)) = eOpt.symm (some c₀) := by
              rw [← hc₀, eOpt.symm_apply_apply]
            have hd' : hfun d - d = c₀ := hd
            rw [hd', ← h2] at h1
            have := (L.col_bijective (eOpt.symm (some 0))).1 h1
            have := eOpt.symm.injective this; cases this
        apply LatinSquare.ext; funext r c
        cases hr : eOpt r with
        | none =>
          have hr' : r = eOpt.symm none := by rw [← hr, eOpt.symm_apply_apply]
          subst hr'
          cases hc : eOpt c with
          | none =>
            have hc' : c = eOpt.symm none := by rw [← hc, eOpt.symm_apply_apply]
            subst hc'; simpa [buildLS, eOpt] using hnn.symm
          | some y =>
            have hc' : c = eOpt.symm (some y) := by rw [← hc, eOpt.symm_apply_apply]
            subst hc'
            have h1 := hfix_t y (eOpt.symm none) (eOpt.symm (some 0))
            have h2 : L.entry (eOpt.symm none) (eOpt.symm (some 0)) = eOpt.symm (some c₀) := by
              rw [← hc₀, eOpt.symm_apply_apply]
            rw [h2, htrans_none, htrans_some, htrans_some, zero_add] at h1
            simp only [buildLS, Equiv.apply_symm_apply, hc0_eq]
            rw [← h1]; congr 2; ring
        | some x =>
          have hr' : r = eOpt.symm (some x) := by rw [← hr, eOpt.symm_apply_apply]
          subst hr'
          cases hc : eOpt c with
          | none =>
            have hc' : c = eOpt.symm none := by rw [← hc, eOpt.symm_apply_apply]
            subst hc'
            have h1 := hfix_t x (eOpt.symm (some 0)) (eOpt.symm none)
            have h2 : L.entry (eOpt.symm (some 0)) (eOpt.symm none) = eOpt.symm (some r₀) := by
              rw [← hr₀, eOpt.symm_apply_apply]
            rw [h2, htrans_none, htrans_some, htrans_some, zero_add] at h1
            have hr0_eq : hPerm d₀ = r₀ := dif_pos rfl
            simp only [buildLS, Equiv.apply_symm_apply, hr0_eq]
            rw [← h1]; congr 2; ring
          | some y =>
            have hc' : c = eOpt.symm (some y) := by rw [← hc, eOpt.symm_apply_apply]
            subst hc'
            have h1 := hfix_t x (eOpt.symm (some 0)) (eOpt.symm (some (y - x)))
            rw [htrans_some, htrans_some, zero_add, sub_add_cancel] at h1
            simp only [buildLS, Equiv.apply_symm_apply]
            by_cases hd : y - x = d₀
            · rw [if_pos hd, ← h1, hd, hL_d0, htrans_none]
            · rw [if_neg hd, ← h1, hhfun_spec (y - x) hd, htrans_some]
              change eOpt.symm (some (x + hfun (y - x))) = eOpt.symm (some (hfun (y - x) + x))
              congr 2; ring
      · intro _ _; rfl
    rw [hbij, Fintype.sum_prod_type]
    simp_rw [hbuild_sign]
    have hinner : ∀ d₀ : ZMod p,
        (∑ h : Comp, (-1 : ℤ) ^ ((p - 1) / 2) * (Equiv.Perm.sign h.1 : ℤ) *
          (Equiv.Perm.sign (Equiv.ofBijective (fun x => h.1 x - x) h.2) : ℤ)) =
        (-1 : ℤ) ^ ((p - 1) / 2) * tauQ p := by
      intro _
      unfold tauQ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    have hsum_d : (∑ d₀ : ZMod p, ∑ h : Comp,
        (-1 : ℤ) ^ ((p - 1) / 2) * (Equiv.Perm.sign h.1 : ℤ) *
          (Equiv.Perm.sign (Equiv.ofBijective (fun x => h.1 x - x) h.2) : ℤ)) =
        ∑ _d₀ : ZMod p, (-1 : ℤ) ^ ((p - 1) / 2) * tauQ p :=
      Finset.sum_congr rfl fun d₀ _ => hinner d₀
    rw [hsum_d, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  -- Step 4: Combine everything with lem_6_5_complete (`tauQ p = p * tQ p`, `tQ p ≡ -1 [ZMOD p]`)!
  have hcomp65 := lem_6_5_complete p hp hodd
  have hsum_all : (∑ pair : (ZMod p)ˣ × (ZMod p)ˣ, ∑ L ∈ FixLine pair.1 pair.2, (squareSign L : ℤ)) =
      ((p - 1 : ℕ) : ℤ) ^ 2 * ((p : ℤ) * (-1 : ℤ) ^ ((p - 1) / 2) * tauQ p) := by
    simp_rw [hscale_eq, hsum_11, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card_units, nsmul_eq_mul]
    push_cast; ring
  rw [hsum_all, hcomp65.1] at hcong1
  have hmod_p : ((p - 1 : ℕ) : ℤ) ^ 2 * tQ p ≡ -1 [ZMOD (p : ℤ)] := by
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by have := hp.one_lt; omega
    have hsq : ((p - 1 : ℕ) : ℤ) ^ 2 ≡ 1 [ZMOD (p : ℤ)] := by
      rw [hp1]
      rw [Int.modEq_iff_dvd]
      refine ⟨2 - (p : ℤ), by ring⟩
    simpa using hsq.mul hcomp65.2.1
  have hmod_p3 :
      ((p - 1 : ℕ) : ℤ) ^ 2 * ((p : ℤ) * (-1 : ℤ) ^ ((p - 1) / 2) * ((p : ℤ) * tQ p)) ≡
      (-1 : ℤ) ^ ((p + 1) / 2) * (p : ℤ) ^ 2 [ZMOD (p : ℤ) ^ 3] := by
    rw [Int.modEq_iff_dvd] at hmod_p ⊢
    rcases hmod_p with ⟨k, hk⟩
    have hhalf : (p + 1) / 2 = (p - 1) / 2 + 1 := by
      rcases hp.odd_of_ne_two hodd with ⟨m, rfl⟩; omega
    refine ⟨(-1 : ℤ) ^ ((p - 1) / 2) * k, ?_⟩
    rw [hhalf, pow_succ]
    calc (-1 : ℤ) ^ ((p - 1) / 2) * (-1) * (p : ℤ) ^ 2 -
          ((p - 1 : ℕ) : ℤ) ^ 2 * ((p : ℤ) * (-1 : ℤ) ^ ((p - 1) / 2) * ((p : ℤ) * tQ p))
        = (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ 2 * (-1 - ((p - 1 : ℕ) : ℤ) ^ 2 * tQ p) := by ring
      _ = (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ 2 * ((p : ℤ) * k) := by rw [hk]
      _ = (p : ℤ) ^ 3 * ((-1 : ℤ) ^ ((p - 1) / 2) * k) := by ring
  exact hcong1.trans hmod_p3

end AlonTarsi.Proofs

namespace CrowdSharpAlonTarsi

open AlonTarsi

abbrev RowPerms (n : ℕ) := Fin n → Equiv.Perm (Fin n)

def ColumnsBijective {n : ℕ} (r : RowPerms n) : Prop :=
  ∀ j : Fin n, Function.Bijective (fun i : Fin n => r i j)

noncomputable def signedTerm {n : ℕ} (r : RowPerms n) : ℤ := by
  classical
  exact if h : ColumnsBijective r then
        (∏ i : Fin n, (Equiv.Perm.sign (r i) : ℤ)) *
        (∏ j : Fin n, (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ))
      else 0

noncomputable def latinEquivRows (n : ℕ) :
    LatinSquare n ≃ {r : RowPerms n // ColumnsBijective r} where
  toFun L := ⟨rowPerm L, L.col_bijective⟩
  invFun r := ⟨fun i j => r.val i j, fun i => (r.val i).bijective, r.property⟩
  left_inv L := LatinSquare.ext rfl
  right_inv r := Subtype.ext (funext (fun i => Equiv.ext (fun _ => rfl)))

theorem signed_sum_eq_delta (n : ℕ) :
    (∑ r : RowPerms n, signedTerm r) = delta n := by
  classical
  have hs (r : RowPerms n) : signedTerm r = if ColumnsBijective r then signedTerm r else 0 := by
    by_cases h : ColumnsBijective r <;> simp [signedTerm, h]
  rw [AlonTarsi.Proofs.delta_eq_sum]
  calc
    _ = ∑ r ∈ Finset.univ.filter ColumnsBijective, signedTerm r := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun r _ => hs r)
    _ = ∑ r : {r : RowPerms n // ColumnsBijective r}, signedTerm r.val := by
      exact Finset.sum_subtype _ (by simp) _
    _ = _ := by
      symm
      apply Fintype.sum_equiv (latinEquivRows n)
      intro L
      change (squareSign L : ℤ) = signedTerm (rowPerm L)
      have hgood : ColumnsBijective (rowPerm L) := L.col_bijective
      have hcol (j : Fin n) : Equiv.ofBijective _ (hgood j) = colPerm L j :=
        Equiv.ext (fun _ => rfl)
      simp [signedTerm, hgood, squareSign, rowSign, colSign, hcol]

theorem drisko_five_nonzero : delta 6 ≠ 0 := by
  intro hz
  have hm := AlonTarsi.Proofs.drisko_1997_proved 5 (by decide +kernel) (by decide)
  change Int.ModEq 125 (delta 6) (-25) at hm
  rw [hz] at hm
  norm_num [Int.ModEq] at hm

theorem drisko_seven_nonzero : delta 8 ≠ 0 := by
  intro hz
  have hm := AlonTarsi.Proofs.drisko_1997_proved 7 (by decide +kernel) (by decide)
  change Int.ModEq 343 (delta 8) 49 at hm
  rw [hz] at hm
  norm_num [Int.ModEq] at hm

end CrowdSharpAlonTarsi


open scoped Classical

namespace SharpBounds

private noncomputable def signedTerm {n : ℕ}
    (r : Fin n → Equiv.Perm (Fin n)) : ℤ :=
  if h : ∀ j : Fin n, Function.Bijective (fun i : Fin n => r i j) then
    (∏ i : Fin n, (Equiv.Perm.sign (r i) : ℤ)) *
    (∏ j : Fin n, (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ))
  else 0

private theorem permTwo (p : Equiv.Perm (Fin 2)) :
    p = 1 ∨ p = Equiv.swap 0 1 := by
  have h01 : p 0 ≠ p 1 := fun h => (by decide : (0:Fin 2) ≠ 1) (p.injective h)
  have hzero (i : Fin 2) : i=0 ∨ i=1 := by fin_cases i <;> decide
  rcases hzero (p 0) with hz | hz <;> rcases hzero (p 1) with ho | ho
  · exact (h01 (hz.trans ho.symm)).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact hz
    · exact ho
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using hz
    · simpa using ho
  · exact (h01 (hz.trans ho.symm)).elim

private theorem signedTermTwo
    (r : Fin 2 → Equiv.Perm (Fin 2))
    (h : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r i j)) :
    signedTerm r = 1 := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hsign : (Equiv.Perm.sign τ : ℤ) = -1 := by
    unfold τ
    rw [Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]
    rfl
  have hne : r 0 ≠ r 1 := fun he =>
    (by decide : (0:Fin 2) ≠ 1) ((h 0).injective (congrArg (fun p : Equiv.Perm (Fin 2) => p 0) he))
  let col (j : Fin 2) := Equiv.ofBijective (fun i : Fin 2 => r i j) (h j)
  change (if h' : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r i j) then
    (∏ i, (Equiv.Perm.sign (r i) : ℤ)) *
    (∏ j, (Equiv.Perm.sign (Equiv.ofBijective _ (h' j)) : ℤ)) else 0) = 1
  rw [dite_eq_left h, Fin.prod_univ_two, Fin.prod_univ_two]
  change ((Equiv.Perm.sign (r 0) : ℤ)*(Equiv.Perm.sign (r 1) : ℤ)) *
    ((Equiv.Perm.sign (col 0) : ℤ)*(Equiv.Perm.sign (col 1) : ℤ)) = 1
  rcases permTwo (r 0) with h0 | h0 <;> rcases permTwo (r 1) with h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · change r 1 = τ at h1
    have e0 : col 0 = 1 := by
      apply Equiv.ext
      intro i
      change r i 0 = i
      fin_cases i <;> simp [h0,h1,τ]
    have e1 : col 1 = τ := by
      apply Equiv.ext
      intro i
      change r i 1 = τ i
      fin_cases i <;> simp [h0,h1,τ]
    simp [h0,h1,e0,e1,hsign]
  · change r 0 = τ at h0
    have e0 : col 0 = τ := by
      apply Equiv.ext
      intro i
      change r i 0 = τ i
      fin_cases i <;> simp [h0,h1,τ]
    have e1 : col 1 = 1 := by
      apply Equiv.ext
      intro i
      change r i 1 = i
      fin_cases i <;> simp [h0,h1,τ]
    simp [h0,h1,e0,e1,hsign]
  · exact (hne (h0.trans h1.symm)).elim

private theorem orderTwo_nonzero :
    (∑ r : Fin 2 → Equiv.Perm (Fin 2), signedTerm r) ≠ 0 := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let r₀ : Fin 2 → Equiv.Perm (Fin 2) := ![1,τ]
  have h₀ : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r₀ i j) := by
    intro j
    fin_cases j
    · change Function.Bijective (fun i : Fin 2 => r₀ i 0)
      have h : (fun i : Fin 2 => r₀ i 0) = fun i => i := by
        funext i
        fin_cases i <;> simp [r₀,τ]
      rw [h]
      exact Function.bijective_id
    · change Function.Bijective (fun i : Fin 2 => r₀ i 1)
      have h : (fun i : Fin 2 => r₀ i 1) = τ := by
        funext i
        fin_cases i <;> simp [r₀,τ]
      rw [h]
      exact τ.bijective
  have hp (r : Fin 2 → Equiv.Perm (Fin 2)) : 0 ≤ signedTerm r := by
    by_cases h : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r i j)
    · rw [signedTermTwo r h]
      decide
    · simp only [signedTerm,dite_eq_right h,le_refl]
  have hsum := Finset.single_le_sum (s := Finset.univ) (f := signedTerm)
    (fun r _ => hp r) (Finset.mem_univ r₀)
  rw [signedTermTwo r₀ h₀] at hsum
  omega

private def mkPerm (f g : Fin 4 → Fin 4)
    (hl : ∀ i, g (f i)=i) (hr : ∀ i, f (g i)=i) : Equiv.Perm (Fin 4) :=
  ⟨f,g,hl,hr⟩

private def permutations : List (Equiv.Perm (Fin 4)) := [
  mkPerm ![0,1,2,3] ![0,1,2,3] (by decide) (by decide),
  mkPerm ![0,1,3,2] ![0,1,3,2] (by decide) (by decide),
  mkPerm ![0,2,1,3] ![0,2,1,3] (by decide) (by decide),
  mkPerm ![0,2,3,1] ![0,3,1,2] (by decide) (by decide),
  mkPerm ![0,3,1,2] ![0,2,3,1] (by decide) (by decide),
  mkPerm ![0,3,2,1] ![0,3,2,1] (by decide) (by decide),
  mkPerm ![1,0,2,3] ![1,0,2,3] (by decide) (by decide),
  mkPerm ![1,0,3,2] ![1,0,3,2] (by decide) (by decide),
  mkPerm ![1,2,0,3] ![2,0,1,3] (by decide) (by decide),
  mkPerm ![1,2,3,0] ![3,0,1,2] (by decide) (by decide),
  mkPerm ![1,3,0,2] ![2,0,3,1] (by decide) (by decide),
  mkPerm ![1,3,2,0] ![3,0,2,1] (by decide) (by decide),
  mkPerm ![2,0,1,3] ![1,2,0,3] (by decide) (by decide),
  mkPerm ![2,0,3,1] ![1,3,0,2] (by decide) (by decide),
  mkPerm ![2,1,0,3] ![2,1,0,3] (by decide) (by decide),
  mkPerm ![2,1,3,0] ![3,1,0,2] (by decide) (by decide),
  mkPerm ![2,3,0,1] ![2,3,0,1] (by decide) (by decide),
  mkPerm ![2,3,1,0] ![3,2,0,1] (by decide) (by decide),
  mkPerm ![3,0,1,2] ![1,2,3,0] (by decide) (by decide),
  mkPerm ![3,0,2,1] ![1,3,2,0] (by decide) (by decide),
  mkPerm ![3,1,0,2] ![2,1,3,0] (by decide) (by decide),
  mkPerm ![3,1,2,0] ![3,1,2,0] (by decide) (by decide),
  mkPerm ![3,2,0,1] ![2,3,1,0] (by decide) (by decide),
  mkPerm ![3,2,1,0] ![3,2,1,0] (by decide) (by decide)
]

private theorem perm_mem (p : Equiv.Perm (Fin 4)) : p ∈ permutations := by
  have hc : permutations.toFinset.card = Fintype.card (Equiv.Perm (Fin 4)) := by
    rw [Fintype.card_perm,Fintype.card_fin]
    decide +kernel
  apply List.mem_toFinset.mp
  rw [permutations.toFinset.eq_univ_of_card hc]
  exact Finset.mem_univ p

private def rowSign (f : Fin 4 → Fin 4) : ℤ :=
  (if f 0 < f 1 then 1 else -1) *
  ((if f 0 < f 2 then 1 else -1) * (if f 1 < f 2 then 1 else -1)) *
  (((if f 0 < f 3 then 1 else -1) * (if f 1 < f 3 then 1 else -1)) *
    (if f 2 < f 3 then 1 else -1))

private theorem sign_four (p : Equiv.Perm (Fin 4)) : (p.sign : ℤ) = rowSign p := by
  have h₀ : Finset.Iio (0:Fin 4) = ∅ := by decide
  have h₁ : Finset.Iio (1:Fin 4) = {0} := by decide
  have h₂ : Finset.Iio (2:Fin 4) = {0,1} := by decide
  have h₃ : Finset.Iio (3:Fin 4) = {0,1,2} := by decide
  have e₂ (f : Fin 4 → ℤˣ) : (∏ i ∈ ({0,1} : Finset (Fin 4)), f i) = f 0 * f 1 := by
    rw [Finset.prod_insert (by decide : (0:Fin 4) ∉ ({1}:Finset (Fin 4))),Finset.prod_singleton]
  have e₃ (f : Fin 4 → ℤˣ) : (∏ i ∈ ({0,1,2} : Finset (Fin 4)), f i) = f 0 * (f 1 * f 2) := by
    rw [Finset.prod_insert (by decide : (0:Fin 4) ∉ ({1,2}:Finset (Fin 4))),
      Finset.prod_insert (by decide : (1:Fin 4) ∉ ({2}:Finset (Fin 4))),Finset.prod_singleton]
  have castSign (a b : Fin 4) :
      Units.val (ite (a<b) (1:ℤˣ) (-1:ℤˣ)) = (if a<b then 1 else -1) := by
    split_ifs <;> rfl
  rw [Equiv.Perm.sign_eq_prod_prod_Iio,Fin.prod_univ_four,h₀,h₁,h₂,h₃,e₃,e₂,
    Finset.prod_empty,Finset.prod_singleton]
  simp only [Units.val_mul,one_mul,castSign]
  unfold rowSign
  ring

private def compatible (a b : Equiv.Perm (Fin 4)) : Bool := decide (∀ j, a j ≠ b j)

private def score (r : Fin 4 → Equiv.Perm (Fin 4)) : ℤ :=
  (∏ i, rowSign (r i)) * (∏ j, rowSign (fun i => r i j))

private def lastRow (a b c d : Equiv.Perm (Fin 4)) : Bool :=
  if compatible a d && compatible b d && compatible c d then
    decide (score ![a,b,c,d] = 1)
  else true

private def thirdRow (a b c : Equiv.Perm (Fin 4)) : Bool :=
  if compatible a c && compatible b c then permutations.all (lastRow a b c) else true

private def secondRow (a b : Equiv.Perm (Fin 4)) : Bool :=
  if compatible a b then permutations.all (thirdRow a b) else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem enumeration_valid :
    permutations.all (fun a => permutations.all (secondRow a)) = true := by
  decide +kernel

private theorem signedTermFour (r : Fin 4 → Equiv.Perm (Fin 4))
    (h : ∀ j : Fin 4, Function.Bijective (fun i : Fin 4 => r i j)) : signedTerm r = 1 := by
  have hcompat (i j : Fin 4) (hne : i ≠ j) : compatible (r i) (r j) = true :=
    decide_eq_true (fun k eq => hne ((h k).injective eq))
  have ha := List.all_eq_true.mp enumeration_valid (r 0) (perm_mem (r 0))
  have hb := List.all_eq_true.mp ha (r 1) (perm_mem (r 1))
  have hab := hcompat 0 1 (by decide)
  simp only [secondRow,hab,ite_true] at hb
  have hc := List.all_eq_true.mp hb (r 2) (perm_mem (r 2))
  have hac := hcompat 0 2 (by decide)
  have hbc := hcompat 1 2 (by decide)
  simp only [thirdRow,hac,hbc,Bool.and_self,ite_true] at hc
  have hd := List.all_eq_true.mp hc (r 3) (perm_mem (r 3))
  have had := hcompat 0 3 (by decide)
  have hbd := hcompat 1 3 (by decide)
  have hcd := hcompat 2 3 (by decide)
  simp only [lastRow,had,hbd,hcd,Bool.and_self,ite_true] at hd
  have e : (![r 0,r 1,r 2,r 3] : Fin 4 → Equiv.Perm (Fin 4)) = r := by
    funext i
    fin_cases i <;> rfl
  have hs : score r = 1 := e ▸ of_decide_eq_true hd
  unfold signedTerm
  rw [dite_eq_left h]
  simp only [sign_four]
  change score r = 1
  exact hs

private theorem orderFour_nonzero :
    (∑ r : Fin 4 → Equiv.Perm (Fin 4), signedTerm r) ≠ 0 := by
  let r₀ : Fin 4 → Equiv.Perm (Fin 4) :=
    ![mkPerm ![0,1,2,3] ![0,1,2,3] (by decide) (by decide),
    mkPerm ![1,2,3,0] ![3,0,1,2] (by decide) (by decide),
    mkPerm ![2,3,0,1] ![2,3,0,1] (by decide) (by decide),
    mkPerm ![3,0,1,2] ![1,2,3,0] (by decide) (by decide)]
  have hsym : ∀ i j, r₀ i j = r₀ j i := by decide +kernel
  have h₀ (j : Fin 4) : Function.Bijective (fun i : Fin 4 => r₀ i j) := by
    have he : (fun i : Fin 4 => r₀ i j) = r₀ j := funext (fun i => hsym i j)
    rw [he]
    exact (r₀ j).bijective
  have hp (r : Fin 4 → Equiv.Perm (Fin 4)) : 0 ≤ signedTerm r := by
    by_cases h : ∀ j : Fin 4, Function.Bijective (fun i : Fin 4 => r i j)
    · rw [signedTermFour r h]
      decide
    · simp only [signedTerm,dite_eq_right h,le_refl]
  have hsum := Finset.single_le_sum (s := Finset.univ) (f := signedTerm)
    (fun r _ => hp r) (Finset.mem_univ r₀)
  rw [signedTermFour r₀ h₀] at hsum
  omega

private theorem locked_sign_sum (n : ℕ) :
    (∑ r : Fin n → Equiv.Perm (Fin n), signedTerm r) = AlonTarsi.delta n := by
  rw [← CrowdSharpAlonTarsi.signed_sum_eq_delta]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : ∀ j : Fin n, Function.Bijective (fun i : Fin n => r i j)
  · have h' : CrowdSharpAlonTarsi.ColumnsBijective r := h
    simp only [signedTerm, CrowdSharpAlonTarsi.signedTerm, dite_eq_left h, dite_eq_left h']
  · have h' : ¬ CrowdSharpAlonTarsi.ColumnsBijective r := h
    simp only [signedTerm, CrowdSharpAlonTarsi.signedTerm, dite_eq_right h, dite_eq_right h']

end SharpBounds

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Alon–Tarsi Consecutive Even-Order Verified Prefix M (∀ 1 ≤ m ≤ C, AT(2m) ≠ 0) (`alon-tarsi-even-verified-prefix`):
    Largest consecutive prefix C such that AT(2m) ≠ 0 holds for all 1 ≤ m ≤ C. -/
def AlonTarsiEvenVerifiedPrefixBound (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ C →
    (∑ r : Fin (2 * m) → Equiv.Perm (Fin (2 * m)),
      if h : ∀ j : Fin (2 * m), Function.Bijective (fun i : Fin (2 * m) => r i j) then
        (∏ i : Fin (2 * m), (Equiv.Perm.sign (r i) : ℤ)) *
        (∏ j : Fin (2 * m), (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ))
      else 0) ≠ 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem target_bound : AlonTarsiEvenVerifiedPrefixBound 4 := by
  refine ⟨by norm_num, ?_⟩
  intro m hm hM
  have hk : m ≤ 4 := by exact_mod_cast hM
  change (∑ r : Fin (2 * m) → Equiv.Perm (Fin (2 * m)), signedTerm r) ≠ 0
  rw [locked_sign_sum]
  have two : AlonTarsi.delta (2 * 1) ≠ 0 := by
    rw [← locked_sign_sum]
    exact orderTwo_nonzero
  have four : AlonTarsi.delta (2 * 2) ≠ 0 := by
    rw [← locked_sign_sum]
    exact orderFour_nonzero
  interval_cases m
  · exact two
  · exact four
  · exact CrowdSharpAlonTarsi.drisko_five_nonzero
  · exact CrowdSharpAlonTarsi.drisko_seven_nonzero

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
