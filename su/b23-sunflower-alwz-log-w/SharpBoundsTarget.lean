module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Coding.KraftMcMillan
@[expose] public section
open Classical
set_option Elab.async false

/-! Standalone adaptation of Troy Lee, tcs-formalizations a0ce13ed0fa264f051c1278e039596ce65557fa4 (Apache-2.0; Palomar 2026-09-25-000014). The source modules are merged and the CrowdSharp adapter is included at the end. -/
/-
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
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Troy Lee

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
set_option linter.style.longFile 0

/-! Adapted from Sunflower.Defs -/
section
/-
# Sunflowers: definitions

A **sunflower** with `r` petals is a family of `r` sets whose pairwise intersections all
coincide with the intersection of the whole family. The common intersection is the *core*;
the set differences are the *petals*.

Mathlib has no notion of a sunflower — not even the definition — so this file supplies one.
(The classical Erdős–Rado lemma *is* formalized in Isabelle/HOL's AFP, by René Thiemann,
2021; nothing about sunflowers exists in Lean.)

This development targets, in three stages:

1. `Sunflower.ErdosRado` — the classical bound: a `w`-uniform family with more than
   `(r-1)^w * w!` sets contains an `r`-sunflower (Erdős–Rado, 1960).
2. `Sunflower.Spread` — the *robust sunflower* / *spread* framework of Alweiss, Lovett, Wu
   and Zhang, which is also the machinery Frankston–Kahn–Narayanan–Park reused for
   Talagrand's conjecture.
3. `Sunflower.ALWZ` — the improved bound `(C r³ log w log log w)^w`
   (Alweiss–Lovett–Wu–Zhang, STOC 2020 / *Annals of Mathematics* 194 (2021) 795–815).

**Why base-1.9 logarithms** (see `Sunflower.ALWZ`): under a literal base-2 reading of the
pre-v3 statement, `log₂ log₂ 2 = 0` makes the required family size `0` at `w = 2` — asserting
that every nonempty family of 2-element sets contains an `r`-sunflower. ArXiv v3 explicitly
interprets `log` as base `1.9` for this boundary case, and we follow that convention. It gives
the positivity needed by the subsequent divisions and inequalities. See
`docs/sunflower/SUNFLOWER_FORMALIZATION_NOTES.md`.
-/

open Finset

namespace Sunflower

variable {α : Type*} [DecidableEq α]

/- `IsSunflowerWith 𝒮 K` : the family `𝒮` is a sunflower with core `K`, i.e. any two
distinct members meet exactly in `K`. -/
def IsSunflowerWith (𝒮 : Finset (Finset α)) (K : Finset α) : Prop :=
  ∀ ⦃S⦄, S ∈ 𝒮 → ∀ ⦃T⦄, T ∈ 𝒮 → S ≠ T → S ∩ T = K

/- `IsSunflower r 𝒮` : `𝒮` is a sunflower with `r` petals. -/
def IsSunflower (r : ℕ) (𝒮 : Finset (Finset α)) : Prop :=
  𝒮.card = r ∧ ∃ K, IsSunflowerWith 𝒮 K

/- A family `𝓕` *contains* an `r`-sunflower. This is the conclusion of every sunflower
theorem. -/
def HasSunflower (r : ℕ) (𝓕 : Finset (Finset α)) : Prop :=
  ∃ 𝒮 ⊆ 𝓕, IsSunflower r 𝒮

/- A `w`-uniform family: every member has exactly `w` elements. Erdős–Rado and ALWZ are
both stated for uniform families; ALWZ made the uniformity hypothesis explicit only in its
second arXiv version. -/
def IsUniform (w : ℕ) (𝓕 : Finset (Finset α)) : Prop :=
  ∀ ⦃S⦄, S ∈ 𝓕 → S.card = w

/- A **`w`-set system**: every member has *at most* `w` elements. ALWZ's own definition
("each set in `F` has size at most `w`"), and the hypothesis of both their Lemma 1.2
(Erdős–Rado) and their Theorem 1.4. The uniform version is what the proofs establish;
`Sunflower.Padding` bridges the two by the paper's private-dummy padding. -/
def IsBounded (w : ℕ) (𝓕 : Finset (Finset α)) : Prop :=
  ∀ ⦃S⦄, S ∈ 𝓕 → S.card ≤ w

/-! ## Basic facts -/

/- A `w`-uniform family is a `w`-set system. -/
omit [DecidableEq α] in
/- `w`-set systems are monotone in `w`. -/
theorem IsBounded.mono {w w' : ℕ} {𝓕 : Finset (Finset α)} (h : IsBounded w 𝓕)
    (hw : w ≤ w') : IsBounded w' 𝓕 := fun _ hS => (h hS).trans hw

omit [DecidableEq α] in
/- A subfamily of a `w`-set system is a `w`-set system. -/
theorem IsBounded.subset {w : ℕ} {𝓕 𝓖 : Finset (Finset α)} (h : IsBounded w 𝓖)
    (hsub : 𝓕 ⊆ 𝓖) : IsBounded w 𝓕 := fun _ hS => h (hsub hS)

/- Any family of at most one set is vacuously a sunflower, with any core. -/
/- A pairwise disjoint family is a sunflower with empty core. -/
/- In a sunflower with at least two members, the core is forced: it is the intersection of
any two distinct members, hence determined by the family. -/
/- The core is contained in every member of a sunflower with at least two members. -/
/- Petals are pairwise disjoint: outside the core, distinct members share nothing. -/
/- A subfamily of a sunflower is a sunflower with the same core. -/
theorem IsSunflowerWith.subset {𝒮 𝒯 : Finset (Finset α)} {K : Finset α}
    (hK : IsSunflowerWith 𝒮 K) (h : 𝒯 ⊆ 𝒮) : IsSunflowerWith 𝒯 K :=
  fun _ hS _ hT hne => hK (h hS) (h hT) hne

/- Monotonicity in the family: a larger family still contains any sunflower a subfamily
contains. -/
theorem HasSunflower.mono {r : ℕ} {𝓕 𝓖 : Finset (Finset α)} (h : 𝓕 ⊆ 𝓖)
    (hs : HasSunflower r 𝓕) : HasSunflower r 𝓖 := by
  obtain ⟨𝒮, h𝒮, hsun⟩ := hs
  exact ⟨𝒮, h𝒮.trans h, hsun⟩

end Sunflower
end

/-! Adapted from Sunflower.Spread -/
section
/-
# The spread framework of Alweiss–Lovett–Wu–Zhang

The ALWZ proof of the improved sunflower bound factors into two parts:

1. **Reduction** (this file, fully proved): if a `w`-uniform family `𝓕` has
   `|𝓕| ≥ κ^w`, then some *link* `𝓕_Z = {S \ Z : Z ⊆ S ∈ 𝓕}` with `|Z| < w` is
   `κ`-spread and still large (`|𝓕_Z| ≥ κ^{w-|Z|}`). Moreover `r` pairwise-disjoint
   members of a link lift to an `r`-sunflower of `𝓕` with core `Z`.
2. **Spread lemma** (probabilistic core, `Sunflower.spread_lemma`, fully proved with the
   explicit constant `C = 2^41` in `Sunflower.SpreadCore`/`SpreadBottom`/`SpreadIterate`/
   `SpreadAssemble`): a `(C r³ log w log log w)`-spread family of nonempty sets contains
   `r` pairwise disjoint members.

`IsSpread` is stated multiplicatively — `|𝓕_Z| · R^{|Z|} ≤ |𝓕|` for every `Z` — to
avoid division; taking `Z = ∅` makes it an equality, so the condition is only about
nonempty `Z`, as in the paper.

The choice of `Z` in the reduction is the standard one: maximize `|𝓕_Z| · κ^{|Z|}`
over `|Z| < w`. Maximality gives spreadness at every `Y` with `|Z ∪ Y| < w`;
`|Z ∪ Y| = w` links have at most one member (uniformity), which the size lower
bound absorbs; `|Z ∪ Y| > w` links are empty.
-/

open Finset

namespace Sunflower

variable {α : Type*} [DecidableEq α]

/-! ## Links -/

/- The **link** of `Z` in `𝓕`: the petals `S \ Z` of the members `S ⊇ Z`. Written
`𝓕_Z` in the ALWZ paper. -/
def link (𝓕 : Finset (Finset α)) (Z : Finset α) : Finset (Finset α) :=
  (𝓕.filter fun S => Z ⊆ S).image fun S => S \ Z

lemma mem_link {𝓕 : Finset (Finset α)} {Z P : Finset α} :
    P ∈ link 𝓕 Z ↔ ∃ S ∈ 𝓕, Z ⊆ S ∧ S \ Z = P := by
  constructor
  · intro h
    rw [link, Finset.mem_image] at h
    obtain ⟨S, hS, rfl⟩ := h
    rw [Finset.mem_filter] at hS
    exact ⟨S, hS.1, hS.2, rfl⟩
  · rintro ⟨S, hS, hZS, rfl⟩
    rw [link, Finset.mem_image]
    exact ⟨S, Finset.mem_filter.mpr ⟨hS, hZS⟩, rfl⟩

/- Members of a link are disjoint from `Z`. -/
lemma disjoint_of_mem_link {𝓕 : Finset (Finset α)} {Z P : Finset α}
    (h : P ∈ link 𝓕 Z) : Disjoint P Z := by
  obtain ⟨S, -, -, rfl⟩ := mem_link.mp h
  exact Finset.sdiff_disjoint

/- Reattaching the core recovers a member of `𝓕`. -/
lemma union_mem_of_mem_link {𝓕 : Finset (Finset α)} {Z P : Finset α}
    (h : P ∈ link 𝓕 Z) : P ∪ Z ∈ 𝓕 := by
  obtain ⟨S, hS, hZS, rfl⟩ := mem_link.mp h
  rwa [Finset.sdiff_union_of_subset hZS]

@[simp] lemma link_empty (𝓕 : Finset (Finset α)) : link 𝓕 ∅ = 𝓕 := by
  rw [link, Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]
  simp only [Finset.sdiff_empty]
  exact Finset.image_id

/- `S ↦ S \ Z` is injective on sets containing `Z`, so the link is exactly as large
as the subfamily above `Z`. -/
lemma card_link (𝓕 : Finset (Finset α)) (Z : Finset α) :
    (link 𝓕 Z).card = (𝓕.filter fun S => Z ⊆ S).card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hA hB
  calc A = A \ Z ∪ Z := (Finset.sdiff_union_of_subset hA.2).symm
    _ = B \ Z ∪ Z := by rw [show A \ Z = B \ Z from h]
    _ = B := Finset.sdiff_union_of_subset hB.2

/- The link of a `w`-uniform family is `(w - |Z|)`-uniform. -/
lemma IsUniform.link {w : ℕ} {𝓕 : Finset (Finset α)} (hu : IsUniform w 𝓕)
    (Z : Finset α) : IsUniform (w - Z.card) (Sunflower.link 𝓕 Z) := by
  intro P hP
  obtain ⟨S, hS, hZS, rfl⟩ := mem_link.mp hP
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hZS, hu hS]

/- In a `w`-uniform family, the link of a set larger than `w` is empty. -/
/- In a `w`-uniform family, the link of a `w`-element set has at most one member:
the only possible member above `Z` is `Z` itself. -/
lemma card_link_le_one {w : ℕ} {𝓕 : Finset (Finset α)} (hu : IsUniform w 𝓕)
    {Z : Finset α} (h : w ≤ Z.card) : (link 𝓕 Z).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro P hP Q hQ
  obtain ⟨S, hS, hZS, rfl⟩ := mem_link.mp hP
  obtain ⟨T, hT, hZT, rfl⟩ := mem_link.mp hQ
  have hSZ : Z = S := Finset.eq_of_subset_of_card_le hZS (by rw [hu hS]; exact h)
  have hTZ : Z = T := Finset.eq_of_subset_of_card_le hZT (by rw [hu hT]; exact h)
  rw [← hSZ, ← hTZ]

/- Composition: a link of a link is a link, `(𝓕_Z)_Y = 𝓕_{Z ∪ Y}` for `Y` disjoint
from `Z`. -/
/- If `Y` meets `Z`, no member of `𝓕_Z` contains `Y`, so `(𝓕_Z)_Y = ∅`. -/
/-! ## Spread families -/
/- `𝓖` is **`R`-spread** if no restriction is too popular: `|𝓖_Z| · R^{|Z|} ≤ |𝓖|`
for every `Z`. (At `Z = ∅` this is an equality, so only nonempty `Z` constrain.)
Stated multiplicatively to avoid division. -/
def IsSpread (R : ℝ) (𝓖 : Finset (Finset α)) : Prop :=
  ∀ Z : Finset α, ((link 𝓖 Z).card : ℝ) * R ^ Z.card ≤ (𝓖.card : ℝ)

/- Spreadness is antitone in `R`: an `R`-spread family is `R'`-spread for
`0 ≤ R' ≤ R`. -/
lemma IsSpread.mono {R R' : ℝ} {𝓖 : Finset (Finset α)} (h : IsSpread R 𝓖)
    (hR' : 0 ≤ R') (hle : R' ≤ R) : IsSpread R' 𝓖 := by
  intro Z
  refine le_trans ?_ (h Z)
  gcongr

/-! ## The reduction: a large uniform family has a large spread link -/

/- **Reduction to a spread link.** If `𝓕` is `w`-uniform with `|𝓕| ≥ κ^w`, there is
a core `Z` with `|Z| < w` whose link is `κ`-spread and still large:
`|𝓕_Z| · κ^{|Z|} ≥ κ^w`. Choose `Z` maximizing `|𝓕_Z| · κ^{|Z|}` over `|Z| < w`. -/
  -- maximality holds against *every* small core, not just subsets of the union:
  -- a core outside the union has empty link.
      -- is absorbed by the size lower bound on `|𝓕_Z|`.
/-! ## From disjoint petals in a link to a sunflower -/
/- Removing a disjoint `Z` undoes attaching it. -/
private lemma union_sdiff_self {P Z : Finset α} (h : Disjoint P Z) : (P ∪ Z) \ Z = P := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd h1 h2
  · intro ha
    exact ⟨Or.inl ha, fun haZ => Finset.disjoint_left.mp h ha haZ⟩

/- **Lifting disjoint petals.** `r` pairwise-disjoint members of the link `𝓕_Z`
reattach to an `r`-sunflower of `𝓕` with core `Z`. -/
theorem hasSunflower_of_pairwiseDisjoint_link {𝓕 : Finset (Finset α)} {Z : Finset α}
    {r : ℕ} {𝒟 : Finset (Finset α)} (hsub : 𝒟 ⊆ link 𝓕 Z) (hcard : 𝒟.card = r)
    (hpd : (𝒟 : Set (Finset α)).PairwiseDisjoint id) : HasSunflower r 𝓕 := by
  classical
  have hdisjZ : ∀ ⦃P⦄, P ∈ 𝒟 → Disjoint P Z := fun P hP =>
    disjoint_of_mem_link (hsub hP)
  have hinj : Set.InjOn (fun P => P ∪ Z) (𝒟 : Set (Finset α)) := by
    intro A hA B hB h
    calc A = (A ∪ Z) \ Z := (union_sdiff_self (hdisjZ hA)).symm
      _ = (B ∪ Z) \ Z := by rw [show A ∪ Z = B ∪ Z from h]
      _ = B := union_sdiff_self (hdisjZ hB)
  refine ⟨𝒟.image (fun P => P ∪ Z), ?_, ?_, Z, ?_⟩
  · intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨P, hP, rfl⟩ := hS
    exact union_mem_of_mem_link (hsub hP)
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro S hS T hT hne
    rw [Finset.mem_image] at hS hT
    obtain ⟨P, hP, rfl⟩ := hS
    obtain ⟨Q, hQ, rfl⟩ := hT
    have hPQ : P ≠ Q := fun h => hne (by rw [h])
    have hdisj : Disjoint P Q :=
      hpd (Finset.mem_coe.mpr hP) (Finset.mem_coe.mpr hQ) hPQ
    ext a
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hP' | hZ', hQ' | hZ''⟩
      · exact absurd hQ' (Finset.disjoint_left.mp hdisj hP')
      · exact hZ''
      · exact hZ'
      · exact hZ'
    · intro hZ'
      exact ⟨Or.inr hZ', Or.inr hZ'⟩

end Sunflower
end

/-! Adapted from Sunflower.Robust -/
section
/-
# Robust sunflowers (ALWZ §1.1)

The definitions the paper's Theorem 1.9 is stated in: satisfying set systems (their
Definition 1.5), robust sunflowers (their Definition 1.7), and the two lemmas that connect
them to ordinary sunflowers (their Lemmas 1.6 and 1.8).

**The `p`-biased distribution, without measure theory.** Definition 1.5 is a statement about
`R ∼ U(X, α)`, the distribution on subsets of `X` including each element independently with
probability `α`. Many of the combinatorial counts in this development stay in the
*fixed-size* model (see `docs/sunflower/SUNFLOWER_FORMALIZATION_NOTES.md`, note A2), so the
`p`-biased model appears here for the first time — but it needs no probability theory either:
for a finite ground set the probability is literally the finite sum

  `pBiased X p P = ∑_{R ⊆ X} p^|R| (1-p)^{|X|-|R|} · [P R]`,

and the fact that it is a probability (`sum_pBiasedWeight`) is `(p + (1-p))^{|X|} = 1` read
through `Finset.prod_add`.

**Notation.** The paper's parameters `α, β` are written `a, b` here, since `α` is already the
ambient type variable.

**Status.** Definitions 1.5 and 1.7 and Lemmas 1.6 and 1.8 are proved, complete. Theorem
1.9 is assembled in downstream modules; the note at the end records that route.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

variable {α : Type*} [DecidableEq α]

/-! ## The `p`-biased distribution as a finite sum -/

/- `pBiased X p P` — the probability that a `p`-biased random subset `R ⊆ X` (each element
included independently with probability `p`) satisfies `P`. A finite sum over `X.powerset`;
no measure theory is involved. -/
noncomputable def pBiased (X : Finset α) (p : ℝ) (P : Finset α → Prop) : ℝ :=
  open scoped Classical in
  ∑ R ∈ X.powerset, if P R then p ^ R.card * (1 - p) ^ (X.card - R.card) else 0

/- The `p`-biased weights sum to `1`: this is `(p + (1 - p))^{|X|} = 1`, read through
`Finset.prod_add`. -/
lemma sum_pBiasedWeight (X : Finset α) (p : ℝ) :
    ∑ R ∈ X.powerset, p ^ R.card * (1 - p) ^ (X.card - R.card) = 1 := by
  have h := Finset.prod_add (fun _ : α => p) (fun _ : α => 1 - p) X
  simp only [Finset.prod_const] at h
  have hp : p + (1 - p) = (1 : ℝ) := by ring
  rw [hp, one_pow] at h
  refine Eq.trans (Finset.sum_congr rfl fun R hR => ?_) h.symm
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hR)]

/- A `p`-biased probability and that of the negated predicate are complementary. -/
lemma pBiased_add_not (X : Finset α) (p : ℝ) (P : Finset α → Prop) :
    pBiased X p P + pBiased X p (fun R => ¬ P R) = 1 := by
  classical
  rw [pBiased, pBiased, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun R _ => ?_) (sum_pBiasedWeight X p)
  by_cases h : P R <;> simp [h]

omit [DecidableEq α] in
/- Each `p`-biased weight is nonnegative when `0 ≤ p ≤ 1`. -/
lemma pBiasedWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : Finset α) (n : ℕ) :
    0 ≤ p ^ R.card * (1 - p) ^ (n - R.card) :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

omit [DecidableEq α] in
/- Monotone in the predicate. -/
lemma pBiased_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Finset α) {P Q : Finset α → Prop}
    (h : ∀ R, P R → Q R) : pBiased X p P ≤ pBiased X p Q := by
  classical
  refine Finset.sum_le_sum fun R _ => ?_
  by_cases hP : P R
  · rw [if_pos hP, if_pos (h R hP)]
  · rw [if_neg hP]
    by_cases hQ : Q R
    · rw [if_pos hQ]; exact pBiasedWeight_nonneg hp0 hp1 R X.card
    · rw [if_neg hQ]

/-! ## The `p`-biased weight, and monotone events

Generic vocabulary shared by every consumer of `pBiased` — the fixed-size bridge, the Janson
chain, and the Rao route alike. `wt` extends the weight by zero off `X.powerset`, which is
what makes log-supermodularity hold on all of `Finset α` when `Janson` feeds it to the four
functions theorem; here it is just a convenient closed form for `pBiased` sums. -/

/- The `p`-biased weight of `R`, extended by zero off `X.powerset`. -/
noncomputable def wt (X : Finset α) (p : ℝ) (R : Finset α) : ℝ :=
  if R ⊆ X then p ^ R.card * (1 - p) ^ (X.card - R.card) else 0

lemma wt_of_subset {X : Finset α} {p : ℝ} {R : Finset α} (h : R ⊆ X) :
    wt X p R = p ^ R.card * (1 - p) ^ (X.card - R.card) := if_pos h

lemma wt_nonneg {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : Finset α) :
    0 ≤ wt X p R := by
  rw [wt]
  split
  · exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  · exact le_rfl

/- The weights sum to `1` over `X.powerset`. -/
lemma sum_wt (X : Finset α) (p : ℝ) : ∑ R ∈ X.powerset, wt X p R = 1 := by
  rw [← sum_pBiasedWeight X p]
  exact Finset.sum_congr rfl fun R hR => wt_of_subset (Finset.mem_powerset.mp hR)

/- `P` is **increasing**: closed under supersets. -/
/- `P` is **decreasing**: closed under subsets. -/
def Decreasing (P : Finset α → Prop) : Prop := ∀ ⦃a b⦄, a ⊆ b → P b → P a

lemma pBiased_eq_sum_wt (X : Finset α) (p : ℝ) (P : Finset α → Prop) [DecidablePred P] :
    pBiased X p P = ∑ R ∈ X.powerset, wt X p R * (if P R then (1 : ℝ) else 0) := by
  rw [pBiased]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [wt_of_subset (Finset.mem_powerset.mp hR)]
  split <;> ring

/-! ## Definition 1.5: satisfying set systems -/

/- **ALWZ Definition 1.5.** `𝓕` on the ground set `X` is `(a, b)`-*satisfying* if a
`p`-biased random subset with `p = a` contains a member of `𝓕` with probability more than
`1 - b`. (The paper writes `α, β` for `a, b`.)

Read as a DNF: the formula `⋁_{S ∈ 𝓕} ⋀_{x ∈ S} x` is satisfied with probability more than
`1 - b` on `a`-biased inputs. -/
def IsSatisfying (a b : ℝ) (X : Finset α) (𝓕 : Finset (Finset α)) : Prop :=
  1 - b < pBiased X a (fun R => ∃ S ∈ 𝓕, S ⊆ R)

omit [DecidableEq α] in
/- Satisfying is monotone in the family. -/
lemma IsSatisfying.mono {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {X : Finset α}
    {𝓕 𝓖 : Finset (Finset α)} (h : IsSatisfying a b X 𝓕) (hsub : 𝓕 ⊆ 𝓖) :
    IsSatisfying a b X 𝓖 :=
  lt_of_lt_of_le h (pBiased_mono ha0 ha1 X fun _ ⟨S, hS, hSR⟩ => ⟨S, hsub hS, hSR⟩)

/-! ## The kernel of a family -/

/- The **kernel** `⋂_{S ∈ 𝓕} S` of a family (`∅` for the empty family). -/
/-! ## Definition 1.7: robust sunflowers -/
/- **ALWZ Definition 1.7.** `𝓕` on the ground set `X` is an `(a, b)`-*robust sunflower* if
its kernel `K = ⋂_{S ∈ 𝓕} S` is not itself a member, and the link `𝓕_K` is `(a, b)`-satisfying
on `X \ K`.
The paper excludes `K ∈ 𝓕` "for technical reasons; we do not want a set system consisting of
a single set to be a robust sunflower". -/
/- Every member of the link of a family at its kernel is nonempty — this is exactly what
`K ∉ 𝓕` buys, and it is the hypothesis `∅ ∉ 𝓕` of Lemma 1.6. -/
/-! ## Lemma 1.6: the disjointness step, via random colourings
The paper's proof: colour `X` uniformly at random with `r` colours; each colour class is
distributed as `U(X, 1/r)`, so each fails to contain a member with probability less than
`1/r`; by the union bound some colouring succeeds on all `r` classes at once, and members
inside distinct classes are disjoint.
All three steps are finitary here. Colourings are the finite type `↥X → Fin r`; the
distributional claim is the fibre count `card_colourClass_fiber`; and the union bound is a
sum of `r` cardinalities.
-/
/- The `i`-th colour class of a colouring of `X` by `r` colours. -/
def colourClass {r : ℕ} (X : Finset α) (c : {x // x ∈ X} → Fin r) (i : Fin r) : Finset α :=
  (X.attach.filter fun x => c x = i).image Subtype.val

lemma mem_colourClass {r : ℕ} {X : Finset α} {c : {x // x ∈ X} → Fin r} {i : Fin r} {y : α} :
    y ∈ colourClass X c i ↔ ∃ h : y ∈ X, c ⟨y, h⟩ = i := by
  classical
  simp only [colourClass, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, by simpa using hx⟩
  · rintro ⟨h, hc⟩; exact ⟨⟨y, h⟩, hc, rfl⟩

lemma colourClass_subset {r : ℕ} {X : Finset α} {c : {x // x ∈ X} → Fin r} {i : Fin r} :
    colourClass X c i ⊆ X := fun _ hy => (mem_colourClass.mp hy).1

lemma colourClass_disjoint {r : ℕ} {X : Finset α} {c : {x // x ∈ X} → Fin r} {i j : Fin r}
    (hij : i ≠ j) : Disjoint (colourClass X c i) (colourClass X c j) := by
  rw [Finset.disjoint_left]
  intro y hi hj
  obtain ⟨h, hci⟩ := mem_colourClass.mp hi
  obtain ⟨h', hcj⟩ := mem_colourClass.mp hj
  exact hij (hci.symm.trans (by rw [show (⟨y, h⟩ : {x // x ∈ X}) = ⟨y, h'⟩ from rfl]; exact hcj))

/- **The distributional step**: the colour class `i` equals a given `R ⊆ X` for exactly
`(r-1)^{|X|-|R|}` of the `r^{|X|}` colourings — i.e. it is distributed as `U(X, 1/r)`. -/
lemma card_colourClass_fiber {r : ℕ} (X : Finset α) (i : Fin r) {R : Finset α} (hR : R ⊆ X) :
    ((Finset.univ : Finset ({x // x ∈ X} → Fin r)).filter
        (fun c => colourClass X c i = R)).card = (r - 1) ^ (X.card - R.card) := by
  classical
  have hset : (Finset.univ : Finset ({x // x ∈ X} → Fin r)).filter
      (fun c => colourClass X c i = R)
      = Fintype.piFinset (fun x : {x // x ∈ X} =>
          if (x : α) ∈ R then ({i} : Finset (Fin r)) else ({i} : Finset (Fin r))ᶜ) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hc x
      by_cases hx : (x : α) ∈ R
      · rw [if_pos hx, Finset.mem_singleton]
        have hmem : (x : α) ∈ colourClass X c i := by rw [hc]; exact hx
        obtain ⟨h', hc'⟩ := mem_colourClass.mp hmem
        simpa using hc'
      · rw [if_neg hx, Finset.mem_compl, Finset.mem_singleton]
        intro hcx
        exact hx (by rw [← hc]; exact mem_colourClass.mpr ⟨x.2, by simpa using hcx⟩)
    · intro hc
      ext y
      rw [mem_colourClass]
      constructor
      · rintro ⟨hy, hcy⟩
        by_contra hyR
        have hx := hc ⟨y, hy⟩
        rw [if_neg hyR, Finset.mem_compl, Finset.mem_singleton] at hx
        exact hx hcy
      · intro hyR
        refine ⟨hR hyR, ?_⟩
        have hx := hc ⟨y, hR hyR⟩
        rw [if_pos hyR, Finset.mem_singleton] at hx
        exact hx
  rw [hset, Fintype.card_piFinset]
  have hcard : ∀ x : {x // x ∈ X},
      (if (x : α) ∈ R then ({i} : Finset (Fin r)) else ({i} : Finset (Fin r))ᶜ).card
        = if (x : α) ∈ R then 1 else r - 1 := by
    intro x
    by_cases hx : (x : α) ∈ R
    · simp [hx]
    · simp [hx, Finset.card_compl]
  rw [Finset.prod_congr rfl fun x _ => hcard x]
  rw [Finset.prod_coe_sort (f := fun y : α => if y ∈ R then 1 else r - 1)]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    ← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset hR]

/- **The distribution of a colour class is `U(X, 1/r)`**, in the form needed: the number of
colourings whose `i`-th class satisfies `P` is `r^{|X|}` times the `1/r`-biased probability
of `P`. -/
lemma card_colourings_eq_pBiased {r : ℕ} (hr : 0 < r) (X : Finset α) (i : Fin r)
    (P : Finset α → Prop) [DecidablePred P] :
    (((Finset.univ : Finset ({x // x ∈ X} → Fin r)).filter
        (fun c => P (colourClass X c i))).card : ℝ)
      = (r : ℝ) ^ X.card * pBiased X (1 / r) P := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun c : {x // x ∈ X} → Fin r => colourClass X c i)
    (s := (Finset.univ : Finset ({x // x ∈ X} → Fin r)).filter fun c => P (colourClass X c i))
    (t := X.powerset) (fun c _ => Finset.mem_powerset.mpr colourClass_subset)
  rw [hfib]
  push_cast
  rw [pBiased, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hRX : R ⊆ X := Finset.mem_powerset.mp hR
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  by_cases hP : P R
  · rw [if_pos hP]
    have hfilter : (((Finset.univ : Finset ({x // x ∈ X} → Fin r)).filter
        fun c => P (colourClass X c i)).filter fun c => colourClass X c i = R)
        = (Finset.univ : Finset ({x // x ∈ X} → Fin r)).filter
            fun c => colourClass X c i = R := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hc => by rw [hc]; exact hP
    rw [hfilter, card_colourClass_fiber X i hRX]
    -- `(r-1)^{n-k} = r^n · (1/r)^k · (1 - 1/r)^{n-k}`, using `k + (n-k) = n`
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr0
    have hk : R.card ≤ X.card := Finset.card_le_card hRX
    have hsplit : R.card + (X.card - R.card) = X.card := by omega
    have hcast : (((r - 1 : ℕ) : ℝ)) = (r : ℝ) - 1 := by
      have h1 : (1 : ℕ) ≤ r := hr
      push_cast [h1]
      ring
    have hone : (1 : ℝ) - 1 / r = ((r : ℝ) - 1) / r := by field_simp
    have hrn : ((r : ℝ) ^ X.card) = (r : ℝ) ^ R.card * (r : ℝ) ^ (X.card - R.card) := by
      rw [← pow_add, hsplit]
    rw [Nat.cast_pow, hcast, hone, div_pow, div_pow, one_pow, hrn]
    field_simp
  · rw [if_neg hP]
    have hempty : (((Finset.univ : Finset ({x // x ∈ X} → Fin r)).filter
        fun c => P (colourClass X c i)).filter fun c => colourClass X c i = R) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      exact fun hc hcR => hP (hcR ▸ hc)
    rw [hempty]
    simp

/- The complementary form of `IsSatisfying`: the failure probability is less than `b`. -/
/- **ALWZ Lemma 1.6.** A `(1/r, 1/r)`-satisfying set system not containing `∅` contains `r`
pairwise disjoint sets.
The paper's proof, finitarily: colour `X` uniformly with `r` colours
(`card_colourings_eq_pBiased` is the statement that each class is distributed as `U(X,1/r)`),
union-bound the `r` failure events, and take members inside distinct classes. -/
  -- union bound: some colouring succeeds on every colour at once
/- **ALWZ Lemma 1.8.** Any `(1/r, 1/r)`-robust sunflower contains an `r`-sunflower.
The kernel `K` supplies the core; `K ∉ 𝓕` gives `∅ ∉ 𝓕_K` (`empty_notMem_link_kernel`), so
Lemma 1.6 yields `r` pairwise disjoint petals in the link, and
`hasSunflower_of_pairwiseDisjoint_link` reattaches `K`. -/
/-! ## Splitting the `p`-biased measure across disjoint coordinates
The bijection `R ↦ (R ∩ Y, R \ Y)` factorises the weight, giving the exact marginals the
fixed-size bridge needs (`pBiased_superset`, `pBiased_mem`, `pBiased_mem_pair`). The
full independence statement `pBiased_and_of_indep`, and everything Harris/FKG, stay in
`Sunflower.Janson`. -/
/- `pBiased` respects pointwise equivalence of events. -/
/- Splitting a subset of `X` along `Y ⊆ X`: `R ↦ (R ∩ Y, R \ Y)` is a bijection from
`X.powerset` onto `Y.powerset ×ˢ (X \ Y).powerset`, with inverse `(A, B) ↦ A ∪ B`. -/
/- The `p`-biased weight factorises along `Y ⊆ X`. -/
/- The probability that a fixed `Y ⊆ X` is contained in a `p`-biased random set is `p^|Y|`.
Proved by the splitting bijection: the `Y`-marginal forces `R ∩ Y = Y`, and the `X \ Y`
marginal sums to `1`. -/
/- Membership of a single element: `Pr[i ∈ T] = q`. -/
/- Membership of two distinct elements: `Pr[i ∈ T ∧ j ∈ T] = q²`. -/
/-! ## The spread/link dichotomy: assembling Theorem 1.9's structure
Both routes to Theorem 1.9 — the ALWZ iteration and the Rao coding argument — end the same
way: a core `Z` with a spread, satisfying link is packaged as a robust sunflower. The two
lemmas live here, at the level of their content, so that neither route has to import the
other's machinery to use them. -/
/- **A spread family has empty kernel.** If `κ > 1` and `𝓖` is nonempty and `κ`-spread, no
element lies in every member: a common element `x` would make the link at `{x}` as large as
`𝓖` itself, and spreadness at `{x}` then forces `κ ≤ 1`.
This is what makes the kernel of the subfamily above a spread core equal that core exactly —
the fact Theorem 1.9's assembly turns on. -/
  -- every member contains `x`, so the link at `{x}` has the same size as `𝓖`
/- **The robust sunflower sitting above a spread core.** If `Z` is not itself a member, the
subfamily `{S ∈ 𝓕 : Z ⊆ S}` has kernel exactly `Z` (by `kernel_eq_empty_of_isSpread` applied
to the link), so it is an `(a,b)`-robust sunflower as soon as its link `𝓕_Z` is
`(a,b)`-satisfying on `X \ Z`.
This is Theorem 1.9's closing structure on both routes: `exists_spread_link` (or, on the Rao
route, `exists_rao_spread_link`) produces such a `Z`, the iteration (or the coding argument)
makes `𝓕_Z` satisfying, and this lemma packages the result as a robust sunflower inside
`𝓕`. -/
  -- the link of `𝒢` at `Z` is the link of `𝓕` at `Z`
  -- the kernel of `𝒢` is exactly `Z`
    -- `x` would lie in every member of the link, contradicting spreadness
/-!
## Theorem 1.9 — proved
**Theorem 1.9** (ALWZ): for `0 < a, b ≤ 1`, every `w`-uniform set system of size at least
`κ(w,a,b)^w` contains an `(a,b)`-robust sunflower.
This is now `Sunflower.exists_isRobustSunflower_pad` (`KappaZeroPad.lean`), with the explicit
constant
  `κ₀ = (2^20/a)·(lg(1/a) + lg(16/b) + lg lg w + 40)·(lg w + lg(16/b))`,
which for fixed admissible `a, b` has `O(log w·log log w)` dependence on `w`. An earlier and
weaker constant, `κ₀ = (2^20/a)·(lg(16/b) + lg w + lg(1/a) + 20)³`, is kept as
`Sunflower.exists_isRobustSunflower` (`KappaZero.lean`); for fixed `a,b` that displayed
constant is `Θ((log w)³)`. The two constructions differ at the bottom estimate.
The route, in the order the files were built:
* the definitions and the two easy lemmas are above (Definitions 1.5, 1.7; Lemmas 1.6, 1.8);
* `Janson` proves Janson's inequality from mathlib's four functions theorem, and `JansonMass`
  turns it into ALWZ's Lemma 2.10 by indexing the events by *copies* of the members — which is
  what makes the mass-spread hypothesis the right one (`failCount_le_janson_mass_budget`);
* `BridgeBack` supplies the `p`-biased ⇐ fixed-size direction, whose only real content is a
  lower tail for `|R|` (`mgf_card` plus Chernoff); `Satisfying` connects it to Definition 1.5
  and re-runs the assembly at free `(a,b)` (Theorem 2.5, schedule form) and derives Theorem 1.9
  from it (the paper's Lemma 2.4);
* `Schedule` picks the schedule and `KappaZero` verifies its conditions at the cubic `κ₀`;
* `DummyPad` and `PadBottom` then supply ALWZ's dummy-element padding (formalization note A3),
  weakening the relevant bottom condition from quadratic to linear in the width parameter `L`;
  `SchedulePad`/`KappaZeroPad` re-run the chase and give the constant above.
The Janson route supplies the source-shaped logarithmic bottom dependence, while the padding
supplies the fixed-`a,b` `O(log w·log log w)` dependence stated above. No claim is made here
that this prose asymptotic comparison captures the full joint dependence on `a,b,w`.
-/
end Sunflower
end

/-! Adapted from Sunflower.Bridge -/
section
/-
# The `p`-biased ↔ fixed-size bridge

`Sunflower.Janson` proves Janson's inequality in the **`p`-biased** model. The combinatorial
iteration (`SpreadCore`, `SpreadBottom`, `SpreadIterate`) lives in the **fixed-size** model:
"probability" is `#{m-subsets with the property} / C(n, m)`. Formalization note A2 records
that the development makes the transition explicit, replacing ALWZ's limiting argument
(their Corollary 2.9) with exact splitting.

The product-measure Harris/Janson argument used here does not transfer verbatim to the slice,
whose coordinates have negative rather than the positive dependence used by this proof. This
file supplies the required direction: a `p`-biased upper bound yields a fixed-size upper bound.

The argument is elementary and avoids concentration inequalities entirely:

* **Layering** (`pBiased_eq_sum_layers`): `Pr_p[P] = ∑_m C(n,m)·p^m(1-p)^{n-m}·f(m)` where
  `f(m)` is the fixed-size probability at size `m`.
* **Monotonicity** (`fixedCount_antitone_mul`): for a *decreasing* event `P`, `f` is
  non-increasing in `m`. Proved by the double count over pairs `V ⊆ U` with `|V| = m`,
  `|U| = m'`.
* Hence `f(m₀)·Pr[|R| ≤ m₀] ≤ Pr_p[P]` (`fixedCount_mul_lowerTail_le`), and it remains to
  keep `Pr[|R| ≤ m₀]` bounded below. **Markov suffices**: `E|R| = p·n` exactly
  (`expected_card`), so taking `p = m₀/(2n)` gives `Pr[|R| > m₀] ≤ 1/2`. No Chernoff bound,
  no concentration machinery.

Everything is stated multiplicatively, without division.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

variable {α : Type*} [DecidableEq α]

/-! ## The fixed-size counts -/

/- The number of `m`-element subsets of `X` satisfying `P`. The fixed-size "probability" is
`fixedCount X P m / C(|X|, m)`; we never form the quotient. -/
def fixedCount (X : Finset α) (P : Finset α → Prop) [DecidablePred P] (m : ℕ) : ℕ :=
  ((Finset.powersetCard m X).filter P).card

/- **Layering.** The `p`-biased probability is the binomial average of the fixed-size ones. -/
lemma pBiased_eq_sum_layers (X : Finset α) (p : ℝ) (P : Finset α → Prop) [DecidablePred P] :
    pBiased X p P
      = ∑ m ∈ Finset.range (X.card + 1),
          (fixedCount X P m : ℝ) * (p ^ m * (1 - p) ^ (X.card - m)) := by
  rw [pBiased_eq_sum_wt, Finset.powerset_card_biUnion,
    Finset.sum_biUnion (X.pairwise_disjoint_powersetCard.set_pairwise _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  calc ∑ R ∈ Finset.powersetCard m X, wt X p R * (if P R then (1 : ℝ) else 0)
      = ∑ R ∈ Finset.powersetCard m X,
          (if P R then (1 : ℝ) else 0) * (p ^ m * (1 - p) ^ (X.card - m)) := by
        refine Finset.sum_congr rfl fun R hR => ?_
        obtain ⟨hRX, hRm⟩ := Finset.mem_powersetCard.mp hR
        rw [wt_of_subset hRX, hRm]
        ring
    _ = (∑ R ∈ Finset.powersetCard m X, (if P R then (1 : ℝ) else 0))
          * (p ^ m * (1 - p) ^ (X.card - m)) := by rw [Finset.sum_mul]
    _ = (fixedCount X P m : ℝ) * (p ^ m * (1 - p) ^ (X.card - m)) := by
        rw [Finset.sum_boole, fixedCount]

/-! ## Monotonicity of the fixed-size probability for a decreasing event -/

/- For a decreasing event, every `m`-subset of a good `m'`-set is good. The double count over
pairs `V ⊆ U`, `|V| = m`, `|U| = m'` gives that the fixed-size probability is non-increasing
in the size, in the division-free form
`f(m')·C(m',m) ≤ f(m)·C(n-m, m'-m)`. -/
lemma fixedCount_mono_mul {X : Finset α} {P : Finset α → Prop} [DecidablePred P]
    (hP : Decreasing P) {m m' : ℕ} (_hmm : m ≤ m') (_hm'n : m' ≤ X.card) :
    fixedCount X P m' * m'.choose m ≤ fixedCount X P m * (X.card - m).choose (m' - m) := by
  classical
  set Bad : ℕ → Finset (Finset α) := fun k => (Finset.powersetCard k X).filter P with hBad
  -- the pair set `{(U, V) : U good of size m', V ⊆ U of size m}`
  set L : Finset ((Finset α) × (Finset α)) :=
    (Bad m').biUnion fun U => (Finset.powersetCard m U).image fun V => (U, V) with hL
  have hcardL : L.card = fixedCount X P m' * m'.choose m := by
    rw [hL, Finset.card_biUnion]
    · have hterm : ∀ U ∈ Bad m',
          ((Finset.powersetCard m U).image fun V => (U, V)).card = m'.choose m := by
        intro U hU
        rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.injEq _ _ _ _ ▸ hab).2),
          Finset.card_powersetCard]
        have : U.card = m' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
        rw [this]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, fixedCount, hBad]
    · intro U hU V hV hne
      simp only [Finset.disjoint_left, Finset.mem_image]
      rintro z ⟨a, -, rfl⟩ ⟨b, -, hb⟩
      exact hne (congrArg Prod.fst hb).symm
  -- project onto the second coordinate
  have hsnd : ∀ z ∈ L, z.2 ∈ Bad m := by
    intro z hz
    rw [hL, Finset.mem_biUnion] at hz
    obtain ⟨U, hU, hzU⟩ := hz
    rw [Finset.mem_image] at hzU
    obtain ⟨V, hV, rfl⟩ := hzU
    rw [Finset.mem_powersetCard] at hV
    rw [hBad, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨hV.1.trans (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).1, hV.2⟩, ?_⟩
    exact hP hV.1 (Finset.mem_filter.mp hU).2
  -- each fibre injects into the `(m'-m)`-subsets of `X \ V`
  have hsubfst : ∀ z ∈ L, z.2 ⊆ z.1 := by
    intro z hz
    rw [hL, Finset.mem_biUnion] at hz
    obtain ⟨U, -, hzU⟩ := hz
    rw [Finset.mem_image] at hzU
    obtain ⟨W, hW, rfl⟩ := hzU
    exact (Finset.mem_powersetCard.mp hW).1
  have hfibre : ∀ V ∈ Bad m,
      (L.filter fun z => z.2 = V).card ≤ (X.card - m).choose (m' - m) := by
    intro V hV
    have hVdata : V ⊆ X ∧ V.card = m := by
      rw [hBad, Finset.mem_filter, Finset.mem_powersetCard] at hV
      exact hV.1
    refine le_trans (Finset.card_le_card_of_injOn (fun z => z.1 \ V)
      (t := Finset.powersetCard (m' - m) (X \ V)) ?_ ?_) ?_
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter] at hz
      obtain ⟨hzL, hzV⟩ := hz
      have hz1 : z.1 ⊆ X ∧ z.1.card = m' := by
        rw [hL, Finset.mem_biUnion] at hzL
        obtain ⟨U, hU, hzU⟩ := hzL
        rw [Finset.mem_image] at hzU
        obtain ⟨W, -, rfl⟩ := hzU
        exact Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1
      have hVz : V ⊆ z.1 := hzV ▸ hsubfst z hzL
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hz1.1 hx.1, hx.2⟩
      · rw [Finset.card_sdiff_of_subset hVz, hz1.2, hVdata.2]
    · intro z hz z' hz' heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hz hz'
      obtain ⟨hzL, hzV⟩ := hz
      obtain ⟨hz'L, hz'V⟩ := hz'
      have hVz : V ⊆ z.1 := hzV ▸ hsubfst z hzL
      have hVz' : V ⊆ z'.1 := hz'V ▸ hsubfst z' hz'L
      have e1 : z.1 \ V ∪ V = z.1 := Finset.sdiff_union_of_subset hVz
      have e2 : z'.1 \ V ∪ V = z'.1 := Finset.sdiff_union_of_subset hVz'
      refine Prod.ext ?_ (hzV.trans hz'V.symm)
      rw [← e1, ← e2]
      exact congrArg (fun s => s ∪ V) heq
    · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hVdata.1, hVdata.2]
  calc fixedCount X P m' * m'.choose m = L.card := hcardL.symm
    _ = ∑ V ∈ Bad m, (L.filter fun z => z.2 = V).card :=
        Finset.card_eq_sum_card_fiberwise hsnd
    _ ≤ ∑ _V ∈ Bad m, (X.card - m).choose (m' - m) :=
        Finset.sum_le_sum fun V hV => hfibre V hV
    _ = fixedCount X P m * (X.card - m).choose (m' - m) := by
        rw [Finset.sum_const, smul_eq_mul, fixedCount, hBad]

/- The fixed-size probability is antitone in the size, in cross-multiplied form. -/
lemma fixedCount_antitone_mul {X : Finset α} {P : Finset α → Prop} [DecidablePred P]
    (hP : Decreasing P) {m m' : ℕ} (hmm : m ≤ m') (hm'n : m' ≤ X.card) :
    fixedCount X P m' * X.card.choose m ≤ fixedCount X P m * X.card.choose m' := by
  have hkey := fixedCount_mono_mul hP hmm hm'n
  have hchoose : X.card.choose m' * m'.choose m
      = X.card.choose m * (X.card - m).choose (m' - m) := Nat.choose_mul hmm
  have hpos : 0 < m'.choose m := Nat.choose_pos hmm
  have hmul : fixedCount X P m' * X.card.choose m * m'.choose m
      ≤ fixedCount X P m * X.card.choose m' * m'.choose m := by
    calc fixedCount X P m' * X.card.choose m * m'.choose m
        = (fixedCount X P m' * m'.choose m) * X.card.choose m := by ring
      _ ≤ (fixedCount X P m * (X.card - m).choose (m' - m)) * X.card.choose m :=
          Nat.mul_le_mul_right _ hkey
      _ = fixedCount X P m * (X.card.choose m * (X.card - m).choose (m' - m)) := by ring
      _ = fixedCount X P m * (X.card.choose m' * m'.choose m) := by rw [hchoose]
      _ = fixedCount X P m * X.card.choose m' * m'.choose m := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-! ## Expected size and Markov -/

/- `E|R| = p·|X|`, exactly. -/
/- **Markov's inequality for the size**: `Pr[|R| > m₀] · m₀ ≤ p·|X|`. This is all the
concentration the bridge needs — no Chernoff bound. -/
/-! ## The bridge -/
/- The count of "small" sets in a layer: everything if `m ≤ m₀`, nothing otherwise. -/
/- **The bridge.** For a decreasing event `P`, the fixed-size probability at `m₀` is
controlled by the `p`-biased probability, up to the lower tail `Pr[|R| ≤ m₀]`:
`f(m₀) · Pr[|R| ≤ m₀] ≤ Pr_p[P]`,
stated multiplied out by `C(|X|, m₀)`. The proof is termwise across the layers: below `m₀`
the antitonicity of `f` applies, above `m₀` the left-hand layer vanishes. -/
/- **The bridge, with the tail discharged by Markov.** Choosing `p` with `2·p·|X| ≤ m₀`
makes `Pr[|R| ≤ m₀] ≥ 1/2`, so a `p`-biased bound costs only a factor `2`. -/
  -- Markov: the upper tail has mass at most `1/2`
  -- hence the lower tail has mass at least `1/2`
end Sunflower
end

/-! Adapted from Sunflower.RaoChi -/
section
/-
# Rao's residual `χ`

Rao's Definition 3: given a family `𝓕`, a member `S` and a set `W`, let

  `χ(𝓕, S, W) = T \ W`,  where `T ∈ 𝓕` minimizes `|T \ W|` among members with `T ⊆ S ∪ W`.

So `χ` measures how much of *some* member of `𝓕` is still missing from `W`, given the freedom
to switch from `S` to any member that `S ∪ W` already contains. It is the quantity the coding
argument contracts: Rao's Lemma 4 shows `E|χ|` drops by a factor `2/3` per round, and
`χ = ∅` exactly when `W` contains a member — which is the covering event.

Two design choices, both from the plan:

* **families, not sequences.** Rao states everything for sequences `S₁,…,S_ℓ` (allowing
  repeats) because some applications need it. The sunflower theorem and the BCW note only need
  distinct sets, so `χ` is defined on a `Finset (Finset α)`.
* **no order on `α`.** Rao breaks ties by "the smallest such `y`", which needs an order on the
  index set. Here the tie-break is `Finset.exists_min_image` + `Classical.choose`: a function
  of `(𝓕, S, W)` and nothing else, which is all the decoder needs — it never has to *compute*
  the witness, only to know that both encoder and decoder mean the same one.

Everything is division-free and counting-based (`chiSum` is a sum over `powersetCard`), in the
style of `Bridge.lean`.
-/

open Finset

namespace Sunflower

namespace Rao

variable {α : Type*} [DecidableEq α]

/- The members of `𝓕` that `S ∪ W` already contains — the candidates to switch to. -/
def cands (𝓕 : Finset (Finset α)) (S W : Finset α) : Finset (Finset α) :=
  𝓕.filter fun T => T ⊆ S ∪ W

lemma mem_cands {𝓕 : Finset (Finset α)} {S W T : Finset α} :
    T ∈ cands 𝓕 S W ↔ T ∈ 𝓕 ∧ T ⊆ S ∪ W := by
  rw [cands, Finset.mem_filter]

lemma cands_nonempty {𝓕 : Finset (Finset α)} {S W : Finset α} (hS : S ∈ 𝓕) :
    (cands 𝓕 S W).Nonempty :=
  ⟨S, mem_cands.mpr ⟨hS, Finset.subset_union_left⟩⟩

/- The member of `𝓕` that `χ` switches to: a minimizer of `|T \ W|` over the candidates
(and `S` itself if there are none, which cannot happen for `S ∈ 𝓕`). -/
noncomputable def chiWitness (𝓕 : Finset (Finset α)) (S W : Finset α) : Finset α :=
  if h : (cands 𝓕 S W).Nonempty then
    Classical.choose (Finset.exists_min_image (cands 𝓕 S W) (fun T => (T \ W).card) h)
  else S

/- **Rao's residual.** -/
noncomputable def chi (𝓕 : Finset (Finset α)) (S W : Finset α) : Finset α :=
  chiWitness 𝓕 S W \ W

section
variable {𝓕 : Finset (Finset α)} {S W U : Finset α}

lemma chiWitness_mem_cands (hS : S ∈ 𝓕) : chiWitness 𝓕 S W ∈ cands 𝓕 S W := by
  rw [chiWitness, dif_pos (cands_nonempty hS)]
  exact (Classical.choose_spec
    (Finset.exists_min_image (cands 𝓕 S W) (fun T => (T \ W).card) (cands_nonempty hS))).1

lemma chiWitness_mem (hS : S ∈ 𝓕) : chiWitness 𝓕 S W ∈ 𝓕 :=
  (mem_cands.mp (chiWitness_mem_cands hS)).1

lemma chiWitness_subset (hS : S ∈ 𝓕) : chiWitness 𝓕 S W ⊆ S ∪ W :=
  (mem_cands.mp (chiWitness_mem_cands hS)).2

/- Minimality: no candidate has a smaller residual. -/
lemma chi_card_le_of_cand (hS : S ∈ 𝓕) {T : Finset α} (hT : T ∈ 𝓕) (hTsub : T ⊆ S ∪ W) :
    (chi 𝓕 S W).card ≤ (T \ W).card := by
  rw [chi, chiWitness, dif_pos (cands_nonempty hS)]
  exact (Classical.choose_spec
    (Finset.exists_min_image (cands 𝓕 S W) (fun T => (T \ W).card)
      (cands_nonempty hS))).2 T (mem_cands.mpr ⟨hT, hTsub⟩)

/- `χ ⊆ S`: the witness lies in `S ∪ W`, and `W` is removed. -/
lemma chi_subset (hS : S ∈ 𝓕) : chi 𝓕 S W ⊆ S := by
  intro x hx
  rw [chi, Finset.mem_sdiff] at hx
  rcases Finset.mem_union.mp (chiWitness_subset hS hx.1) with h | h
  · exact h
  · exact absurd h hx.2

/- Taking `S` itself as the candidate: `|χ| ≤ |S \ W|`. -/
/- **Monotonicity in `W`** (Rao's `|χ(x,U)| ≥ |χ(x,W)|` for `U ⊆ W`): revealing more of the
ground set cannot increase the residual. The witness for `U` is still a candidate for `W`. -/
lemma chi_card_mono (hS : S ∈ 𝓕) (hUW : U ⊆ W) :
    (chi 𝓕 S W).card ≤ (chi 𝓕 S U).card := by
  have hT : chiWitness 𝓕 S U ∈ 𝓕 := chiWitness_mem hS
  have hTsub : chiWitness 𝓕 S U ⊆ S ∪ W :=
    le_trans (chiWitness_subset hS) (Finset.union_subset_union_right hUW)
  refine le_trans (chi_card_le_of_cand hS hT hTsub) ?_
  exact Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hUW)

/- **`χ` vanishes exactly on the covering event.** -/
lemma chi_eq_empty_iff (hS : S ∈ 𝓕) : chi 𝓕 S W = ∅ ↔ ∃ T ∈ 𝓕, T ⊆ W := by
  constructor
  · intro h
    refine ⟨chiWitness 𝓕 S W, chiWitness_mem hS, ?_⟩
    intro x hx
    by_contra hxW
    exact absurd (Finset.mem_sdiff.mpr ⟨hx, hxW⟩) (by rw [chi] at h; rw [h]; simp)
  · rintro ⟨T, hT, hTW⟩
    have hTsub : T ⊆ S ∪ W := le_trans hTW Finset.subset_union_right
    have h0 : (T \ W).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact hTW
    have := chi_card_le_of_cand hS hT hTsub
    rw [h0] at this
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp this)

/- If one residual is empty then all of them are: both say that `W` covers a member. -/
/- On an uncovered `W`, every residual is nonempty, hence of size at least `1`. -/
lemma one_le_chi_card_of_uncovered (hS : S ∈ 𝓕) (h : ¬ ∃ T ∈ 𝓕, T ⊆ W) :
    1 ≤ (chi 𝓕 S W).card := by
  rcases Nat.eq_zero_or_pos (chi 𝓕 S W).card with h0 | h1
  · exact absurd ((chi_eq_empty_iff hS).mp (Finset.card_eq_zero.mp h0)) h
  · exact h1

end

/-! ## The summed residual

Rao's `E[|χ(X,W)|]` over a uniform member `X` and a uniform `m`-set `W`, kept as an integer
sum: dividing by `|𝓕|·C(n,m)` is deferred to the very end. -/

/- `∑_{|W| = m} ∑_{S ∈ 𝓕} |χ(𝓕, S, W)|`. -/
noncomputable def chiSum (X : Finset α) (𝓕 : Finset (Finset α)) (m : ℕ) : ℕ :=
  ∑ W ∈ X.powersetCard m, ∑ S ∈ 𝓕, (chi 𝓕 S W).card

/- **The residual controls the uncovered count** (Phase C's last step). Every uncovered `W`
contributes at least `|𝓕|` to `chiSum`, so a small summed residual means few uncovered sets.

`fixedCount X P m` counts the `m`-subsets of `X` satisfying `P`; here `P` is "no member of `𝓕`
is contained in `W`", the failure event. -/
theorem fixedCount_mul_card_le_chiSum (X : Finset α) (𝓕 : Finset (Finset α)) (m : ℕ) :
    fixedCount X (fun W => ¬ ∃ T ∈ 𝓕, T ⊆ W) m * 𝓕.card ≤ chiSum X 𝓕 m := by
  classical
  rw [chiSum, fixedCount]
  calc ((X.powersetCard m).filter (fun W => ¬ ∃ T ∈ 𝓕, T ⊆ W)).card * 𝓕.card
      = ∑ _W ∈ (X.powersetCard m).filter (fun W => ¬ ∃ T ∈ 𝓕, T ⊆ W), 𝓕.card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ W ∈ (X.powersetCard m).filter (fun W => ¬ ∃ T ∈ 𝓕, T ⊆ W),
          ∑ S ∈ 𝓕, (chi 𝓕 S W).card := by
        refine Finset.sum_le_sum fun W hW => ?_
        rw [Finset.mem_filter] at hW
        calc 𝓕.card = ∑ _S ∈ 𝓕, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ S ∈ 𝓕, (chi 𝓕 S W).card :=
              Finset.sum_le_sum fun S hS => one_le_chi_card_of_uncovered hS hW.2
    _ ≤ ∑ W ∈ X.powersetCard m, ∑ S ∈ 𝓕, (chi 𝓕 S W).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/- The trivial bound `|χ| ≤ w` for a `w`-uniform family, hence `chiSum ≤ w·|𝓕|·C(n,m)`:
the starting point (`m = 0`) of Rao's `k·(2/3)^m` induction. -/
theorem chiSum_le {w m : ℕ} {X : Finset α} {𝓕 : Finset (Finset α)} (hu : IsUniform w 𝓕) :
    chiSum X 𝓕 m ≤ (X.card.choose m) * (𝓕.card * w) := by
  classical
  rw [chiSum]
  calc ∑ W ∈ X.powersetCard m, ∑ S ∈ 𝓕, (chi 𝓕 S W).card
      ≤ ∑ _W ∈ X.powersetCard m, ∑ _S ∈ 𝓕, w := by
        refine Finset.sum_le_sum fun W _ => Finset.sum_le_sum fun S hS => ?_
        calc (chi 𝓕 S W).card ≤ S.card := Finset.card_le_card (chi_subset hS)
          _ = w := hu hS
    _ = (X.card.choose m) * (𝓕.card * w) := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          Finset.card_powersetCard]

end Rao

end Sunflower
end

/-! Adapted from Sunflower.Kraft -/
section
/-
# Prefix-free codes and the converse of Shannon's noiseless coding theorem

Rao's "Coding for sunflowers" (Discrete Analysis 2020) reproves the ALWZ spread lemma with a
better constant, and its one piece of machinery is his Lemma 5:

> Let `E : [t] → {0,1}*` be any prefix-free encoding, and `ℓᵢ` the length of `E(i)`.
> Then `(1/t)·∑ᵢ ℓᵢ ≥ log t`.

This is the converse half of Shannon's noiseless coding theorem, under the uniform
distribution. The proof is two lines given **Kraft's inequality** `∑ᵢ 2^{-ℓᵢ} ≤ 1`:

  `log t − (1/t)∑ ℓᵢ = (1/t)∑ log(t·2^{-ℓᵢ}) ≤ log(∑ 2^{-ℓᵢ}) ≤ log 1 = 0`,

the first inequality by concavity of `log`.

## What is here

Mathlib has `InformationTheory.kraft_mcmillan_inequality` — Kraft's inequality for *uniquely
decodable* codes, which is the harder McMillan direction — but no notion of a prefix-free code
and no Shannon converse. This file supplies both:

* `PrefixFree` and `uniquelyDecodable_of_prefixFree` — prefix-free codes are uniquely
  decodable (the standard peel-off-the-first-codeword induction);
* `kraft_le_one` — Kraft's inequality for a prefix-free set of binary strings;
* `logb_card_le_avg_length` — **Rao's Lemma 5**.

The version actually used downstream is `card_le_of_encoding`: a prefix-free encoding whose
lengths are bounded on average bounds the *number of objects*, which is how the encoding
argument is applied — one exhibits an encoding and reads off a counting inequality.
-/

open Finset

namespace Sunflower

namespace Coding

/- A set of strings is **prefix-free** if no member is a proper prefix of another. -/
def PrefixFree (S : Set (List Bool)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v

/- **Prefix-free codes are uniquely decodable.** Peel off the first codeword: it is a prefix
of the common concatenation, so of the other first codeword or vice versa, hence equal to it by
prefix-freeness; then cancel and recurse. -/
theorem uniquelyDecodable_of_prefixFree {S : Set (List Bool)} (hpf : PrefixFree S)
    (hε : [] ∉ S) : InformationTheory.UniquelyDecodable S := by
  intro L₁
  induction L₁ with
  | nil =>
      intro L₂ _ h₂ hflat
      rcases L₂ with _ | ⟨w, L₂'⟩
      · rfl
      · exfalso
        have hw : w ∈ S := h₂ w (List.mem_cons_self ..)
        have hwnil : w = [] := by
          have h0 : (w :: L₂').flatten = [] := hflat.symm
          simp only [List.flatten_cons] at h0
          exact (List.append_eq_nil_iff.mp h0).1
        exact hε (hwnil ▸ hw)
  | cons w L₁' ih =>
      intro L₂ h₁ h₂ hflat
      have hw : w ∈ S := h₁ w (List.mem_cons_self ..)
      rcases L₂ with _ | ⟨u, L₂'⟩
      · exfalso
        have hwnil : w = [] := by
          have h0 : (w :: L₁').flatten = [] := hflat
          simp only [List.flatten_cons] at h0
          exact (List.append_eq_nil_iff.mp h0).1
        exact hε (hwnil ▸ hw)
      · have hu : u ∈ S := h₂ u (List.mem_cons_self ..)
        -- both `w` and `u` are prefixes of the common concatenation
        have hwpre : w <+: (w :: L₁').flatten := by
          rw [List.flatten_cons]; exact List.prefix_append _ _
        have hupre : u <+: (w :: L₁').flatten := by
          rw [hflat, List.flatten_cons]; exact List.prefix_append _ _
        have hwu : w = u := by
          rcases le_total w.length u.length with hle | hle
          · exact hpf w hw u hu (List.prefix_of_prefix_length_le hwpre hupre hle)
          · exact (hpf u hu w hw (List.prefix_of_prefix_length_le hupre hwpre hle)).symm
        subst hwu
        -- cancel the common head and recurse
        have htail : L₁'.flatten = L₂'.flatten := by
          have h := hflat
          rw [List.flatten_cons, List.flatten_cons] at h
          exact List.append_cancel_left h
        have := ih L₂' (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
          (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) htail
        rw [this]

/- **Kraft's inequality** for a prefix-free set of binary strings: `∑ 2^{-|w|} ≤ 1`. -/
theorem kraft_le_one {S : Finset (List Bool)} (hpf : PrefixFree (S : Set (List Bool)))
    (hε : [] ∉ S) :
    ∑ w ∈ S, (1 / 2 : ℝ) ^ w.length ≤ 1 := by
  have h := InformationTheory.kraft_mcmillan_inequality (S := S)
    (uniquelyDecodable_of_prefixFree hpf (by simpa using hε))
  simpa using h

/- `Real.logb 2` is concave on the positive reals. -/
private lemma concaveOn_logb : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.logb 2) := by
  have hlog : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have h2 : (0 : ℝ) ≤ (Real.log 2)⁻¹ := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hsm := hlog.smul h2
  refine hsm.congr fun x _ => ?_
  show (Real.log 2)⁻¹ * Real.log x = Real.logb 2 x
  rw [Real.logb, div_eq_mul_inv, mul_comm]

/- **Rao's Lemma 5, in Kraft-weight form.** Only the Kraft inequality is used, not the code
itself: any length function `ℓ` with `∑ 2^{-ℓ i} ≤ 1` has average at least `log₂|T|`.

This is the form to use when the "encoding" is virtual — each field of a record contributing
the reciprocal of its number of choices — which is Kraft mass bookkeeping without bit
strings. `logb_card_le_avg_length` is the special case of an actual prefix-free code. -/
theorem logb_card_le_avg_of_kraft {ι : Type*} {T : Finset ι} (hT : T.Nonempty) (ℓ : ι → ℕ)
    (hkraft : ∑ i ∈ T, (1 / 2 : ℝ) ^ (ℓ i) ≤ 1) :
    Real.logb 2 (T.card : ℝ) ≤ (∑ i ∈ T, (ℓ i : ℝ)) / (T.card : ℝ) := by
  classical
  set t : ℕ := T.card with ht
  have htpos : (0 : ℝ) < (t : ℝ) := by
    rw [ht]; exact_mod_cast Finset.card_pos.mpr hT
  -- Jensen for `logb 2` at the points `t·2^{-ℓᵢ}` with uniform weights
  have hmem : ∀ i ∈ T, (t : ℝ) * (1 / 2 : ℝ) ^ (ℓ i) ∈ Set.Ioi (0 : ℝ) := by
    intro i _
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (ℓ i) := by positivity
    exact mul_pos htpos this
  have hw0 : ∀ i ∈ T, (0 : ℝ) ≤ 1 / (t : ℝ) := fun _ _ => by positivity
  have hw1 : ∑ _i ∈ T, (1 / (t : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← ht]
    field_simp
  have hjensen := concaveOn_logb.le_map_sum hw0 hw1 hmem
  -- the right-hand side is `logb 2 (∑ 2^{-ℓᵢ}) ≤ 0`
  have hrhs : ∑ i ∈ T, (1 / (t : ℝ)) • ((t : ℝ) * (1 / 2 : ℝ) ^ (ℓ i))
      = ∑ i ∈ T, (1 / 2 : ℝ) ^ (ℓ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    field_simp
  have hknn : (0 : ℝ) < ∑ i ∈ T, (1 / 2 : ℝ) ^ (ℓ i) := by
    refine Finset.sum_pos (fun i _ => by positivity) hT
  have hlogle : Real.logb 2 (∑ i ∈ T, (1 / 2 : ℝ) ^ (ℓ i)) ≤ 0 := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hknn hkraft
    simpa using this
  rw [hrhs] at hjensen
  -- the left-hand side is `logb 2 t − (1/t)∑ ℓᵢ`
  have hlhs : ∑ i ∈ T, (1 / (t : ℝ)) • Real.logb 2 ((t : ℝ) * (1 / 2 : ℝ) ^ (ℓ i))
      = Real.logb 2 (t : ℝ) - (∑ i ∈ T, (ℓ i : ℝ)) / (t : ℝ) := by
    have hterm : ∀ i ∈ T,
        (1 / (t : ℝ)) • Real.logb 2 ((t : ℝ) * (1 / 2 : ℝ) ^ (ℓ i))
          = (1 / (t : ℝ)) * (Real.logb 2 (t : ℝ) - (ℓ i : ℝ)) := by
      intro i _
      have hpow : Real.logb 2 ((1 / 2 : ℝ) ^ (ℓ i)) = -(ℓ i : ℝ) := by
        rw [Real.logb_pow]
        have : Real.logb 2 (1 / 2 : ℝ) = -1 := by
          rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
        rw [this]
        ring
      rw [smul_eq_mul, Real.logb_mul (ne_of_gt htpos) (by positivity), hpow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← ht]
    field_simp
  rw [hlhs] at hjensen
  linarith

/- **Rao's Lemma 5** (converse of Shannon's noiseless coding theorem, uniform distribution).
A prefix-free encoding of `t` objects has average length at least `log₂ t`. -/
theorem logb_card_le_avg_length {ι : Type*} {T : Finset ι} (hT : T.Nonempty)
    (E : ι → List Bool)
    (hpf : ∀ i ∈ T, ∀ j ∈ T, E i <+: E j → i = j)
    (hne : ∀ i ∈ T, E i ≠ []) :
    Real.logb 2 (T.card : ℝ) ≤ (∑ i ∈ T, ((E i).length : ℝ)) / (T.card : ℝ) := by
  classical
  refine logb_card_le_avg_of_kraft hT (fun i => (E i).length) ?_
  have hinj : ∀ i ∈ T, ∀ j ∈ T, E i = E j → i = j := fun i hi j hj h =>
    hpf i hi j hj (by rw [h])
  have himg : ∑ w ∈ T.image E, (1 / 2 : ℝ) ^ w.length
      = ∑ i ∈ T, (1 / 2 : ℝ) ^ (E i).length :=
    Finset.sum_image fun i hi j hj h => hinj i hi j hj h
  rw [← himg]
  refine kraft_le_one ?_ ?_
  · rintro u hu v hv huv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨i, hi, rfl⟩ := hu
    obtain ⟨j, hj, rfl⟩ := hv
    rw [hpf i hi j hj huv]
  · intro hmem
    obtain ⟨i, hi, hEi⟩ := Finset.mem_image.mp hmem
    exact hne i hi hEi

/- The form the encoding argument uses: if every object in `T` gets a prefix-free encoding of
length at most `ℓ`, then `|T| ≤ 2^ℓ`. -/
end Coding

end Sunflower
end

/-! Adapted from Sunflower.PrefixCode -/
section
/-
# Self-delimiting codes, with decoders

Rao's encoding argument is written the way encoding arguments always are: "encode `|χ(X,U)|`;
then encode `W ∪ χ(X,U)`; since `U` is fixed there are at most `N` choices, so this takes
`log N + 1` bits; …". Two things have to be true for that to be a proof — the pieces must
concatenate into something *decodable* (else Kraft does not apply), and the claimed lengths
must be right. Informally the first is left to the reader.

Here a code **carries its decoder**:

  `dec (enc i ++ rest) = some (i, rest)`.

That single law is what makes the argument work: it gives injectivity and prefix-freeness for
free (`Code.prefixFree`), and it composes — the decoder for a concatenation runs the decoders
in order, which is exactly the informal "since `U` has been fixed, there are `N` choices"
reasoning made checkable. Field lengths may depend on everything decoded so far, via
`Code.sigma`.

## Contents

* `Code`, `Code.prefixFree`, `Code.encInj` — the structure and its consequences;
* `tagCode` (one bit), `unaryCode` (`0^n1`, for a length not known to the decoder),
  `ofInjLen` / `ofCardLe` (fixed-width index into a set of known size), `Code.sigma`
  (dependent concatenation), `Code.prod`, `Code.comap` (restrict along an injection);
* `logb_card_le_of_code` — the payoff, via `Coding.card_le_of_encoding`: a code whose words
  are at most `ℓ` bits on a set `T` forces `log₂|T| ≤ ℓ`.

The lengths are additive by construction (`length_sigma`), so a Rao-style calculation becomes
an inequality between explicit sums rather than an appeal to "combining all of the above".
-/

open Finset

namespace Sunflower

namespace Coding

universe u v

/- A **self-delimiting code**: an encoder together with a decoder that consumes exactly the
codeword and returns the rest of the stream untouched. -/
structure Code (ι : Type u) where
  /- The encoder. -/
  enc : ι → List Bool
  /- The decoder: reads a codeword off the front, returns the value and the remainder. -/
  dec : List Bool → Option (ι × List Bool)
  /- The decoder inverts the encoder, whatever follows. -/
  dec_enc : ∀ (i : ι) (r : List Bool), dec (enc i ++ r) = some (i, r)

namespace Code

variable {ι : Type u} {κ : Type v}

/- **Codes are prefix-free**: if one codeword starts another, the values agree. Run the
decoder on the longer word — it must return both. -/
theorem prefixFree (C : Code ι) {i j : ι} (h : C.enc i <+: C.enc j) : i = j := by
  obtain ⟨r, hr⟩ := h
  have h1 : C.dec (C.enc j) = some (i, r) := by rw [← hr]; exact C.dec_enc i r
  have h2 : C.dec (C.enc j) = some (j, []) := by
    have := C.dec_enc j []
    rwa [List.append_nil] at this
  rw [h1] at h2
  exact (Prod.mk.injEq .. ▸ Option.some.inj h2).1

/-! ## The combinators -/
/- One bit. -/
def tagCode : Code Bool where
  enc b := [b]
  dec s := match s with
    | [] => none
    | b :: r => some (b, r)
  dec_enc := by intro b r; rfl

/- The unary decoder: count the `false`s up to the first `true`. -/
def unaryDec : List Bool → Option (ℕ × List Bool)
  | [] => none
  | true :: r => some (0, r)
  | false :: r => (unaryDec r).map fun p => (p.1 + 1, p.2)

/- `0^n 1` — for a natural number whose size the decoder does not know in advance. Rao uses
it for `|χ(X,U)|`, whose "trivial encoding" costs `|χ(X,U)| + 1` bits. -/
def unaryCode : Code ℕ where
  enc n := List.replicate n false ++ [true]
  dec := unaryDec
  dec_enc := by
    intro n
    induction n with
    | zero => intro r; rfl
    | succ n ih =>
        intro r
        rw [List.replicate_succ, List.cons_append, List.cons_append]
        show (unaryDec (List.replicate n false ++ [true] ++ r)).map _ = _
        rw [ih r]
        rfl

@[simp] lemma length_tagCode (b : Bool) : (tagCode.enc b).length = 1 := rfl

@[simp] lemma length_unaryCode (n : ℕ) : (unaryCode.enc n).length = n + 1 := by
  simp [unaryCode]

/- **Dependent concatenation**: encode `i`, then encode a value whose code may depend on `i`.
This is what "since `U` has been fixed, there are `N` choices" means formally — the second
decoder is chosen by what the first one returned. -/
def sigma {κ : ι → Type v} (C : Code ι) (D : ∀ i, Code (κ i)) : Code (Σ i, κ i) where
  enc p := C.enc p.1 ++ (D p.1).enc p.2
  dec s := (C.dec s).bind fun p => ((D p.1).dec p.2).map fun q => (⟨p.1, q.1⟩, q.2)
  dec_enc := by
    rintro ⟨i, x⟩ r
    show (C.dec (C.enc i ++ (D i).enc x ++ r)).bind _ = _
    rw [List.append_assoc, C.dec_enc]
    show ((D i).dec ((D i).enc x ++ r)).map _ = _
    rw [(D i).dec_enc]
    rfl

@[simp] lemma length_sigma {κ : ι → Type v} (C : Code ι) (D : ∀ i, Code (κ i))
    (p : Σ i, κ i) :
    ((C.sigma D).enc p).length = (C.enc p.1).length + ((D p.1).enc p.2).length := by
  simp [sigma]

/- Plain concatenation. -/
def prod (C : Code ι) (D : Code κ) : Code (ι × κ) where
  enc p := C.enc p.1 ++ D.enc p.2
  dec s := (C.dec s).bind fun p => (D.dec p.2).map fun q => ((p.1, q.1), q.2)
  dec_enc := by
    rintro ⟨i, x⟩ r
    show (C.dec (C.enc i ++ D.enc x ++ r)).bind _ = _
    rw [List.append_assoc, C.dec_enc]
    show (D.dec (D.enc x ++ r)).map _ = _
    rw [D.dec_enc]
    rfl

@[simp] lemma length_prod (C : Code ι) (D : Code κ) (p : ι × κ) :
    ((C.prod D).enc p).length = (C.enc p.1).length + (D.enc p.2).length := by
  simp [prod]

open scoped Classical in
/- Restrict a code along an injection: to encode `ι'`, encode its image in `ι`. -/
noncomputable def comap (C : Code ι) (f : κ → ι) (hf : Function.Injective f) : Code κ where
  enc x := C.enc (f x)
  dec s := (C.dec s).bind fun p =>
    if h : ∃ x, f x = p.1 then some (Classical.choose h, p.2) else none
  dec_enc := by
    intro x r
    show (C.dec (C.enc (f x) ++ r)).bind _ = _
    rw [C.dec_enc]
    have hex : ∃ y, f y = f x := ⟨x, rfl⟩
    show (if h : ∃ y, f y = f x then some (Classical.choose h, r) else none) = _
    rw [dif_pos hex, hf (Classical.choose_spec hex)]

@[simp] lemma length_comap (C : Code ι) (f : κ → ι) (hf : Function.Injective f) (x : κ) :
    ((C.comap f hf).enc x).length = (C.enc (f x)).length := rfl

open scoped Classical in
/- A fixed-width code from any injection with constant-length values. -/
noncomputable def ofInjLen (f : ι → List Bool) (k : ℕ) (hlen : ∀ i, (f i).length = k)
    (hinj : Function.Injective f) : Code ι where
  enc := f
  dec s := if h : ∃ i, f i = s.take k then some (Classical.choose h, s.drop k) else none
  dec_enc := by
    intro i r
    have htake : (f i ++ r).take k = f i := by
      rw [← hlen i]; exact List.take_left ..
    have hdrop : (f i ++ r).drop k = r := by
      rw [← hlen i]; exact List.drop_left ..
    have hex : ∃ j, f j = (f i ++ r).take k := ⟨i, htake.symm⟩
    show (if h : ∃ j, f j = (f i ++ r).take k then some (Classical.choose h, _) else none) = _
    rw [dif_pos hex, hdrop]
    have hfeq : f (Classical.choose hex) = f i := by
      rw [Classical.choose_spec hex, htake]
    rw [hinj hfeq]

/- **Fixed-width index into a finite set**: `k` bits suffice for a type of size `≤ 2^k`. This
is the workhorse — "encode `S` inside the class `τ`, which has at most `φ` elements" becomes
`ofCardLe` at `k = ⌈log₂ φ⌉`. -/
noncomputable def ofCardLe (ι : Type u) [Fintype ι] (k : ℕ) (h : Fintype.card ι ≤ 2 ^ k) :
    Code ι :=
  let e : ι ↪ (Fin k → Bool) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using h))
  ofInjLen (fun i => List.ofFn (e i)) k (fun i => by simp)
    (fun i j hij => e.injective (List.ofFn_injective hij))

lemma length_ofCardLe (ι : Type u) [Fintype ι] (k : ℕ) (h : Fintype.card ι ≤ 2 ^ k) (i : ι) :
    ((ofCardLe ι k h).enc i).length = k := by
  simp [ofCardLe, ofInjLen]

/- The decoder for `byCases`: read the tag, then run the corresponding branch decoder. -/
noncomputable def byCasesDec {ι : Type u} {Q : ι → Prop}
    (C₁ : Code {i // ¬ Q i}) (C₂ : Code {i // Q i}) :
    List Bool → Option (ι × List Bool)
  | [] => none
  | true :: r => (C₂.dec r).map fun p => (p.1.1, p.2)
  | false :: r => (C₁.dec r).map fun p => (p.1.1, p.2)

/- **Case analysis**: a tag bit, then the code of the branch it selects. This is Rao's "the
first bit of the encoding is set to 0/1, and we proceed like this". Writing it directly rather
than as a `sigma` over `Bool` keeps the branch types out of a dependent pair, so injectivity
stays a matter of `Option` matching. -/
noncomputable def byCases {ι : Type u} (Q : ι → Prop) [DecidablePred Q]
    (C₁ : Code {i // ¬ Q i}) (C₂ : Code {i // Q i}) : Code ι where
  enc i := if h : Q i then true :: C₂.enc ⟨i, h⟩ else false :: C₁.enc ⟨i, h⟩
  dec := byCasesDec C₁ C₂
  dec_enc := by
    intro i r
    by_cases h : Q i
    · simp only [dif_pos h, List.cons_append, byCasesDec, C₂.dec_enc, Option.map_some]
    · simp only [dif_neg h, List.cons_append, byCasesDec, C₁.dec_enc, Option.map_some]

/- The tag costs exactly one bit. -/
lemma length_byCases {ι : Type u} (Q : ι → Prop) [DecidablePred Q]
    (C₁ : Code {i // ¬ Q i}) (C₂ : Code {i // Q i}) (i : ι) :
    ((byCases Q C₁ C₂).enc i).length
      = 1 + (if h : Q i then (C₂.enc ⟨i, h⟩).length else (C₁.enc ⟨i, h⟩).length) := by
  by_cases h : Q i
  · rw [byCases]
    simp only [dif_pos h, List.length_cons]
    omega
  · rw [byCases]
    simp only [dif_neg h, List.length_cons]
    omega

/- A length bound for the two branches gives one for the whole code. -/
/- Codewords of a `byCases` code are nonempty — the tag alone guarantees it, which is the
side condition Kraft needs. -/
lemma byCases_enc_ne_nil {ι : Type u} (Q : ι → Prop) [DecidablePred Q]
    (C₁ : Code {i // ¬ Q i}) (C₂ : Code {i // Q i}) (i : ι) :
    (byCases Q C₁ C₂).enc i ≠ [] := by
  rw [byCases]
  by_cases h : Q i
  · simp only [dif_pos h]; exact List.cons_ne_nil _ _
  · simp only [dif_neg h]; exact List.cons_ne_nil _ _

/- **Encode a member of a known finite set** in `k` bits, whenever `|T| ≤ 2^k`. Rao's
"encode `S` inside `τ(A,X,V)`, whose size is at most `φ(X,V)`". -/
noncomputable def memCode {ι : Type u} (T : Finset ι) (k : ℕ) (h : T.card ≤ 2 ^ k) :
    Code {x // x ∈ T} :=
  ofCardLe {x // x ∈ T} k (by rwa [Fintype.card_coe])

@[simp] lemma length_memCode {ι : Type u} (T : Finset ι) (k : ℕ) (h : T.card ≤ 2 ^ k)
    (x : {x // x ∈ T}) : ((memCode T k h).enc x).length = k :=
  length_ofCardLe _ k _ x

/- **Encode a subset of a known finite set** in `|s|` bits — one per element, which is what
"this takes `|χ(X,U)|` bits" means in Rao's steps (c) and (e). -/
noncomputable def powersetCode {α : Type u} [DecidableEq α] (s : Finset α) :
    Code {t // t ∈ s.powerset} :=
  memCode s.powerset s.card (by rw [Finset.card_powerset])

@[simp] lemma length_powersetCode {α : Type u} [DecidableEq α] (s : Finset α)
    (t : {t // t ∈ s.powerset}) : ((powersetCode s).enc t).length = s.card :=
  length_memCode _ _ _ t

end Code

/- **The payoff.** A code whose words are at most `ℓ` bits long on a nonempty `T` forces
`log₂|T| ≤ ℓ`. This is Rao's Lemma 5 applied to a concrete encoding: exhibit the code, bound
its lengths, read off a bound on the number of objects. -/
/- **The contraction step of an encoding argument.** If the objects of `P` — at least `N` of
them — are encoded in
  `log₂ N + A·f i − B·g i`
bits, then `B·∑ g ≤ A·∑ f`. This is Rao's "applying Lemma 5, we conclude that the expected
length must satisfy … and so `E|χ(X,W)| ≤ (2/3)·E|χ(X,U)|`", with `A/B ≤ 2/3` supplying the
factor: the encoding cannot beat `log₂` of the number of objects, so whatever it *saves* on
`g` it must have spent on `f`.
Both of Rao's cases produce a code of exactly this shape, so this is the only place the coding
layer meets the combinatorics. -/
theorem sum_le_of_code {ι : Type u} (C : Code ι) {P : Finset ι} (hP : P.Nonempty)
    {N A B : ℝ} {f g : ι → ℝ} (hN : 0 < N) (hcard : N ≤ (P.card : ℝ))
    (hne : ∀ i ∈ P, C.enc i ≠ [])
    (hlen : ∀ i ∈ P, ((C.enc i).length : ℝ) ≤ Real.logb 2 N + A * f i - B * g i) :
    B * ∑ i ∈ P, g i ≤ A * ∑ i ∈ P, f i := by
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
  -- Lemma 5: the average length is at least `log₂|P|`
  have h1 : Real.logb 2 (P.card : ℝ) ≤ (∑ i ∈ P, ((C.enc i).length : ℝ)) / (P.card : ℝ) :=
    logb_card_le_avg_length hP C.enc (fun i _ j _ h => C.prefixFree h) hne
  -- and at most `log₂ N + (A·∑f − B·∑g)/|P|`
  have h2 : (∑ i ∈ P, ((C.enc i).length : ℝ))
      ≤ (P.card : ℝ) * Real.logb 2 N + (A * ∑ i ∈ P, f i - B * ∑ i ∈ P, g i) := by
    calc (∑ i ∈ P, ((C.enc i).length : ℝ))
        ≤ ∑ i ∈ P, (Real.logb 2 N + A * f i - B * g i) := Finset.sum_le_sum hlen
      _ = (P.card : ℝ) * Real.logb 2 N + (A * ∑ i ∈ P, f i - B * ∑ i ∈ P, g i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.mul_sum]
          ring
  -- `log₂ N ≤ log₂|P|` closes it
  have h3 : Real.logb 2 N ≤ Real.logb 2 (P.card : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hN hcard
  have h4 : (P.card : ℝ) * Real.logb 2 (P.card : ℝ) ≤ ∑ i ∈ P, ((C.enc i).length : ℝ) := by
    rw [le_div_iff₀ hPpos] at h1
    linarith [h1]
  nlinarith [h2, h3, h4, hPpos]

/- A code that begins with a tag bit never has an empty codeword, which is the side condition
Kraft needs. Rao's encoding does begin with a case bit. -/
/-! ## Sanity checks
Small round-trips, exercising the combinators the way the encoding argument will. -/
example : (Code.tagCode.prod Code.unaryCode).enc (true, 2) = [true, false, false, true] := rfl

example : (Code.tagCode.prod Code.unaryCode).dec ([true, false, false, true] ++ [false, true])
    = some ((true, 2), [false, true]) :=
  (Code.tagCode.prod Code.unaryCode).dec_enc (true, 2) [false, true]

example (b : Bool) (n : ℕ) :
    ((Code.tagCode.prod Code.unaryCode).enc (b, n)).length = n + 2 := by
  rw [Code.length_prod, Code.length_tagCode, Code.length_unaryCode]
  show 1 + (n + 1) = n + 2
  omega

/- **A record of Rao's shape**: a number in unary, then a member of a class whose *width
depends on that number*. This is the dependency the informal argument leaves implicit
("since `|χ(X,U)|` has been encoded, there are at most `φ` choices"), and `Code.sigma` is
where it becomes a proof obligation rather than a remark. -/
noncomputable example {ι : Type} (T : ℕ → Finset ι) (N : ℕ → ℕ)
    (h : ∀ a, (T a).card ≤ 2 ^ N a) : Code (Σ a : ℕ, {x // x ∈ T a}) :=
  Code.unaryCode.sigma fun a => Code.memCode (T a) (N a) (h a)

/- …and its length is the sum of the field widths, by construction. -/
example {ι : Type} (T : ℕ → Finset ι) (N : ℕ → ℕ) (h : ∀ a, (T a).card ≤ 2 ^ N a)
    (a : ℕ) (x : {x // x ∈ T a}) :
    ((Code.unaryCode.sigma fun a => Code.memCode (T a) (N a) (h a)).enc ⟨a, x⟩).length
      = (a + 1) + N a := by
  rw [Code.length_sigma, Code.length_unaryCode, Code.length_memCode]

end Coding

end Sunflower
end

/-! Adapted from Sunflower.RaoEncoding -/
section
/-
# Rao's one-step contraction: the pieces before the encoding

Rao's Lemma 4 is proved by fixing `U`, sampling a `v`-set `V ⊆ X \ U`, writing `W = U ∪ V`,
and showing

  `E_{V,S} |χ(S,W)| ≤ (2/3) · E_S |χ(S,U)|`

by exhibiting a prefix-free encoding of the pairs `(V,S)` whose length is
`log(R^w·C(n−u,v)) + a·|χ(S,U)| − b·|χ(S,W)|` with `a/b ≤ 2/3`, then applying Lemma 5.

This file collects the parts of that argument that contain **no encoding**, which is where
the mathematics actually is:

* `sum_choose_le_pow` — the binomial estimate `∑_{i≤a} C(m,v+i) ≤ C(m,v)·(m/v)^a` behind
  Rao's step (b) ("since `U` has been fixed, there are … choices for `W ∪ χ(X,U)`");
* `chi_card_le_inter` — his step (d): the set the encoder has *already* written down,
  `χ(j,U) ∩ χ(S,U)`, is at least as big as `|χ(S,W)|`. This is what makes the encoding pay
  for itself: `|χ(S,W)|` bits are saved because that many bits were already determined.
* `jWitness` — the auxiliary minimizer `j` of step (c), as a function of the data the decoder
  has, which is what makes it usable in an encoding at all.

The `τ`/`φ` classes and the two cases come next; nothing here depends on them.
-/

open Finset

namespace Sunflower

namespace Rao

/-! ## The binomial estimate

`W ∪ χ(S,U)` differs from `V` by at most `|χ(S,U)|` elements, so the number of choices for it
is `∑_{i ≤ a} C(n−u, v+i)`. Rao bounds that by `C(n−u,v)·(n/v)^a`, via `C(m+a, v+a)`. -/

/- Adding `a` to both arguments dominates the sum of the `a+1` slices: choosing `v+a` from
`m+a` can be done by first choosing which of the `a` new elements to use. -/
theorem sum_choose_le_choose_add (m v : ℕ) :
    ∀ a : ℕ, ∑ i ∈ Finset.range (a + 1), m.choose (v + i) ≤ (m + a).choose (v + a) := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Finset.sum_range_succ]
      have h1 : m.choose (v + (a + 1)) ≤ (m + a).choose (v + a + 1) := by
        have : m ≤ m + a := Nat.le_add_right _ _
        calc m.choose (v + (a + 1)) = m.choose (v + a + 1) := by ring_nf
          _ ≤ (m + a).choose (v + a + 1) := Nat.choose_le_choose _ this
      have h2 : (m + a).choose (v + a) + (m + a).choose (v + a + 1)
          = (m + (a + 1)).choose (v + (a + 1)) := by
        rw [show m + (a + 1) = (m + a) + 1 by ring, show v + (a + 1) = (v + a) + 1 by ring,
          Nat.choose_succ_succ']
      omega

/- `C(m+a, v+a) ≤ C(m,v)·(m/v)^a` for `1 ≤ v ≤ m`: each step multiplies by
`(m+t)/(v+t) ≤ m/v`. -/
theorem choose_add_le_pow {m v : ℕ} (hv : 1 ≤ v) (hvm : v ≤ m) :
    ∀ a : ℕ, (((m + a).choose (v + a) : ℕ) : ℝ) ≤ (m.choose v : ℝ) * ((m : ℝ) / v) ^ a := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hmv : (v : ℝ) ≤ (m : ℝ) := by exact_mod_cast hvm
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
      -- `(m+a+1)·C(m+a, v+a) = C(m+a+1, v+a+1)·(v+a+1)`
      have hkey : ((m + a) + 1) * (m + a).choose (v + a)
          = ((m + a) + 1).choose ((v + a) + 1) * ((v + a) + 1) :=
        Nat.add_one_mul_choose_eq _ _
      have hkeyR : (((m + a) + 1 : ℕ) : ℝ) * ((m + a).choose (v + a) : ℝ)
          = (((m + a) + 1).choose ((v + a) + 1) : ℝ) * (((v + a) + 1 : ℕ) : ℝ) := by
        exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) hkey
      have hden : (0 : ℝ) < ((v + a : ℕ) : ℝ) + 1 := by positivity
      have hstep : ((((m + a) + 1).choose ((v + a) + 1) : ℕ) : ℝ)
          = ((m + a).choose (v + a) : ℝ) * ((((m + a) : ℕ) : ℝ) + 1) / ((((v + a) : ℕ) : ℝ) + 1) := by
        field_simp at hkeyR ⊢
        push_cast at hkeyR ⊢
        linarith [hkeyR]
      -- `(m+a+1)/(v+a+1) ≤ m/v`
      have hratio : ((((m + a) : ℕ) : ℝ) + 1) / ((((v + a) : ℕ) : ℝ) + 1) ≤ (m : ℝ) / v := by
        rw [div_le_div_iff₀ (by positivity) hv0]
        push_cast
        nlinarith [hmv, hv0, (by positivity : (0:ℝ) ≤ (a:ℝ))]
      have hnn : (0 : ℝ) ≤ ((m + a).choose (v + a) : ℝ) := by positivity
      calc ((((m + (a+1)).choose (v + (a+1)) : ℕ)) : ℝ)
          = (((m + a).choose (v + a) : ℝ)) * ((((m + a) : ℕ) : ℝ) + 1) / ((((v + a) : ℕ) : ℝ) + 1) := by
            rw [show m + (a+1) = (m + a) + 1 by ring, show v + (a+1) = (v + a) + 1 by ring]
            exact hstep
        _ = ((m + a).choose (v + a) : ℝ) * (((((m + a) : ℕ) : ℝ) + 1) / ((((v + a) : ℕ) : ℝ) + 1)) := by
            ring
        _ ≤ ((m + a).choose (v + a) : ℝ) * ((m : ℝ) / v) := by
            exact mul_le_mul_of_nonneg_left hratio hnn
        _ ≤ ((m.choose v : ℝ) * ((m : ℝ) / v) ^ a) * ((m : ℝ) / v) := by
            refine mul_le_mul_of_nonneg_right ih (by positivity)
        _ = (m.choose v : ℝ) * ((m : ℝ) / v) ^ (a + 1) := by ring

/- **Rao's step (b) estimate.** The `a+1` slices `C(m,v), …, C(m,v+a)` sum to at most
`C(m,v)·(m/v)^a`. -/
theorem sum_choose_le_pow {m v : ℕ} (hv : 1 ≤ v) (hvm : v ≤ m) (a : ℕ) :
    (∑ i ∈ Finset.range (a + 1), (m.choose (v + i) : ℝ)) ≤ (m.choose v : ℝ) * ((m : ℝ) / v) ^ a := by
  have h1 : (∑ i ∈ Finset.range (a + 1), (m.choose (v + i) : ℝ))
      = ((∑ i ∈ Finset.range (a + 1), m.choose (v + i) : ℕ) : ℝ) := by push_cast; rfl
  rw [h1]
  refine le_trans ?_ (choose_add_le_pow hv hvm a)
  exact_mod_cast sum_choose_le_choose_add m v a

/-! ## The slice ratio

Case 2 needs the other direction: a *fixed* `t`-set `Y` is contained in a uniformly random
`v`-subset of an `m`-set with probability `C(m−t, v−t)/C(m,v) ≤ (v/(m−t))^t` — Rao's "`V`
includes `χ(y,U) \ B` with probability at most `(v/(n−u−k))^{|χ(X,U)|−|B|}`".

Stated additively (`m = m' + t`, `v = v' + t`) so that no `ℕ` subtraction appears, and
division-free. -/

/- The descending-product identity `C(m',v')·∏_{j<t}(m'+j+1) = C(m'+t,v'+t)·∏_{j<t}(v'+j+1)`,
each step being `(n+1)·C(n,k) = C(n+1,k+1)·(k+1)`. -/
theorem choose_add_prod (m' v' : ℕ) : ∀ t : ℕ,
    (m'.choose v' : ℝ) * ∏ j ∈ Finset.range t, ((m' + j + 1 : ℕ) : ℝ)
      = ((m' + t).choose (v' + t) : ℝ) * ∏ j ∈ Finset.range t, ((v' + j + 1 : ℕ) : ℝ) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      have hstep : ((m' + t) + 1 : ℕ) * (m' + t).choose (v' + t)
          = ((m' + t) + 1).choose ((v' + t) + 1) * ((v' + t) + 1) :=
        Nat.add_one_mul_choose_eq _ _
      have hstepR : (((m' + t) + 1 : ℕ) : ℝ) * (((m' + t).choose (v' + t) : ℕ) : ℝ)
          = ((((m' + t) + 1).choose ((v' + t) + 1) : ℕ) : ℝ) * ((((v' + t) + 1 : ℕ)) : ℝ) := by
        exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) hstep
      calc (m'.choose v' : ℝ) * ∏ j ∈ Finset.range (t + 1), ((m' + j + 1 : ℕ) : ℝ)
          = ((m'.choose v' : ℝ) * ∏ j ∈ Finset.range t, ((m' + j + 1 : ℕ) : ℝ))
              * ((m' + t + 1 : ℕ) : ℝ) := by
            rw [Finset.prod_range_succ]; ring
        _ = (((m' + t).choose (v' + t) : ℝ) * ∏ j ∈ Finset.range t, ((v' + j + 1 : ℕ) : ℝ))
              * ((m' + t + 1 : ℕ) : ℝ) := by rw [ih]
        _ = ((((m' + t) + 1 : ℕ) : ℝ) * (((m' + t).choose (v' + t) : ℕ) : ℝ))
              * ∏ j ∈ Finset.range t, ((v' + j + 1 : ℕ) : ℝ) := by ring
        _ = (((((m' + t) + 1).choose ((v' + t) + 1) : ℕ)) : ℝ) * ((((v' + t) + 1 : ℕ)) : ℝ)
              * ∏ j ∈ Finset.range t, ((v' + j + 1 : ℕ) : ℝ) := by rw [hstepR]
        _ = ((m' + (t + 1)).choose (v' + (t + 1)) : ℝ)
              * ∏ j ∈ Finset.range (t + 1), ((v' + j + 1 : ℕ) : ℝ) := by
            rw [Finset.prod_range_succ, show m' + (t + 1) = (m' + t) + 1 by ring,
              show v' + (t + 1) = (v' + t) + 1 by ring]
            ring

/- **The slice-ratio estimate**, division-free: `C(m',v')·m'^t ≤ C(m'+t, v'+t)·(v'+t)^t`,
i.e. `C(m−t,v−t)/C(m,v) ≤ (v/(m−t))^t` after dividing. -/
theorem choose_mul_pow_le (m' v' t : ℕ) :
    (m'.choose v' : ℝ) * (m' : ℝ) ^ t
      ≤ ((m' + t).choose (v' + t) : ℝ) * (((v' + t : ℕ) : ℝ)) ^ t := by
  have hid := choose_add_prod m' v' t
  have hlow : (m' : ℝ) ^ t ≤ ∏ j ∈ Finset.range t, ((m' + j + 1 : ℕ) : ℝ) := by
    calc (m' : ℝ) ^ t = ∏ _j ∈ Finset.range t, (m' : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range t, ((m' + j + 1 : ℕ) : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
          have : m' ≤ m' + j + 1 := by omega
          exact_mod_cast this
  have hhigh : ∏ j ∈ Finset.range t, ((v' + j + 1 : ℕ) : ℝ) ≤ (((v' + t : ℕ) : ℝ)) ^ t := by
    calc ∏ j ∈ Finset.range t, ((v' + j + 1 : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range t, (((v' + t : ℕ) : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
          rw [Finset.mem_range] at hj
          have : v' + j + 1 ≤ v' + t := by omega
          exact_mod_cast this
      _ = (((v' + t : ℕ) : ℝ)) ^ t := by rw [Finset.prod_const, Finset.card_range]
  calc (m'.choose v' : ℝ) * (m' : ℝ) ^ t
      ≤ (m'.choose v' : ℝ) * ∏ j ∈ Finset.range t, ((m' + j + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = ((m' + t).choose (v' + t) : ℝ) * ∏ j ∈ Finset.range t, ((v' + j + 1 : ℕ) : ℝ) := hid
    _ ≤ ((m' + t).choose (v' + t) : ℝ) * (((v' + t : ℕ) : ℝ)) ^ t :=
        mul_le_mul_of_nonneg_left hhigh (by positivity)

/-! ## Counting the `V`s that swallow a fixed set

Case 2 needs: for a *fixed* `Y`, how many `v`-subsets `V` of the ground set contain it. The
answer is exact — remove `Y` and count freely — and combining with `choose_mul_pow_le` gives
Rao's "`V` includes `χ(y,U) \ B` with probability at most `(v/(n−u−k))^{|χ(X,U)|−|B|}`". -/

variable {α : Type*} [DecidableEq α]

/- The `v`-subsets of `X` containing a fixed `Y ⊆ X` biject with the `(v−|Y|)`-subsets of
`X \ Y`, so there are `C(|X|−|Y|, v−|Y|)` of them. -/
theorem card_filter_superset {X Y : Finset α} (hYX : Y ⊆ X) {v : ℕ} (hYv : Y.card ≤ v) :
    ((X.powersetCard v).filter (fun V => Y ⊆ V)).card
      = ((X.card - Y.card).choose (v - Y.card)) := by
  classical
  have hcard : (X \ Y).card = X.card - Y.card := Finset.card_sdiff_of_subset hYX
  rw [← hcard, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun V => V \ Y) (fun T => T ∪ Y) ?_ ?_ ?_ ?_
  · intro V hV
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_powersetCard] at hV ⊢
    refine ⟨Finset.sdiff_subset_sdiff hV.1.1 (Finset.Subset.refl _), ?_⟩
    rw [Finset.card_sdiff_of_subset hV.2, hV.1.2]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.coe_filter,
      Set.mem_ofPred_eq] at hT ⊢
    have hTX : T ⊆ X := le_trans hT.1 Finset.sdiff_subset
    refine ⟨⟨Finset.union_subset hTX hYX, ?_⟩, Finset.subset_union_right⟩
    have hdisj : Disjoint T Y := by
      refine Finset.disjoint_left.mpr fun x hx hxY => ?_
      exact (Finset.mem_sdiff.mp (hT.1 hx)).2 hxY
    rw [Finset.card_union_of_disjoint hdisj, hT.2]
    omega
  · intro V hV
    simp only [Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_powersetCard] at hV
    exact Finset.sdiff_union_of_subset hV.2
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    refine Finset.union_sdiff_cancel_right ?_
    refine Finset.disjoint_left.mpr fun x hx hxY => ?_
    exact (Finset.mem_sdiff.mp (hT.1 hx)).2 hxY

/- **The case-2 slice bound.** The fraction of `v`-subsets of `X` containing a fixed `Y` is at
most `(v/(|X|−|Y|))^{|Y|}`, in division-free form. -/
theorem card_filter_superset_le {X Y : Finset α} (hYX : Y ⊆ X) {v : ℕ} (hYv : Y.card ≤ v)
    (_hvX : v ≤ X.card) :
    ((((X.powersetCard v).filter (fun V => Y ⊆ V)).card : ℕ) : ℝ)
        * ((X.card - Y.card : ℕ) : ℝ) ^ Y.card
      ≤ ((X.card.choose v : ℕ) : ℝ) * (v : ℝ) ^ Y.card := by
  have hYX' : Y.card ≤ X.card := Finset.card_le_card hYX
  have h := choose_mul_pow_le (X.card - Y.card) (v - Y.card) Y.card
  rw [card_filter_superset hYX hYv]
  have e1 : (X.card - Y.card) + Y.card = X.card := by omega
  have e2 : (v - Y.card) + Y.card = v := by omega
  rw [e1, e2] at h
  exact h

/-! ## Step (d): the encoder has already paid for `|χ(S,W)|`

Rao's key claim, and the reason the encoding gains anything. The encoder writes down
`χ(j,U) ∩ χ(S,U)` for an auxiliary member `j`; that set is at least as large as `|χ(S,W)|`,
so those bits are not spent twice. -/

variable {α : Type*} [DecidableEq α] {𝓕 : Finset (Finset α)} {S U W : Finset α}

/- **Rao's step (d).** If `j`'s residual at `U` is contained in `W ∪ χ(S,U)`, then the
already-encoded set `χ(j,U) ∩ χ(S,U)` has size at least `|χ(S,W)|`.

The witness `T` behind `χ(j,U)` is a member of `𝓕` sitting inside `S ∪ W`, so minimality of
`χ(S,W)` bounds it by `|T \ W|`; and `T \ W` lands inside both `χ(j,U)` (as `U ⊆ W`) and
`χ(S,U)` (as `χ(j,U) ⊆ W ∪ χ(S,U)`). -/
theorem chi_card_le_inter {j : Finset α} (hS : S ∈ 𝓕) (hj : j ∈ 𝓕) (hUW : U ⊆ W)
    (hjsub : chi 𝓕 j U ⊆ W ∪ chi 𝓕 S U) :
    (chi 𝓕 S W).card ≤ ((chi 𝓕 j U) ∩ (chi 𝓕 S U)).card := by
  classical
  set T : Finset α := chiWitness 𝓕 j U with hT
  have hTF : T ∈ 𝓕 := chiWitness_mem hj
  have hTU : T \ U = chi 𝓕 j U := rfl
  -- `T ⊆ S ∪ W`
  have hTSW : T ⊆ S ∪ W := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Finset.mem_union_right _ (hUW hxU)
    · have hxchi : x ∈ chi 𝓕 j U := by rw [← hTU]; exact Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      rcases Finset.mem_union.mp (hjsub hxchi) with h | h
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (chi_subset hS h)
  -- minimality of `χ(S,W)`
  have hmin : (chi 𝓕 S W).card ≤ (T \ W).card := chi_card_le_of_cand hS hTF hTSW
  -- `T \ W ⊆ χ(j,U) ∩ χ(S,U)`
  have hsub : T \ W ⊆ (chi 𝓕 j U) ∩ (chi 𝓕 S U) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hxj : x ∈ chi 𝓕 j U := by
      rw [← hTU]
      exact Finset.mem_sdiff.mpr ⟨hx.1, fun hxU => hx.2 (hUW hxU)⟩
    refine Finset.mem_inter.mpr ⟨hxj, ?_⟩
    rcases Finset.mem_union.mp (hjsub hxj) with h | h
    · exact absurd h hx.2
    · exact h
  exact le_trans hmin (Finset.card_le_card hsub)

/-! ## The auxiliary minimizer `j`

Rao: "Let `j` be such that `χ(j,U) ⊆ W ∪ χ(X,U)`, and `|χ(j,U)|` is minimized." The point of
choosing it canonically is that the *decoder* can recompute it from `U` and `W ∪ χ(S,U)`,
which are exactly the fields already written; the encoder therefore needs no bits for it. -/

/- The members whose `U`-residual has been covered by what is already encoded. -/
noncomputable def jCands (𝓕 : Finset (Finset α)) (U D : Finset α) : Finset (Finset α) :=
  𝓕.filter fun T => chi 𝓕 T U ⊆ D

lemma mem_jCands {D T : Finset α} : T ∈ jCands 𝓕 U D ↔ T ∈ 𝓕 ∧ chi 𝓕 T U ⊆ D := by
  rw [jCands, Finset.mem_filter]

/- `S` itself is a candidate, for `D = W ∪ χ(S,U)`. -/
lemma mem_jCands_self (hS : S ∈ 𝓕) : S ∈ jCands 𝓕 U (W ∪ chi 𝓕 S U) :=
  mem_jCands.mpr ⟨hS, Finset.subset_union_right⟩

/- The canonical `j`: a candidate minimizing `|χ(j,U)|`. A function of `(𝓕, U, D)` only —
and `D = W ∪ χ(S,U)` is a field of the encoding, so the decoder has it. -/
noncomputable def jWitness (𝓕 : Finset (Finset α)) (U D : Finset α) : Finset α :=
  if h : (jCands 𝓕 U D).Nonempty then
    Classical.choose (Finset.exists_min_image (jCands 𝓕 U D) (fun T => (chi 𝓕 T U).card) h)
  else ∅

lemma jWitness_mem_cands {D : Finset α} (h : (jCands 𝓕 U D).Nonempty) :
    jWitness 𝓕 U D ∈ jCands 𝓕 U D := by
  rw [jWitness, dif_pos h]
  exact (Classical.choose_spec
    (Finset.exists_min_image (jCands 𝓕 U D) (fun T => (chi 𝓕 T U).card) h)).1

lemma jWitness_min {D : Finset α} (h : (jCands 𝓕 U D).Nonempty) {T : Finset α}
    (hT : T ∈ jCands 𝓕 U D) :
    (chi 𝓕 (jWitness 𝓕 U D) U).card ≤ (chi 𝓕 T U).card := by
  rw [jWitness, dif_pos h]
  exact (Classical.choose_spec
    (Finset.exists_min_image (jCands 𝓕 U D) (fun T => (chi 𝓕 T U).card) h)).2 T hT

/- Step (d) at the canonical `j`: what the encoder has written down is big enough. -/
theorem chi_card_le_inter_jWitness (hS : S ∈ 𝓕) (hUW : U ⊆ W) :
    (chi 𝓕 S W).card
      ≤ ((chi 𝓕 (jWitness 𝓕 U (W ∪ chi 𝓕 S U)) U) ∩ (chi 𝓕 S U)).card := by
  have hne : (jCands 𝓕 U (W ∪ chi 𝓕 S U)).Nonempty := ⟨S, mem_jCands_self hS⟩
  have hmem := jWitness_mem_cands hne
  rw [mem_jCands] at hmem
  exact chi_card_le_inter hS hmem.1 hUW hmem.2

/- The encoder writes `χ(j,U) ∩ χ(S,U)` as a subset of `χ(S,U)`, so `|χ(S,U)|` bits suffice —
and by `chi_card_le_inter_jWitness` at least `|χ(S,W)|` of them were forced. -/
/- Rao's `j` is also at most as costly as `S`: `|χ(j,U)| ≤ |χ(S,U)|`, which is what lets the
encoding of `χ(j,U) ∩ χ(S,U)` fit in `|χ(S,U)|` bits. -/
lemma jWitness_card_le (hS : S ∈ 𝓕) :
    (chi 𝓕 (jWitness 𝓕 U (W ∪ chi 𝓕 S U)) U).card ≤ (chi 𝓕 S U).card :=
  jWitness_min ⟨S, mem_jCands_self hS⟩ (mem_jCands_self hS)

/-! ## The class `τ`, and what the decoder knows

Rao's

  `τ(A,X,V) = {y : A ⊆ χ(y,U) ⊆ V ∪ χ(X,U), |χ(y,U)| = |χ(X,U)|}`

is written as a function of `X` and `V`, but for it to be usable in an encoding it must be a
function of **fields already decoded**. It is: `V ∪ χ(X,U)` is field (3), `|χ(X,U)|` is field
(2), and `A` is field (4). So `tau` below takes `(A, D, a)` — no `S`, no `V`.

Note `χ(T,U)` never meets `U`, so `⊆ V ∪ χ(S,U)` and `⊆ W ∪ χ(S,U)` define the same class;
the second form is used here since `W ∪ χ(S,U)` is what gets encoded.

### An implicit decoding dependency in the paper's case 1

Rao's steps (c)–(d) encode `χ(j,U) ∩ χ(X,U)` and then say: "Let `A` be the lexicographically
first subset of `χ(j,U) ∩ χ(X,U)` of size `|χ(X,W)|`. … we can encode `X` using a binary
string of length at most `log(φ(X,V)) + 1`."

Under the sequential, field-by-field reading formalized here, the decoder cannot yet determine
the next width: that field has length `log φ(X,V) + 1`, and

  `φ(X,V) = R^w·(ρv/n)^{|χ(X,U)|}·(vR/n)^{−|χ(X,W)|}`

depends on `|χ(X,W)|`, which is not among the decoded fields — `A` is *defined* from it rather
than transmitted. The formalized resolution is to **encode `A` itself** as a subset of
`χ(j,U)` (which the decoder knows, since `j` is a function of `U` and field (3)). That is the
same `|χ(j,U)| ≤ |χ(S,U)|` bits Rao budgets for step (c), and now `|χ(X,W)| = |A|` is
read off the field, so `φ` — and the next field's width — is determined.

With `A` transmitted the fields are
(1) case bit, (2) `|χ(S,U)|` in unary, (3) `W ∪ χ(S,U)`, (4) `A`, (5) `S` within
`τ(A,D,a)`, (6) `V ∩ χ(S,U)`, and the total is
`log(R^w·C(n−u,v)) + a·(log ρ + 3) − b·log(vR/n) + 4`, which is Rao's bound with `c = 3`. -/

/- Rao's `τ`, as a function of decoded fields only: the members whose `U`-residual contains
`A`, sits inside `D`, and has size `a`. -/
noncomputable def tau (𝓕 : Finset (Finset α)) (U A D : Finset α) (a : ℕ) :
    Finset (Finset α) :=
  𝓕.filter fun T => A ⊆ chi 𝓕 T U ∧ chi 𝓕 T U ⊆ D ∧ (chi 𝓕 T U).card = a

lemma mem_tau {A D T : Finset α} {a : ℕ} :
    T ∈ tau 𝓕 U A D a ↔
      T ∈ 𝓕 ∧ A ⊆ chi 𝓕 T U ∧ chi 𝓕 T U ⊆ D ∧ (chi 𝓕 T U).card = a := by
  rw [tau, Finset.mem_filter]

/- `S` lies in its own class — which is what the encoder needs in order to point at it. -/
lemma mem_tau_self {A : Finset α} (hS : S ∈ 𝓕) (hA : A ⊆ chi 𝓕 S U) :
    S ∈ tau 𝓕 U A (W ∪ chi 𝓕 S U) (chi 𝓕 S U).card :=
  mem_tau.mpr ⟨hS, hA, Finset.subset_union_right, rfl⟩

/- The class shrinks as `A` grows: more of the residual is pinned down. -/
/- **The candidate `A` exists and is transmittable**: at the canonical `j`, some subset of
`χ(j,U)` of size exactly `|χ(S,W)|` contains no more than the encoder can afford, and `S`
belongs to the class it names. This packages step (d) for the encoder. -/
theorem exists_A_for_encoding (hS : S ∈ 𝓕) (hUW : U ⊆ W) :
    ∃ A : Finset α,
      A ⊆ chi 𝓕 (jWitness 𝓕 U (W ∪ chi 𝓕 S U)) U ∧
      A ⊆ chi 𝓕 S U ∧
      A.card = (chi 𝓕 S W).card ∧
      S ∈ tau 𝓕 U A (W ∪ chi 𝓕 S U) (chi 𝓕 S U).card := by
  classical
  set j : Finset α := jWitness 𝓕 U (W ∪ chi 𝓕 S U) with hj
  have hbig : (chi 𝓕 S W).card ≤ ((chi 𝓕 j U) ∩ (chi 𝓕 S U)).card :=
    chi_card_le_inter_jWitness hS hUW
  obtain ⟨A, hAsub, hAcard⟩ :=
    Finset.exists_subset_card_eq hbig
  refine ⟨A, ?_, ?_, hAcard, ?_⟩
  · exact le_trans hAsub Finset.inter_subset_left
  · exact le_trans hAsub Finset.inter_subset_right
  · exact mem_tau_self hS (le_trans hAsub Finset.inter_subset_right)

end Rao

end Sunflower
end

/-! Adapted from Sunflower.RaoCase1 -/
section
/-
# Rao's case 1: the encoder

Case 1 of Rao's Lemma 4 (his p. 4–5) uses a case tag plus five payload fields:

  (1) `a = |χ(S,U)|`, in unary;
  (2) `D = V ∪ χ(S,U)`;
  (3) `A` — see below;
  (4) `S`, inside the class `τ(A,D,a)`;
  (5) `V ∩ χ(S,U)`.

`RaoJoin.Code.byCases` adds the case tag when the two branches are combined.

The `A` field contains the implicit dependency discussed in formalization note **R1**: Rao
encodes `χ(j,U) ∩ χ(S,U)` and *defines* `A` from it as the lex-first subset of size
`|χ(S,W)|` — but the width of the following field is `log φ + 1` and `φ` depends on `|χ(S,W)|`, which is
not yet available on the sequential reading used here. Transmitting `A` itself, as a subset of
`χ(j,U)`, fits the target budget and determines `|χ(S,W)| = |A|`.

This file builds that encoder. The three facts it needs first:

* `card_Dcands` — how many candidates field (3) has, exactly `∑_{i≤a} C(n−u, v+i)`, which
  `sum_choose_le_pow` then bounds;
* `union_sdiff_union_inter` — the decoding identity for field (6): `S` and `D` and `V ∩ χ(S,U)`
  put `V` back together;
* `jWitness_union_U` — `j` may be recomputed from `D` alone. Rao takes `j` to depend on
  `W ∪ χ(S,U)`, which mentions `U`; since residuals never meet `U`, dropping it changes
  nothing, and the decoder is not sent `U` twice.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

namespace Rao

variable {α : Type*} [DecidableEq α] {𝓕 : Finset (Finset α)} {S U V : Finset α}

/-! ## Residuals never meet `U` -/

lemma chi_disjoint_U : Disjoint (chi 𝓕 S U) U := Finset.sdiff_disjoint

lemma chi_subset_sdiff {X : Finset α} (hS : S ∈ 𝓕) (hSX : S ⊆ X) : chi 𝓕 S U ⊆ X \ U := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨hSX (chi_subset hS hx), ?_⟩
  exact Finset.disjoint_left.mp chi_disjoint_U hx

/- Adjoining `U` to the encoded set changes no candidate for `j`: a residual `χ(T,U)` sits
inside `D ∪ U` exactly when it sits inside `D`. -/
lemma jCands_union_U (D : Finset α) : jCands 𝓕 U (D ∪ U) = jCands 𝓕 U D := by
  ext T
  simp only [mem_jCands]
  constructor
  · rintro ⟨hT, hsub⟩
    refine ⟨hT, fun x hx => ?_⟩
    rcases Finset.mem_union.mp (hsub hx) with h | h
    · exact h
    · exact absurd h (Finset.disjoint_left.mp chi_disjoint_U hx)
  · rintro ⟨hT, hsub⟩
    exact ⟨hT, le_trans hsub Finset.subset_union_left⟩

/- Hence `j` itself is a function of `D` alone. -/
lemma jWitness_union_U (D : Finset α) :
    jWitness 𝓕 U (D ∪ U) = jWitness 𝓕 U D := by
  simp only [jWitness, jCands_union_U]

/- …and so is Rao's `W ∪ χ(S,U)` version, since `W = U ∪ V`. -/
lemma union_assoc_U (D : Finset α) : (U ∪ V) ∪ D = (V ∪ D) ∪ U := by
  ext x
  simp only [Finset.mem_union]
  tauto

lemma jWitness_W :
    jWitness 𝓕 U ((U ∪ V) ∪ chi 𝓕 S U) = jWitness 𝓕 U (V ∪ chi 𝓕 S U) := by
  rw [union_assoc_U, jWitness_union_U]

/-! ## Field (3): the candidates, and how many -/

/- The sets field (3) may hold: subsets of `X \ U` of size between `v` and `v + a`. The
decoder can enumerate these from `U`, `v` and the already-decoded `a`. -/
noncomputable def Dcands (X U : Finset α) (v a : ℕ) : Finset (Finset α) :=
  (X \ U).powerset.filter fun D => v ≤ D.card ∧ D.card ≤ v + a

lemma mem_Dcands {X U D : Finset α} {v a : ℕ} :
    D ∈ Dcands X U v a ↔ D ⊆ X \ U ∧ v ≤ D.card ∧ D.card ≤ v + a := by
  rw [Dcands, Finset.mem_filter, Finset.mem_powerset]

/- **Exactly `∑_{i ≤ a} C(n−u, v+i)` candidates**, by splitting on the size. -/
theorem card_Dcands (X U : Finset α) (v a : ℕ) :
    (Dcands X U v a).card = ∑ i ∈ Finset.range (a + 1), ((X \ U).card).choose (v + i) := by
  classical
  have hsplit : Dcands X U v a
      = (Finset.range (a + 1)).biUnion fun i => (X \ U).powersetCard (v + i) := by
    ext D
    simp only [mem_Dcands, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hDX, hv, hva⟩
      exact ⟨D.card - v, by omega, hDX, by omega⟩
    · rintro ⟨i, hi, hDX, hcard⟩
      exact ⟨hDX, by omega, by omega⟩
  rw [hsplit, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ => Finset.card_powersetCard _ _
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun D hD hD' => ?_
    rw [Finset.mem_powersetCard] at hD hD'
    exact hij (by omega)

/- The size bound field (3) is budgeted against. -/
theorem card_Dcands_le {X U : Finset α} {v : ℕ} (hv : 1 ≤ v) (hvX : v ≤ (X \ U).card) (a : ℕ) :
    ((Dcands X U v a).card : ℝ)
      ≤ (((X \ U).card.choose v : ℕ) : ℝ) * (((X \ U).card : ℝ) / v) ^ a := by
  rw [card_Dcands]
  push_cast
  exact sum_choose_le_pow hv hvX a

/-! ## Field (6): decoding `V`

`D` and `V ∩ χ(S,U)` determine `V`, once `S` — hence `χ(S,U)` — is known from field (5). -/

/- `V = (D \ χ(S,U)) ∪ (V ∩ χ(S,U))` for `D = V ∪ χ(S,U)`: the decoding identity. -/
theorem union_sdiff_union_inter (V C : Finset α) : ((V ∪ C) \ C) ∪ (V ∩ C) = V := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/- The membership facts field (3) needs: `D = V ∪ χ(S,U)` really is a candidate. -/
theorem mem_Dcands_of_pair {X : Finset α} {v : ℕ} (hS : S ∈ 𝓕) (hSX : S ⊆ X)
    (hV : V ⊆ X \ U) (hVcard : V.card = v) :
    V ∪ chi 𝓕 S U ∈ Dcands X U v (chi 𝓕 S U).card := by
  refine mem_Dcands.mpr ⟨Finset.union_subset hV (chi_subset_sdiff hS hSX), ?_, ?_⟩
  · rw [← hVcard]
    exact Finset.card_le_card Finset.subset_union_left
  · rw [← hVcard]
    exact le_trans (Finset.card_union_le _ _) le_rfl

/- `τ`, like `jCands`, does not see `U`. -/
lemma tau_union_U (A D : Finset α) (a : ℕ) :
    tau 𝓕 U A (D ∪ U) a = tau 𝓕 U A D a := by
  ext T
  simp only [mem_tau]
  constructor
  · rintro ⟨hT, hA, hsub, hcard⟩
    refine ⟨hT, hA, fun x hx => ?_, hcard⟩
    rcases Finset.mem_union.mp (hsub hx) with h | h
    · exact h
    · exact absurd h (Finset.disjoint_left.mp chi_disjoint_U hx)
  · rintro ⟨hT, hA, hsub, hcard⟩
    exact ⟨hT, hA, le_trans hsub Finset.subset_union_left, hcard⟩

/- Step (d), packaged in the form the encoder writes: `A` is a subset of `χ(j,U)` — where `j`
is computed from field (3) alone — of size exactly `|χ(S,W)|`, and `S` lies in the class it
names. This is the explicit field (4) used in formalization note R1. -/
theorem exists_A_field (hS : S ∈ 𝓕) :
    ∃ A : Finset α,
      A ⊆ chi 𝓕 (jWitness 𝓕 U (V ∪ chi 𝓕 S U)) U ∧
      A.card = (chi 𝓕 S (U ∪ V)).card ∧
      S ∈ tau 𝓕 U A (V ∪ chi 𝓕 S U) (chi 𝓕 S U).card := by
  obtain ⟨A, hAj, _hAS, hAcard, hAtau⟩ :=
    exists_A_for_encoding (W := U ∪ V) hS Finset.subset_union_left
  refine ⟨A, ?_, hAcard, ?_⟩
  · rwa [jWitness_W (𝓕 := 𝓕) (V := V) (S := S)] at hAj
  · rw [union_assoc_U, tau_union_U] at hAtau
    exact hAtau

/-! ## The encoder

The record type, the code, and — the content — the decoder, exhibited as an explicit left
inverse. Injectivity of the encoding is then immediate, and no dependent-equality reasoning is
needed anywhere. -/

variable (𝓕) (X U : Finset α) (v : ℕ)

/- The record case 1 writes: `a`, then `D`, then `A ⊆ χ(j,U)` with `j` computed from `D`, then
`S` inside `τ(A,D,a)`, then `V ∩ χ(S,U)`. Each field's *type* — hence its width — depends only
on the fields before it. -/
abbrev Case1Fields : Type _ :=
  Σ a : ℕ, Σ D : {D // D ∈ Dcands X U v a},
    Σ A : {A // A ∈ (chi 𝓕 (jWitness 𝓕 U D.1) U).powerset},
      Σ S : {S // S ∈ tau 𝓕 U A.1 D.1 a}, {Y // Y ∈ (chi 𝓕 S.1 U).powerset}

/- The case-1 code, given widths for the two "index into a set" fields. -/
noncomputable def case1Code (kD : ℕ → ℕ) (hD : ∀ a, (Dcands X U v a).card ≤ 2 ^ kD a)
    (kt : ℕ → Finset α → Finset α → ℕ)
    (ht : ∀ a D A, (tau 𝓕 U A D a).card ≤ 2 ^ kt a D A) :
    Coding.Code (Case1Fields 𝓕 X U v) :=
  Coding.Code.unaryCode.sigma fun a =>
    (Coding.Code.memCode (Dcands X U v a) (kD a) (hD a)).sigma fun D =>
      (Coding.Code.powersetCode (chi 𝓕 (jWitness 𝓕 U D.1) U)).sigma fun A =>
        (Coding.Code.memCode (tau 𝓕 U A.1 D.1 a) (kt a D.1 A.1) (ht a D.1 A.1)).sigma fun S =>
          Coding.Code.powersetCode (chi 𝓕 S.1 U)

/- **The length is the sum of the field widths**, by construction. -/
theorem case1Code_length (kD : ℕ → ℕ) (hD : ∀ a, (Dcands X U v a).card ≤ 2 ^ kD a)
    (kt : ℕ → Finset α → Finset α → ℕ)
    (ht : ∀ a D A, (tau 𝓕 U A D a).card ≤ 2 ^ kt a D A) (p : Case1Fields 𝓕 X U v) :
    ((case1Code 𝓕 X U v kD hD kt ht).enc p).length
      = (p.1 + 1) + kD p.1 + (chi 𝓕 (jWitness 𝓕 U p.2.1.1) U).card
          + kt p.1 p.2.1.1 p.2.2.1.1 + (chi 𝓕 p.2.2.2.1.1 U).card := by
  rw [case1Code]
  rw [Coding.Code.length_sigma, Coding.Code.length_sigma, Coding.Code.length_sigma,
    Coding.Code.length_sigma, Coding.Code.length_unaryCode, Coding.Code.length_memCode,
    Coding.Code.length_powersetCode, Coding.Code.length_memCode,
    Coding.Code.length_powersetCode]
  ring

/- **The decoder**: `S` is field (5); `V` is put back together from fields (3) and (6). -/
noncomputable def case1Decode (p : Case1Fields 𝓕 X U v) : Finset α × Finset α :=
  ((p.2.1.1 \ chi 𝓕 p.2.2.2.1.1 U) ∪ p.2.2.2.2.1, p.2.2.2.1.1)

/- The encoder: the fields of a pair `(V,S)`. -/
noncomputable def case1Encode (hSX : ∀ T ∈ 𝓕, T ⊆ X)
    (p : {p : Finset α × Finset α // p ∈ ((X \ U).powersetCard v) ×ˢ 𝓕}) :
    Case1Fields 𝓕 X U v :=
  let V := p.1.1
  let S := p.1.2
  let hmem := Finset.mem_product.mp p.2
  let hV := Finset.mem_powersetCard.mp hmem.1
  let hS := hmem.2
  let A := Classical.choose (exists_A_field (𝓕 := 𝓕) (U := U) (V := V) (S := S) hS)
  let hA := Classical.choose_spec (exists_A_field (𝓕 := 𝓕) (U := U) (V := V) (S := S) hS)
  ⟨(chi 𝓕 S U).card,
   ⟨V ∪ chi 𝓕 S U, mem_Dcands_of_pair hS (hSX S hS) hV.1 hV.2⟩,
   ⟨A, Finset.mem_powerset.mpr hA.1⟩,
   ⟨S, hA.2.2⟩,
   ⟨V ∩ chi 𝓕 S U, Finset.mem_powerset.mpr Finset.inter_subset_right⟩⟩

/- **The encoding decodes**, which is what makes it an encoding. -/
theorem case1Decode_encode (hSX : ∀ T ∈ 𝓕, T ⊆ X)
    (p : {p : Finset α × Finset α // p ∈ ((X \ U).powersetCard v) ×ˢ 𝓕}) :
    case1Decode 𝓕 X U v (case1Encode 𝓕 X U v hSX p) = p.1 := by
  rw [case1Decode, case1Encode]
  refine Prod.ext ?_ rfl
  exact union_sdiff_union_inter _ _

/- Hence the encoder is injective, and `comap` turns the field code into a code on the pairs
themselves. -/
theorem case1Encode_injective (hSX : ∀ T ∈ 𝓕, T ⊆ X) :
    Function.Injective (case1Encode 𝓕 X U v hSX) := by
  intro p q hpq
  have h : case1Decode 𝓕 X U v (case1Encode 𝓕 X U v hSX p)
      = case1Decode 𝓕 X U v (case1Encode 𝓕 X U v hSX q) := by rw [hpq]
  rw [case1Decode_encode, case1Decode_encode] at h
  exact Subtype.ext h

/- **The case-1 code on pairs `(V,S)`.** -/
noncomputable def case1PairCode (hSX : ∀ T ∈ 𝓕, T ⊆ X) (kD : ℕ → ℕ)
    (hD : ∀ a, (Dcands X U v a).card ≤ 2 ^ kD a)
    (kt : ℕ → Finset α → Finset α → ℕ)
    (ht : ∀ a D A, (tau 𝓕 U A D a).card ≤ 2 ^ kt a D A) :
    Coding.Code {p : Finset α × Finset α // p ∈ ((X \ U).powersetCard v) ×ˢ 𝓕} :=
  (case1Code 𝓕 X U v kD hD kt ht).comap (case1Encode 𝓕 X U v hSX)
    (case1Encode_injective 𝓕 X U v hSX)

/- Its length, in terms of the pair: `(a+1) + k_D(a) + |χ(j,U)| + k_τ + |χ(S,U)|`, with
`|χ(j,U)| ≤ |χ(S,U)| = a`, so at most `2a + 1 + k_D(a) + k_τ + a`. -/
theorem case1PairCode_length (hSX : ∀ T ∈ 𝓕, T ⊆ X) (kD : ℕ → ℕ)
    (hD : ∀ a, (Dcands X U v a).card ≤ 2 ^ kD a)
    (kt : ℕ → Finset α → Finset α → ℕ)
    (ht : ∀ a D A, (tau 𝓕 U A D a).card ≤ 2 ^ kt a D A)
    (p : {p : Finset α × Finset α // p ∈ ((X \ U).powersetCard v) ×ˢ 𝓕}) :
    (((case1PairCode 𝓕 X U v hSX kD hD kt ht).enc p).length)
      = ((chi 𝓕 p.1.2 U).card + 1) + kD (chi 𝓕 p.1.2 U).card
          + (chi 𝓕 (jWitness 𝓕 U (p.1.1 ∪ chi 𝓕 p.1.2 U)) U).card
          + kt (chi 𝓕 p.1.2 U).card (p.1.1 ∪ chi 𝓕 p.1.2 U)
              (Classical.choose (exists_A_field (𝓕 := 𝓕) (U := U) (V := p.1.1) (S := p.1.2)
                (Finset.mem_product.mp p.2).2))
          + (chi 𝓕 p.1.2 U).card := by
  rw [case1PairCode, Coding.Code.length_comap, case1Code_length]
  rfl

end Rao

end Sunflower
end

/-! Adapted from Sunflower.RaoSpread -/
section
/-
# Rao's spread condition: the *absolute* form

ALWZ's `IsSpread R 𝓕` normalizes by the family size: `|𝓕_Z|·R^{|Z|} ≤ |𝓕|`. Rao's
"`r`-spread" (Coding for Sunflowers, §1) is the **absolute** condition

  `|𝓕_Z| ≤ R^{w − |Z|}`  for every nonempty `Z`,

for a `w`-uniform family. The two agree when `|𝓕| = R^w` and differ otherwise, so they must
not be conflated: the absolute form is what Rao's induction produces (a violating core gives a
*link* that is large in absolute terms), and it is what the encoding argument consumes.

This file is the absolute-spread API, plus the two facts about it that the coding argument
needs: the conversion to `IsSpread` (so the existing robust-sunflower assembly can be reused),
and Rao's ground-set bound `w·R ≤ |X|` — his "we must have `n/k > 6`", which is where the
geometric slack `n − u − k ≥ n/3` in the second encoding case comes from.
-/

open Finset

namespace Sunflower

variable {α : Type*} [DecidableEq α]

/- **Rao's spread condition**, absolute form: every nonempty core `Z` has link of size at
most `R^{w − |Z|}`. -/
def IsRaoSpread (R : ℝ) (w : ℕ) (𝓕 : Finset (Finset α)) : Prop :=
  ∀ Z : Finset α, Z.Nonempty → ((link 𝓕 Z).card : ℝ) ≤ R ^ (w - Z.card)

namespace IsRaoSpread

/- Absolute spreadness passes to subfamilies. -/
lemma subset {R : ℝ} {w : ℕ} {𝓕 𝓖 : Finset (Finset α)} (h : IsRaoSpread R w 𝓕)
    (hsub : 𝓖 ⊆ 𝓕) : IsRaoSpread R w 𝓖 := by
  intro Z hZ
  refine le_trans ?_ (h Z hZ)
  have hmono : link 𝓖 Z ⊆ link 𝓕 Z := by
    intro P hP
    obtain ⟨S, hS, hZS, rfl⟩ := mem_link.mp hP
    exact mem_link.mpr ⟨S, hsub hS, hZS, rfl⟩
  exact_mod_cast Finset.card_le_card hmono

/- Absolute spreadness is monotone in `R` (a larger bound is a weaker condition). -/
lemma mono {R R' : ℝ} {w : ℕ} {𝓕 : Finset (Finset α)} (h : IsRaoSpread R w 𝓕)
    (hR : 0 ≤ R) (hRR : R ≤ R') : IsRaoSpread R' w 𝓕 :=
  fun Z hZ => le_trans (h Z hZ) (pow_le_pow_left₀ hR hRR _)

/- The filter formulation: `#{S ∈ 𝓕 : Z ⊆ S} ≤ R^{w − |Z|}`. -/
lemma filter_card_le {R : ℝ} {w : ℕ} {𝓕 : Finset (Finset α)} (h : IsRaoSpread R w 𝓕)
    {Z : Finset α} (hZ : Z.Nonempty) :
    (((𝓕.filter fun S => Z ⊆ S).card : ℕ) : ℝ) ≤ R ^ (w - Z.card) := by
  rw [← card_link]
  exact h Z hZ

end IsRaoSpread

/- **Absolute spread implies normalized spread**, for a family that is large enough. For
`|T| ≤ w'` multiply the absolute bound by `R^{|T|}`; for `|T| > w'` uniformity makes the link
empty. This is what lets the Rao route reuse the existing robust-sunflower assembly. -/
/- The degree identity for a `w`-uniform family: summing the degrees of the ground-set
elements counts the incidences `w·|𝓕|`. -/
theorem sum_degree_eq {w : ℕ} {X : Finset α} {𝓕 : Finset (Finset α)} (hu : IsUniform w 𝓕)
    (hsub : ∀ S ∈ 𝓕, S ⊆ X) :
    ∑ x ∈ X, (𝓕.filter fun S => x ∈ S).card = w * 𝓕.card := by
  classical
  have hcf : ∀ (s : Finset (Finset α)) (p : Finset α → Prop) [DecidablePred p],
      (s.filter p).card = ∑ S ∈ s, if p S then 1 else 0 := by
    intro s p _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have h1 : ∑ x ∈ X, (𝓕.filter fun S => x ∈ S).card
      = ∑ S ∈ 𝓕, (X.filter fun x => x ∈ S).card := by
    have e1 : ∀ x ∈ X, (𝓕.filter fun S => x ∈ S).card = ∑ S ∈ 𝓕, if x ∈ S then 1 else 0 :=
      fun x _ => hcf 𝓕 _
    have e2 : ∀ S ∈ 𝓕, (X.filter fun x => x ∈ S).card = ∑ x ∈ X, if x ∈ S then 1 else 0 := by
      intro S _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    exact Finset.sum_comm
  rw [h1]
  have h2 : ∀ S ∈ 𝓕, (X.filter fun x => x ∈ S).card = w := by
    intro S hS
    have : X.filter (fun x => x ∈ S) = S := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub S hS h, h⟩⟩
    rw [this, hu hS]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/- **Rao's ground-set bound**: an absolutely `R`-spread `w`-uniform family with at least
`R^w` members lives on a ground set of size at least `w·R`.

Averaging, some element has degree at least `w|𝓕|/|X|`; spreadness at that singleton caps the
degree by `R^{w−1}`, and `|𝓕| ≥ R^w` turns that into `|X| ≥ wR`. Rao uses the consequence
`|X| > 6w` to get the slack `n − u − k ≥ n/3` in his second encoding case. -/
theorem card_ground_ge {R : ℝ} {w : ℕ} {X : Finset α} {𝓕 : Finset (Finset α)} (hR : 1 ≤ R)
    (hw : 1 ≤ w) (hu : IsUniform w 𝓕) (hsub : ∀ S ∈ 𝓕, S ⊆ X) (h : IsRaoSpread R w 𝓕)
    (hcard : R ^ w ≤ (𝓕.card : ℝ)) :
    (w : ℝ) * R ≤ (X.card : ℝ) := by
  classical
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
  have hFpos : (0 : ℝ) < (𝓕.card : ℝ) := lt_of_lt_of_le (by positivity) hcard
  -- the maximum degree is at least the average degree
  have hXne : X.Nonempty := by
    rcases Finset.card_pos.mp (by exact_mod_cast hFpos) with ⟨S, hS⟩
    have hScard : S.card = w := hu hS
    have : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hsub S hS hx⟩
  obtain ⟨x, hxX, hxmax⟩ := Finset.exists_max_image X
    (fun x => (𝓕.filter fun S => x ∈ S).card) hXne
  have hdeg : (w : ℝ) * (𝓕.card : ℝ)
      ≤ (X.card : ℝ) * ((𝓕.filter fun S => x ∈ S).card : ℝ) := by
    have hsum := sum_degree_eq hu hsub
    have hbound : ∑ y ∈ X, (𝓕.filter fun S => y ∈ S).card
        ≤ X.card * (𝓕.filter fun S => x ∈ S).card := by
      calc ∑ y ∈ X, (𝓕.filter fun S => y ∈ S).card
          ≤ ∑ _y ∈ X, (𝓕.filter fun S => x ∈ S).card :=
            Finset.sum_le_sum fun y hy => hxmax y hy
        _ = X.card * (𝓕.filter fun S => x ∈ S).card := by
            rw [Finset.sum_const, smul_eq_mul]
    rw [hsum] at hbound
    exact_mod_cast hbound
  -- spreadness at the singleton `{x}`
  have hlink : ((𝓕.filter fun S => x ∈ S).card : ℝ) ≤ R ^ (w - 1) := by
    have h1 := h {x} (Finset.singleton_nonempty x)
    rw [card_link] at h1
    have heq : (𝓕.filter fun S => x ∈ S) = (𝓕.filter fun S => ({x} : Finset α) ⊆ S) := by
      refine Finset.filter_congr fun S _ => ?_
      simp [Finset.singleton_subset_iff]
    rw [heq]
    simpa using h1
  -- combine: `w·R^w ≤ w·|𝓕| ≤ |X|·R^{w−1}`
  have hstep : (w : ℝ) * R ^ w ≤ (X.card : ℝ) * R ^ (w - 1) := by
    calc (w : ℝ) * R ^ w ≤ (w : ℝ) * (𝓕.card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
      _ ≤ (X.card : ℝ) * ((𝓕.filter fun S => x ∈ S).card : ℝ) := hdeg
      _ ≤ (X.card : ℝ) * R ^ (w - 1) :=
          mul_le_mul_of_nonneg_left hlink (by positivity)
  have hsplit : R ^ w = R ^ (w - 1) * R := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hsplit] at hstep
  have hpow : (0 : ℝ) < R ^ (w - 1) := by positivity
  nlinarith [hstep, hpow]

end Sunflower
end

/-! Adapted from Sunflower.RaoCase2 -/
section
/-
# Rao's case 2: the double count

Case 2 applies when some `A ⊆ χ(S,U)` of size `|χ(S,W)|` has `|τ(A,·,a)| > φ`. The encoder
then writes `S` and `A` outright and spends its bits locating `V` among the *exceptional*
sets — those for which the class is oversized. For that to be cheap there must be few of them,
which is Rao's estimate

  `#{V : |τ(A,V,a)| > φ} ≤ C(n−u,v)·(6/ρ)^{|χ(S,U)|}`.

He proves it with a random experiment over `(B,V)`. The plan asks for the double count
instead, and that is what this file does — no probability notation, everything a cardinality.

The count runs: sum the class sizes over all `V`; swap the order to sum over *members* `T`
and count the `V`s that put `T` in the class; note that `T ∈ τ(A, V ∪ χ(S,U), a)` says exactly
that `V` swallows `χ(T,U) \ χ(S,U)`, so `card_filter_superset` counts those `V`s exactly;
then group the members by `B = χ(T,U) ∩ χ(S,U)` and bound each group by spreadness.

This file does the first three steps, which are exact; the grouping and the geometric sum
follow.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

namespace Rao

variable {α : Type*} [DecidableEq α] {𝓕 : Finset (Finset α)} {X U S A T : Finset α} {v a : ℕ}

/-! ## Swapping the order of summation -/

/- `τ` is a subfamily of `𝓕`, so its size is a count over `𝓕`. -/
lemma card_tau_eq_filter (D : Finset α) :
    (tau 𝓕 U A D a).card = (𝓕.filter fun T => T ∈ tau 𝓕 U A D a).card := by
  congr 1
  ext T
  simp only [Finset.mem_filter, mem_tau]
  tauto

/- **The swap**: summing the class sizes over `V` is the same as summing, over members, the
number of `V`s that put the member in the class. -/
theorem sum_card_tau_eq (𝓕 : Finset (Finset α)) (X U S A : Finset α) (v a : ℕ) :
    ∑ V ∈ (X \ U).powersetCard v, (tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card
      = ∑ T ∈ 𝓕, (((X \ U).powersetCard v).filter
          fun V => T ∈ tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card := by
  classical
  have hL : ∀ V ∈ (X \ U).powersetCard v,
      (tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card
        = ∑ T ∈ 𝓕, if T ∈ tau 𝓕 U A (V ∪ chi 𝓕 S U) a then 1 else 0 := by
    intro V _
    rw [card_tau_eq_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hR : ∀ T ∈ 𝓕,
      (((X \ U).powersetCard v).filter fun V => T ∈ tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card
        = ∑ V ∈ (X \ U).powersetCard v,
            if T ∈ tau 𝓕 U A (V ∪ chi 𝓕 S U) a then 1 else 0 := by
    intro T _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  exact Finset.sum_comm

/-! ## The `V`s that put a member in the class

Given `A ⊆ χ(T,U)` and `|χ(T,U)| = a` — the two conditions on `T` that do not mention `V` —
membership in `τ(A, V ∪ χ(S,U), a)` says exactly that `V ⊇ χ(T,U) \ χ(S,U)`. -/

theorem filter_tau_eq (hT : T ∈ 𝓕) (hA : A ⊆ chi 𝓕 T U) (hcard : (chi 𝓕 T U).card = a) :
    ((X \ U).powersetCard v).filter (fun V => T ∈ tau 𝓕 U A (V ∪ chi 𝓕 S U) a)
      = ((X \ U).powersetCard v).filter (fun V => chi 𝓕 T U \ chi 𝓕 S U ⊆ V) := by
  classical
  refine Finset.filter_congr fun V _ => ?_
  simp only [mem_tau]
  constructor
  · rintro ⟨-, -, hsub, -⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rcases Finset.mem_union.mp (hsub hx.1) with h | h
    · exact h
    · exact absurd h hx.2
  · intro hsub
    refine ⟨hT, hA, fun x hx => ?_, hcard⟩
    by_cases hxS : x ∈ chi 𝓕 S U
    · exact Finset.mem_union_right _ hxS
    · exact Finset.mem_union_left _ (hsub (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))

/- Hence that number of `V`s is exactly a binomial coefficient. -/
theorem card_filter_tau (hT : T ∈ 𝓕) (hA : A ⊆ chi 𝓕 T U) (hcard : (chi 𝓕 T U).card = a)
    (hTX : T ⊆ X) (hv : (chi 𝓕 T U \ chi 𝓕 S U).card ≤ v) :
    (((X \ U).powersetCard v).filter fun V => T ∈ tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card
      = ((X \ U).card - (chi 𝓕 T U \ chi 𝓕 S U).card).choose
          (v - (chi 𝓕 T U \ chi 𝓕 S U).card) := by
  classical
  rw [filter_tau_eq hT hA hcard]
  have hsub : chi 𝓕 T U \ chi 𝓕 S U ⊆ X \ U :=
    le_trans Finset.sdiff_subset (chi_subset_sdiff hT hTX)
  have := card_filter_superset (X := X \ U) (Y := chi 𝓕 T U \ chi 𝓕 S U) hsub (v := v) hv
  -- `powersetCard` is the `powerset` filtered by size; rewrite the counting lemma into it
  simpa [Finset.powersetCard_eq_filter, Finset.filter_filter, and_comm] using this

/- **The per-member bound**, division-free: the number of `V`s that put `T` in the class,
times `(n−u−t)^t`, is at most `C(n−u,v)·v^t`, where `t = |χ(T,U) \ χ(S,U)|`. -/
theorem card_filter_tau_le (hT : T ∈ 𝓕) (hA : A ⊆ chi 𝓕 T U) (hcard : (chi 𝓕 T U).card = a)
    (hTX : T ⊆ X) (hv : (chi 𝓕 T U \ chi 𝓕 S U).card ≤ v) (hvX : v ≤ (X \ U).card) :
    (((((X \ U).powersetCard v).filter
        fun V => T ∈ tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℕ) : ℝ)
        * (((X \ U).card - (chi 𝓕 T U \ chi 𝓕 S U).card : ℕ) : ℝ)
            ^ (chi 𝓕 T U \ chi 𝓕 S U).card
      ≤ (((X \ U).card.choose v : ℕ) : ℝ) * (v : ℝ) ^ (chi 𝓕 T U \ chi 𝓕 S U).card := by
  classical
  have hsub : chi 𝓕 T U \ chi 𝓕 S U ⊆ X \ U :=
    le_trans Finset.sdiff_subset (chi_subset_sdiff hT hTX)
  have hcount := card_filter_tau hT hA hcard hTX hv
  rw [hcount]
  have := card_filter_superset_le (X := X \ U) (Y := chi 𝓕 T U \ chi 𝓕 S U) hsub hv hvX
  rwa [card_filter_superset hsub hv] at this

/-! ## Grouping the members by their trace, and where spreadness enters

Rao groups the members `y` by `B = χ(y,U) ∩ χ(X,U)`: "the sequence of sets is `r`-spread, so
there are at most `r^{k−|B|}` sets of the form `χ(y,U)` … that intersect `χ(X,U)` in `B`".
That is the only use of the spread hypothesis in case 2. -/

/- The members whose residual meets `χ(S,U)` in exactly `B` (and which could belong to the
class at all). -/
noncomputable def traceFiber (𝓕 : Finset (Finset α)) (U S A B : Finset α) (a : ℕ) :
    Finset (Finset α) :=
  𝓕.filter fun T => A ⊆ chi 𝓕 T U ∧ (chi 𝓕 T U).card = a ∧ chi 𝓕 T U ∩ chi 𝓕 S U = B

lemma mem_traceFiber {B : Finset α} :
    T ∈ traceFiber 𝓕 U S A B a ↔
      T ∈ 𝓕 ∧ A ⊆ chi 𝓕 T U ∧ (chi 𝓕 T U).card = a ∧ chi 𝓕 T U ∩ chi 𝓕 S U = B := by
  rw [traceFiber, Finset.mem_filter]

/- **Spreadness bounds a fiber.** Every member of the fiber contains `B` — through its own
residual — so the fiber sits inside the link at `B`. -/
theorem card_traceFiber_le {R : ℝ} {w : ℕ} {B : Finset α} (hsp : IsRaoSpread R w 𝓕)
    (hB : B.Nonempty) :
    ((traceFiber 𝓕 U S A B a).card : ℝ) ≤ R ^ (w - B.card) := by
  classical
  refine le_trans ?_ (hsp.filter_card_le hB)
  have hsub : traceFiber 𝓕 U S A B a ⊆ 𝓕.filter fun T => B ⊆ T := by
    intro T hT
    rw [mem_traceFiber] at hT
    refine Finset.mem_filter.mpr ⟨hT.1, ?_⟩
    intro x hx
    rw [← hT.2.2.2] at hx
    exact chi_subset hT.1 (Finset.mem_inter.mp hx).1
  exact_mod_cast Finset.card_le_card hsub

/- **The empty trace too.** Spreadness says nothing about the empty core, but the whole family
is bounded there — which is the hypothesis Rao gets from `ℓ = ⌈r^k⌉`. Trimming lands at `⌈R^w⌉`,
so the bound arrives as `R^w + 1`; the `+1` is absorbed into a factor `2`, uniform over the
traces. With this the count needs no `A ≠ ∅`, so the `b = 0` boundary disappears. -/
theorem card_traceFiber_le' {R : ℝ} {w : ℕ} {B : Finset α} (hsp : IsRaoSpread R w 𝓕)
    (hR : 1 ≤ R) (hFcard : ((𝓕.card : ℕ) : ℝ) ≤ R ^ w + 1) :
    ((traceFiber 𝓕 U S A B a).card : ℝ) ≤ 2 * R ^ (w - B.card) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hB
  · have hsub : ((traceFiber 𝓕 U S A ∅ a).card : ℝ) ≤ ((𝓕.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h1 : (1 : ℝ) ≤ R ^ w := one_le_pow₀ hR
    have h2 : ((traceFiber 𝓕 U S A ∅ a).card : ℝ) ≤ 2 * R ^ w := by
      linarith [le_trans hsub hFcard]
    simpa using h2
  · have h := card_traceFiber_le (U := U) (S := S) (A := A) (a := a) hsp hB
    have hpow : (0 : ℝ) ≤ R ^ (w - B.card) := by
      have : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
      positivity
    linarith

/- In a fiber, the part of the residual that `V` must swallow has size exactly `a − |B|`. -/
theorem card_sdiff_of_mem_traceFiber {B : Finset α} (hT : T ∈ traceFiber 𝓕 U S A B a) :
    (chi 𝓕 T U \ chi 𝓕 S U).card + B.card = a := by
  rw [mem_traceFiber] at hT
  have hpart : (chi 𝓕 T U \ chi 𝓕 S U).card + (chi 𝓕 T U ∩ chi 𝓕 S U).card
      = (chi 𝓕 T U).card := Finset.card_sdiff_add_card_inter _ _
  rw [hT.2.2.2, hT.2.2.1] at hpart
  exact hpart

/- The traces that can occur: subsets of `χ(S,U)` containing `A`. -/
noncomputable def traces (𝓕 : Finset (Finset α)) (U S A : Finset α) : Finset (Finset α) :=
  (chi 𝓕 S U).powerset.filter fun B => A ⊆ B

lemma mem_traces {B : Finset α} :
    B ∈ traces 𝓕 U S A ↔ B ⊆ chi 𝓕 S U ∧ A ⊆ B := by
  rw [traces, Finset.mem_filter, Finset.mem_powerset]

/- Every member that can contribute has its trace among `traces`, so the fibers cover: this
is the `maps_to` side condition of the fiberwise count. -/
theorem trace_mem_traces (hA : A ⊆ chi 𝓕 T U) (hAS : A ⊆ chi 𝓕 S U) :
    chi 𝓕 T U ∩ chi 𝓕 S U ∈ traces 𝓕 U S A := by
  refine mem_traces.mpr ⟨Finset.inter_subset_right, ?_⟩
  intro x hx
  exact Finset.mem_inter.mpr ⟨hA hx, hAS hx⟩

/-! ## Summing over the traces, exactly

Rao bounds the sum over traces by `2^{|χ(X,U)|}·max`. The sum is geometric, so it can be done
exactly, and doing so replaces his constant `6` by `4`. -/

/- `∑_{C ⊆ Z} y^{|C|} = (1+y)^{|Z|}` — the binomial theorem, from `Finset.prod_add`. -/
theorem sum_powerset_pow (Z : Finset α) (y : ℝ) :
    ∑ C ∈ Z.powerset, y ^ C.card = (1 + y) ^ Z.card := by
  classical
  have h := Finset.prod_add (fun _ : α => y) (fun _ : α => (1 : ℝ)) Z
  simp only [Finset.prod_const, one_pow, mul_one] at h
  rw [← h]
  ring

/- The traces of `A` in `χ(S,U)` are the complements of the subsets of `χ(S,U) \ A`, so the
geometric sum over them is exact. -/
theorem sum_traces_pow (hAS : A ⊆ chi 𝓕 S U) (y : ℝ) :
    ∑ B ∈ traces 𝓕 U S A, y ^ ((chi 𝓕 S U).card - B.card)
      = (1 + y) ^ ((chi 𝓕 S U).card - A.card) := by
  classical
  rw [← Finset.card_sdiff_of_subset hAS, ← sum_powerset_pow (chi 𝓕 S U \ A) y]
  refine Finset.sum_nbij' (i := fun B => chi 𝓕 S U \ B) (j := fun C => chi 𝓕 S U \ C)
    ?_ ?_ ?_ ?_ ?_
  · intro B hB
    rw [mem_traces] at hB
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hB.2)
  · intro C hC
    rw [Finset.mem_powerset] at hC
    refine mem_traces.mpr ⟨Finset.sdiff_subset, ?_⟩
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hAS hx, ?_⟩
    intro hxC
    exact (Finset.mem_sdiff.mp (hC hxC)).2 hx
  · intro B hB
    rw [mem_traces] at hB
    exact Finset.sdiff_sdiff_eq_self hB.1
  · intro C hC
    rw [Finset.mem_powerset] at hC
    exact Finset.sdiff_sdiff_eq_self (le_trans hC Finset.sdiff_subset)
  · intro B hB
    rw [mem_traces] at hB
    rw [Finset.card_sdiff_of_subset hB.1]

/- `R^{w−c}·x^{a−c} = R^{w−a}·(R·x)^{a−c}`: the form in which the trace sum is geometric. -/
theorem pow_regroup {R x : ℝ} {a c w : ℕ} (hca : c ≤ a) (haw : a ≤ w) :
    R ^ (w - c) * x ^ (a - c) = R ^ (w - a) * (R * x) ^ (a - c) := by
  rw [mul_pow, ← mul_assoc, ← pow_add]
  congr 2
  omega

/- `R^{w−a}·(1+Rx)^{a−b} = R^{w−b}·(x + 1/R)^{a−b}`. -/
theorem pow_geom_regroup {R x : ℝ} (hR : 0 < R) {a b w : ℕ} (hba : b ≤ a) (haw : a ≤ w) :
    R ^ (w - a) * (1 + R * x) ^ (a - b) = R ^ (w - b) * (x + 1 / R) ^ (a - b) := by
  have h1 : (1 : ℝ) + R * x = R * (x + 1 / R) := by field_simp; ring
  rw [h1, mul_pow, ← mul_assoc, ← pow_add]
  congr 2
  omega

/-! ## Assembling the count

Per member, per fiber, then over the traces. Rao bounds the sum over traces by
`2^{|χ(X,U)|}·max` ("`B` takes each value with probability at least `2^{−|χ(X,U)|}`"); the
same crude step is taken here, and it is what produces his constant `6`. (Summing the
geometric series exactly instead gives `R^{w−b}(x + 1/R)^{a−b}` and a constant `4`; the slack
is not worth the extra bookkeeping.) -/

variable {R : ℝ} {w b : ℕ} {B : Finset α}

/- The `V`-count for a member of a fiber, in terms of `a − |B|`. -/
theorem count_le_of_mem_traceFiber (hTf : T ∈ traceFiber 𝓕 U S A B a) (hTX : T ⊆ X)
    (hav : a ≤ v) (hvX : v ≤ (X \ U).card) (han : a < (X \ U).card) :
    ((((X \ U).powersetCard v).filter
        fun V => T ∈ tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℝ)
        * (((X \ U).card - a : ℕ) : ℝ) ^ (a - B.card)
      ≤ (((X \ U).card.choose v : ℕ) : ℝ) * (v : ℝ) ^ (a - B.card) := by
  classical
  obtain ⟨hT, hA, hcard, -⟩ := mem_traceFiber.mp hTf
  have ht : (chi 𝓕 T U \ chi 𝓕 S U).card + B.card = a := card_sdiff_of_mem_traceFiber hTf
  have hteq : (chi 𝓕 T U \ chi 𝓕 S U).card = a - B.card := by omega
  have hv : (chi 𝓕 T U \ chi 𝓕 S U).card ≤ v := by omega
  have hbase := card_filter_tau_le hT hA hcard hTX hv hvX
  rw [hteq] at hbase
  refine le_trans ?_ hbase
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hle : ((X \ U).card - a : ℕ) ≤ ((X \ U).card - (a - B.card) : ℕ) := by omega
  exact_mod_cast hle

/- Rao's `R^{w−|B|}x^{a−|B|} ≤ R^{w−b}x^{a−b}` for `|B| ≥ b`, whenever `R·x ≥ 1`: the shift
from `|B|` down to `b` costs a factor `(Rx)^{|B|−b} ≥ 1`. -/
/- **The sum over all `V` of the class sizes.** Members are grouped by their trace `B`;
spreadness caps each group at `R^{w−|B|}`, the `V`-count contributes `C(n−u,v)·x^{a−|B|}` with
`x = v/(n−u−a)`, and the number of traces is at most `2^a`. -/
theorem sum_card_tau_le (hsp : IsRaoSpread R w 𝓕) (hSX : ∀ T ∈ 𝓕, T ⊆ X)
    (hAS : A ⊆ chi 𝓕 S U) (hFcard : ((𝓕.card : ℕ) : ℝ) ≤ R ^ w + 1) (hv0 : 0 < v)
    (hAb : A.card = b)
    (hSa : (chi 𝓕 S U).card = a) (hR : 1 ≤ R)
    (hav : a ≤ v) (hvX : v ≤ (X \ U).card) (han : a < (X \ U).card) (haw : a ≤ w)
    (_hRx : 1 ≤ R * ((v : ℝ) / (((X \ U).card - a : ℕ) : ℝ))) :
    ((∑ V ∈ (X \ U).powersetCard v, (tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℕ) : ℝ)
      ≤ (((X \ U).card.choose v : ℕ) : ℝ)
          * (2 * (R ^ (w - b)
            * (((v : ℝ) / (((X \ U).card - a : ℕ) : ℝ)) + 1 / R) ^ (a - b))) := by
  classical
  set n' : ℕ := (X \ U).card with hn'
  set x : ℝ := (v : ℝ) / ((n' - a : ℕ) : ℝ) with hx
  have hAa : A.card ≤ a := by rw [← hSa]; exact Finset.card_le_card hAS
  have hba : b ≤ a := by omega
  have hxpos : 0 < x := by
    rw [hx]
    have h1 : (0 : ℝ) < ((n' - a : ℕ) : ℝ) := by
      have : 0 < n' - a := by omega
      exact_mod_cast this
    have h2 : (0 : ℝ) < (v : ℝ) := by
      have : 0 < v := by omega
      exact_mod_cast this
    positivity
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
  set f : Finset α → ℕ := fun T =>
    (((X \ U).powersetCard v).filter fun V => T ∈ tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card with hf
  -- the sum over `V` is a sum over members
  rw [sum_card_tau_eq]
  -- members outside the fibers contribute nothing
  set 𝓕' : Finset (Finset α) :=
    𝓕.filter (fun T => A ⊆ chi 𝓕 T U ∧ (chi 𝓕 T U).card = a) with h𝓕'
  have hzero : ∀ T ∈ 𝓕, T ∉ 𝓕' → f T = 0 := by
    intro T hT hT'
    rw [hf, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro V _ hmem
    obtain ⟨-, hA, -, hcard⟩ := mem_tau.mp hmem
    exact hT' (Finset.mem_filter.mpr ⟨hT, hA, hcard⟩)
  have hrestrict : ∑ T ∈ 𝓕, f T = ∑ T ∈ 𝓕', f T :=
    (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
  rw [hrestrict]
  -- group by trace
  have hmaps : ∀ T ∈ 𝓕', chi 𝓕 T U ∩ chi 𝓕 S U ∈ traces 𝓕 U S A := by
    intro T hT
    rw [h𝓕', Finset.mem_filter] at hT
    exact trace_mem_traces hT.2.1 hAS
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  -- each fiber
  have hfiber : ∀ B' ∈ traces 𝓕 U S A,
      ((∑ T ∈ 𝓕'.filter (fun T => chi 𝓕 T U ∩ chi 𝓕 S U = B'), f T : ℕ) : ℝ)
        ≤ ((n'.choose v : ℕ) : ℝ) * (2 * (R ^ (w - B'.card) * x ^ (a - B'.card))) := by
    intro B' hB'
    have hBsub : B' ⊆ chi 𝓕 S U := (mem_traces.mp hB').1
    have hAB : A ⊆ B' := (mem_traces.mp hB').2
    have hBcard : B'.card ≤ a := by
      rw [← hSa]; exact Finset.card_le_card hBsub
    have hbB : b ≤ B'.card := by
      rw [← hAb]; exact Finset.card_le_card hAB
    -- the fiber is `traceFiber`
    have hfibeq : 𝓕'.filter (fun T => chi 𝓕 T U ∩ chi 𝓕 S U = B')
        = traceFiber 𝓕 U S A B' a := by
      ext T
      rw [h𝓕', Finset.mem_filter, Finset.mem_filter, mem_traceFiber]
      tauto
    rw [hfibeq]
    -- per member, then times the fiber size
    have hper : ∀ T ∈ traceFiber 𝓕 U S A B' a,
        ((f T : ℕ) : ℝ) ≤ ((n'.choose v : ℕ) : ℝ) * x ^ (a - B'.card) := by
      intro T hTf
      have hTX : T ⊆ X := hSX T (mem_traceFiber.mp hTf).1
      have hmul := count_le_of_mem_traceFiber hTf hTX hav hvX han
      have hpos : (0 : ℝ) < ((n' - a : ℕ) : ℝ) := by
        have hlt : 0 < n' - a := Nat.sub_pos_of_lt han
        exact_mod_cast hlt
      have hden : (0 : ℝ) < ((n' - a : ℕ) : ℝ) ^ (a - B'.card) := by positivity
      rw [hx, div_pow, ← mul_div_assoc, le_div_iff₀ hden]
      exact hmul
    calc ((∑ T ∈ traceFiber 𝓕 U S A B' a, f T : ℕ) : ℝ)
        = ∑ T ∈ traceFiber 𝓕 U S A B' a, ((f T : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∑ _T ∈ traceFiber 𝓕 U S A B' a, ((n'.choose v : ℕ) : ℝ) * x ^ (a - B'.card) :=
          Finset.sum_le_sum hper
      _ = ((traceFiber 𝓕 U S A B' a).card : ℝ)
            * (((n'.choose v : ℕ) : ℝ) * x ^ (a - B'.card)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * R ^ (w - B'.card) * (((n'.choose v : ℕ) : ℝ) * x ^ (a - B'.card)) := by
          refine mul_le_mul_of_nonneg_right (card_traceFiber_le' hsp hR hFcard) (by positivity)
      _ = ((n'.choose v : ℕ) : ℝ) * (2 * (R ^ (w - B'.card) * x ^ (a - B'.card))) := by ring
  -- sum over the traces: the series is geometric, so sum it exactly
  have hgeom : ∑ B' ∈ traces 𝓕 U S A, (R ^ (w - B'.card) * x ^ (a - B'.card))
      = R ^ (w - a) * (1 + R * x) ^ (a - b) := by
    have hre : ∀ B' ∈ traces 𝓕 U S A,
        R ^ (w - B'.card) * x ^ (a - B'.card) = R ^ (w - a) * (R * x) ^ (a - B'.card) := by
      intro B' hB'
      have hBa : B'.card ≤ a := by
        rw [← hSa]; exact Finset.card_le_card (mem_traces.mp hB').1
      exact pow_regroup hBa haw
    rw [Finset.sum_congr rfl hre, ← Finset.mul_sum]
    congr 1
    have := sum_traces_pow (𝓕 := 𝓕) (U := U) (S := S) (A := A) hAS (R * x)
    rw [hSa, hAb] at this
    exact this
  calc ((∑ B' ∈ traces 𝓕 U S A, ∑ T ∈ 𝓕'.filter (fun T => chi 𝓕 T U ∩ chi 𝓕 S U = B'),
        f T : ℕ) : ℝ)
      = ∑ B' ∈ traces 𝓕 U S A,
          ((∑ T ∈ 𝓕'.filter (fun T => chi 𝓕 T U ∩ chi 𝓕 S U = B'), f T : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ B' ∈ traces 𝓕 U S A,
          ((n'.choose v : ℕ) : ℝ) * (2 * (R ^ (w - B'.card) * x ^ (a - B'.card))) :=
        Finset.sum_le_sum hfiber
    _ = ((n'.choose v : ℕ) : ℝ) * 2
          * ∑ B' ∈ traces 𝓕 U S A, (R ^ (w - B'.card) * x ^ (a - B'.card)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B' _ => by ring
    _ = ((n'.choose v : ℕ) : ℝ) * 2 * (R ^ (w - a) * (1 + R * x) ^ (a - b)) := by rw [hgeom]
    _ = ((n'.choose v : ℕ) : ℝ) * (2 * (R ^ (w - b) * (x + 1 / R) ^ (a - b))) := by
        rw [← pow_geom_regroup hR0 hba haw]
        ring

/-! ## The exceptional `V`s

`φ` is Rao's threshold `r^k·(ρv/n)^{|χ(X,U)|}·(vr/n)^{−|χ(X,W)|}`, written with `vn = v/(n−u)`
and without negative exponents. A `V` is exceptional when its class exceeds `φ`; those are the
`V`s case 2's encoder has to locate, and there are few of them. -/

/- Rao's `φ`, as `R^{w−b}·(ρ·vn)^a·vn^{−b}`. -/
noncomputable def phi (R ρ vn : ℝ) (w a b : ℕ) : ℝ :=
  R ^ (w - b) * ((ρ * vn) ^ a * (vn⁻¹) ^ b)

/- The `V`s whose class is oversized. -/
noncomputable def exceptional (𝓕 : Finset (Finset α)) (X U S A : Finset α) (v a : ℕ)
    (φ : ℝ) : Finset (Finset α) :=
  ((X \ U).powersetCard v).filter fun V => φ < ((tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℝ)

/- **Markov**: each exceptional `V` contributes more than `φ` to the sum of class sizes. -/
theorem card_exceptional_mul_le (𝓕 : Finset (Finset α)) (X U S A : Finset α) (v a : ℕ)
    {φ : ℝ} (_hφ : 0 ≤ φ) :
    ((exceptional 𝓕 X U S A v a φ).card : ℝ) * φ
      ≤ ((∑ V ∈ (X \ U).powersetCard v, (tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℕ) : ℝ) := by
  classical
  have hcast : ((∑ V ∈ (X \ U).powersetCard v, (tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℕ) : ℝ)
      = ∑ V ∈ (X \ U).powersetCard v, ((tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℝ) := by
    push_cast; rfl
  rw [hcast]
  calc ((exceptional 𝓕 X U S A v a φ).card : ℝ) * φ
      = ∑ _V ∈ exceptional 𝓕 X U S A v a φ, φ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ V ∈ exceptional 𝓕 X U S A v a φ, ((tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℝ) := by
        refine Finset.sum_le_sum fun V hV => ?_
        rw [exceptional, Finset.mem_filter] at hV
        exact le_of_lt hV.2
    _ ≤ ∑ V ∈ (X \ U).powersetCard v, ((tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro V _ _
        positivity

/- The arithmetic of case 2: dividing the count by `φ` leaves `(8/ρ)^a`. The `8` is
`2·(3 + 1)` — `3` from `n−u−a ≥ (n−u)/3` and `1` from `1/R ≤ v/(n−u)`, the two terms of the
geometric sum's ratio `x + 1/R`, and the `2` from the trimming slack `|𝓕| ≤ R^w + 1`, absorbed
into the base using `a ≥ 1`. -/
private lemma exceptional_arith {E C P y ρ vn : ℝ} {b k : ℕ} (h1 : 1 ≤ b + k)
    (hC : 0 ≤ C) (hP : 0 < P) (hρ : 0 < ρ) (hvn : 0 < vn) (hy : 0 ≤ y) (hy4 : y ≤ 4 * vn)
    (hE : E * (P * ((ρ * vn) ^ (b + k) * (vn⁻¹) ^ b)) ≤ C * (2 * (P * y ^ k))) :
    E ≤ C * (8 / ρ) ^ (b + k) := by
  have hvnne : vn ≠ 0 := ne_of_gt hvn
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  have hden : (0 : ℝ) < P * ((ρ * vn) ^ (b + k) * (vn⁻¹) ^ b) := by positivity
  rw [← le_div_iff₀ hden] at hE
  refine le_trans hE ?_
  rw [div_le_iff₀ hden]
  have hyk : y ^ k ≤ (4 * vn) ^ k := pow_le_pow_left₀ hy hy4 k
  have hid : (8 / ρ) ^ (b + k) * ((ρ * vn) ^ (b + k) * (vn⁻¹) ^ b) = (8 : ℝ) ^ (b + k) * vn ^ k := by
    rw [div_pow, mul_pow, inv_pow, pow_add vn b k]
    field_simp
  -- `2·4^k ≤ 2·4^{b+k} ≤ 8^{b+k}`: the trimming factor rides on the base once `b + k ≥ 1`
  have h48 : 2 * (4 : ℝ) ^ k ≤ (8 : ℝ) ^ (b + k) := by
    have h4 : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (b + k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (b + k) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (b + k) := pow_le_pow_right₀ (by norm_num) h1
    have h8 : (8 : ℝ) ^ (b + k) = (2 : ℝ) ^ (b + k) * (4 : ℝ) ^ (b + k) := by
      rw [← mul_pow]; norm_num
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (b + k),
      pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (b + k)]
  calc C * (2 * (P * y ^ k))
      ≤ C * (2 * (P * ((4 : ℝ) ^ k * vn ^ k))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (le_of_lt hP)) (by norm_num)) hC
        calc y ^ k ≤ (4 * vn) ^ k := hyk
          _ = (4 : ℝ) ^ k * vn ^ k := by rw [mul_pow]
    _ = C * ((2 * (4 : ℝ) ^ k) * vn ^ k) * P := by ring
    _ ≤ C * ((8 : ℝ) ^ (b + k) * vn ^ k) * P := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (le_of_lt hP)
        exact mul_le_mul_of_nonneg_right h48 (by positivity)
    _ = C * (8 / ρ) ^ (b + k) * (P * ((ρ * vn) ^ (b + k) * (vn⁻¹) ^ b)) := by
        rw [← hid]; ring

/- **Rao's case-2 estimate.** Few `V` are exceptional:

  `#{V : |τ(A, V ∪ χ(S,U), a)| > φ} ≤ C(n−u, v)·(8/ρ)^a`.

Everything feeding this is a cardinality: the swap, the exact `V`-count, spreadness on the
fibers, `2^a` traces, and Markov. Rao's `6` is `2·3`, from the trace count and from
`n−u−a ≥ (n−u)/3`; here the trace count is summed exactly (a `4`) and the trimming slack
`|𝓕| ≤ R^w + 1` costs a factor `2`, absorbed into the base via `a ≥ 1`. -/
theorem card_exceptional_le {R ρ : ℝ} {w b : ℕ} (hsp : IsRaoSpread R w 𝓕)
    (hSX : ∀ T ∈ 𝓕, T ⊆ X) (hAS : A ⊆ chi 𝓕 S U)
    (hFcard : ((𝓕.card : ℕ) : ℝ) ≤ R ^ w + 1) (hv0 : 0 < v) (hAb : A.card = b)
    (hSa : (chi 𝓕 S U).card = a) (ha1 : 1 ≤ a) (hR : 1 ≤ R) (hρ : 0 < ρ)
    (hav : a ≤ v) (hvX : v ≤ (X \ U).card) (han : a < (X \ U).card) (haw : a ≤ w)
    (h3 : (((X \ U).card : ℕ) : ℝ) ≤ 3 * ((((X \ U).card - a : ℕ)) : ℝ))
    (hRx : 1 ≤ R * ((v : ℝ) / ((((X \ U).card - a : ℕ)) : ℝ)))
    (hRvn : 1 ≤ R * ((v : ℝ) / (((X \ U).card : ℕ) : ℝ))) :
    ((exceptional 𝓕 X U S A v a
        (phi R ρ ((v : ℝ) / (((X \ U).card : ℕ) : ℝ)) w a b)).card : ℝ)
      ≤ ((((X \ U).card.choose v : ℕ)) : ℝ) * (8 / ρ) ^ a := by
  classical
  set n' : ℕ := (X \ U).card with hn'
  set vn : ℝ := (v : ℝ) / ((n' : ℕ) : ℝ) with hvndef
  set x : ℝ := (v : ℝ) / (((n' - a : ℕ)) : ℝ) with hxdef
  -- basic positivity
  have hba : b ≤ a := by
    rw [← hAb, ← hSa]; exact Finset.card_le_card hAS
  have hn'0 : 0 < n' := by omega
  have hn'a : 0 < n' - a := by omega
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv0
  have hn'R : (0 : ℝ) < ((n' : ℕ) : ℝ) := by exact_mod_cast hn'0
  have hn'aR : (0 : ℝ) < (((n' - a : ℕ)) : ℝ) := by exact_mod_cast hn'a
  have hvnpos : 0 < vn := by rw [hvndef]; positivity
  have hxpos : 0 < x := by rw [hxdef]; positivity
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
  -- `x ≤ 3·vn`, i.e. `n' ≤ 3(n'−a)`
  have hx3 : x ≤ 3 * vn := by
    have h1 : (3 : ℝ) * vn = (3 * (v : ℝ)) / (((n' : ℕ)) : ℝ) := by rw [hvndef]; ring
    rw [hxdef, h1, div_le_div_iff₀ hn'aR hn'R]
    nlinarith [h3, hvR]
  -- the two halves
  have hφ0 : 0 ≤ phi R ρ vn w a b := by
    rw [phi]; positivity
  have hE := card_exceptional_mul_le 𝓕 X U S A v a (φ := phi R ρ vn w a b) hφ0
  have hsum := sum_card_tau_le hsp hSX hAS hFcard hv0 hAb hSa hR hav hvX han haw hRx
  have hcomb : ((exceptional 𝓕 X U S A v a (phi R ρ vn w a b)).card : ℝ)
      * (R ^ (w - b) * ((ρ * vn) ^ a * (vn⁻¹) ^ b))
      ≤ (((n'.choose v : ℕ)) : ℝ) * (2 * (R ^ (w - b) * (x + 1 / R) ^ (a - b))) := by
    have := le_trans hE hsum
    rwa [phi] at this
  -- the geometric ratio is at most `4·vn`
  have hy4 : x + 1 / R ≤ 4 * vn := by
    have hinv : 1 / R ≤ vn := by
      rw [div_le_iff₀ hR0]
      rw [hvndef] at hRvn ⊢
      nlinarith [hRvn]
    linarith [hx3, hinv]
  -- write `a = b + k` and finish by the arithmetic lemma
  obtain ⟨k, hk⟩ : ∃ k, a = b + k := ⟨a - b, by omega⟩
  subst hk
  rw [show b + k - b = k from by omega] at hcomb
  exact exceptional_arith ha1 (by positivity) (by positivity) hρ hvnpos
    (by positivity) hy4 hcomb

/-! ## Case 2's encoder

Rao's case 2 (his p. 5–6) writes: the case bit, then `S` outright, then `A`, then `V` among
the exceptional sets. Unlike case 1, this list *is* decodable as given — after `S` and `A` the
decoder knows `a = |χ(S,U)|` and `b = |A|`, hence `φ`, hence the exceptional set to index into.
This is the contrast recorded in formalization note R1: under the sequential field-by-field
reading used here, the case-2 list determines each width from previously decoded data.

The three fields cost `k_𝓕 + |χ(S,U)| + k_E`, with `k_E ≈ log(C(n−u,v)·(6/ρ)^a) + 1` supplied
by `card_exceptional_le`. -/

variable {R ρ vn : ℝ} {w : ℕ}

/- The case-2 branch: some `A` of the right size overflows the class. -/
def Case2 (𝓕 : Finset (Finset α)) (X U S V : Finset α) (v w : ℕ) (R ρ vn : ℝ) : Prop :=
  ∃ A, A ⊆ chi 𝓕 S U ∧ A.card = (chi 𝓕 S (U ∪ V)).card ∧
    V ∈ exceptional 𝓕 X U S A v (chi 𝓕 S U).card
      (phi R ρ vn w (chi 𝓕 S U).card A.card)

/- The record case 2 writes. -/
abbrev Case2Fields (𝓕 : Finset (Finset α)) (X U : Finset α) (v w : ℕ) (R ρ vn : ℝ) : Type _ :=
  Σ S : {S // S ∈ 𝓕}, Σ A : {A // A ∈ (chi 𝓕 S.1 U).powerset},
    {V // V ∈ exceptional 𝓕 X U S.1 A.1 v (chi 𝓕 S.1 U).card
      (phi R ρ vn w (chi 𝓕 S.1 U).card A.1.card)}

/- The case-2 code. -/
noncomputable def case2Code (𝓕 : Finset (Finset α)) (X U : Finset α) (v w : ℕ)
    (R ρ vn : ℝ) (kF : ℕ) (hF : 𝓕.card ≤ 2 ^ kF) (kE : Finset α → Finset α → ℕ)
    (hE : ∀ S A : Finset α, (exceptional 𝓕 X U S A v (chi 𝓕 S U).card
        (phi R ρ vn w (chi 𝓕 S U).card A.card)).card ≤ 2 ^ kE S A) :
    Coding.Code (Case2Fields 𝓕 X U v w R ρ vn) :=
  (Coding.Code.memCode 𝓕 kF hF).sigma fun S =>
    (Coding.Code.powersetCode (chi 𝓕 S.1 U)).sigma fun A =>
      Coding.Code.memCode _ (kE S.1 A.1) (hE S.1 A.1)

/- Its length: the three field widths. -/
theorem case2Code_length (𝓕 : Finset (Finset α)) (X U : Finset α) (v w : ℕ)
    (R ρ vn : ℝ) (kF : ℕ) (hF : 𝓕.card ≤ 2 ^ kF) (kE : Finset α → Finset α → ℕ)
    (hE : ∀ S A : Finset α, (exceptional 𝓕 X U S A v (chi 𝓕 S U).card
        (phi R ρ vn w (chi 𝓕 S U).card A.card)).card ≤ 2 ^ kE S A)
    (p : Case2Fields 𝓕 X U v w R ρ vn) :
    ((case2Code 𝓕 X U v w R ρ vn kF hF kE hE).enc p).length
      = kF + (chi 𝓕 p.1.1 U).card + kE p.1.1 p.2.1.1 := by
  rw [case2Code, Coding.Code.length_sigma, Coding.Code.length_sigma,
    Coding.Code.length_memCode, Coding.Code.length_powersetCode, Coding.Code.length_memCode]
  ring

/- The decoder: `S` and `V` are fields. -/
noncomputable def case2Decode (𝓕 : Finset (Finset α)) (X U : Finset α) (v w : ℕ)
    (R ρ vn : ℝ) (p : Case2Fields 𝓕 X U v w R ρ vn) : Finset α × Finset α :=
  (p.2.2.1, p.1.1)

/- The encoder, on the pairs that fall in case 2. -/
noncomputable def case2Encode (𝓕 : Finset (Finset α)) (X U : Finset α) (v w : ℕ)
    (R ρ vn : ℝ)
    (p : {p : Finset α × Finset α // p.2 ∈ 𝓕 ∧ Case2 𝓕 X U p.2 p.1 v w R ρ vn}) :
    Case2Fields 𝓕 X U v w R ρ vn :=
  let hA := Classical.choose_spec p.2.2
  ⟨⟨p.1.2, p.2.1⟩,
   ⟨Classical.choose p.2.2, Finset.mem_powerset.mpr hA.1⟩,
   ⟨p.1.1, hA.2.2⟩⟩

/- **The encoding decodes.** -/
theorem case2Decode_encode (𝓕 : Finset (Finset α)) (X U : Finset α) (v w : ℕ) (R ρ vn : ℝ)
    (p : {p : Finset α × Finset α // p.2 ∈ 𝓕 ∧ Case2 𝓕 X U p.2 p.1 v w R ρ vn}) :
    case2Decode 𝓕 X U v w R ρ vn (case2Encode 𝓕 X U v w R ρ vn p) = p.1 := by
  rw [case2Decode, case2Encode]

theorem case2Encode_injective (𝓕 : Finset (Finset α)) (X U : Finset α) (v w : ℕ)
    (R ρ vn : ℝ) :
    Function.Injective (case2Encode 𝓕 X U v w R ρ vn) := by
  intro p q hpq
  have h : case2Decode 𝓕 X U v w R ρ vn (case2Encode 𝓕 X U v w R ρ vn p)
      = case2Decode 𝓕 X U v w R ρ vn (case2Encode 𝓕 X U v w R ρ vn q) := by rw [hpq]
  rw [case2Decode_encode, case2Decode_encode] at h
  exact Subtype.ext h

/- **The case-2 code on pairs.** -/
noncomputable def case2PairCode (𝓕 : Finset (Finset α)) (X U : Finset α) (v w : ℕ)
    (R ρ vn : ℝ) (kF : ℕ) (hF : 𝓕.card ≤ 2 ^ kF) (kE : Finset α → Finset α → ℕ)
    (hE : ∀ S A : Finset α, (exceptional 𝓕 X U S A v (chi 𝓕 S U).card
        (phi R ρ vn w (chi 𝓕 S U).card A.card)).card ≤ 2 ^ kE S A) :
    Coding.Code {p : Finset α × Finset α // p.2 ∈ 𝓕 ∧ Case2 𝓕 X U p.2 p.1 v w R ρ vn} :=
  (case2Code 𝓕 X U v w R ρ vn kF hF kE hE).comap (case2Encode 𝓕 X U v w R ρ vn)
    (case2Encode_injective 𝓕 X U v w R ρ vn)

end Rao

end Sunflower
end

/-! Adapted from Sunflower.RaoJoin -/
section
/-
# Joining Rao's two cases

Both branches are now codes on pairs `(V,S)`: `case1PairCode` (five fields with the dependency
in formalization note R1 made explicit) and `case2PairCode` (three directly transcribed fields).
Rao's
"the first bit of the encoding is set to 0/1" is `Code.byCases`, and what comes out is a
single code on the pairs.

The point of having one code is `Coding.sum_le_of_code`: if every pair is encoded in

  `log₂(R^w·C(n−u,v)) + A·|χ(S,U)| − B·|χ(S,U∪V)|`

bits, then `B·∑|χ(S,U∪V)| ≤ A·∑|χ(S,U)|`, and `A/B ≤ 2/3` is the contraction. This file
builds the code and reduces the contraction to two per-branch length bounds; supplying those
bounds is the constant chase (`ρ`, `κ`), which is arithmetic on the widths already computed.

## The `a = 0` boundary

The target length has no constant term, while any encoding of a pair costs at least the tag
bit. So pairs with `|χ(S,U)| = 0` cannot be charged — there is nothing to charge them
against. They are harmless: `RaoChi.chi_eq_empty_congr` says that if one residual is empty
then all of them are, so either every pair has `a ≥ 1`, or `U` already covers a member and
both sides of the contraction are `0`. `contraction_of_lengths` therefore assumes `a ≥ 1` on
the pair set, and `chi_pos_or_all_covered` records the dichotomy that discharges it.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

namespace Rao

variable {α : Type*} [DecidableEq α] {𝓕 : Finset (Finset α)} {X U : Finset α} {v w : ℕ}
variable {R ρ vn : ℝ}

/- **The dichotomy at `a = 0`.** Either some member is already covered by `U` — in which case
every residual at `U` is empty and the contraction is trivial — or every member has a nonempty
residual. -/
theorem chi_pos_or_all_covered (𝓕 : Finset (Finset α)) (U : Finset α) :
    (∃ T ∈ 𝓕, T ⊆ U) ∨ ∀ S ∈ 𝓕, 0 < (chi 𝓕 S U).card := by
  classical
  by_cases h : ∃ T ∈ 𝓕, T ⊆ U
  · exact Or.inl h
  · refine Or.inr fun S hS => ?_
    rcases Nat.eq_zero_or_pos (chi 𝓕 S U).card with h0 | hpos
    · exact absurd ((chi_eq_empty_iff hS).mp (Finset.card_eq_zero.mp h0)) h
    · exact hpos

/- If `U` already covers a member, every residual at `U` vanishes — so the sums on both sides
of the contraction are zero, whatever `V` is. -/
theorem chi_eq_empty_of_covered {S : Finset α} (hS : S ∈ 𝓕) (h : ∃ T ∈ 𝓕, T ⊆ U)
    (V : Finset α) : chi 𝓕 S (U ∪ V) = ∅ := by
  obtain ⟨T, hT, hTU⟩ := h
  exact (chi_eq_empty_iff hS).mpr ⟨T, hT, le_trans hTU Finset.subset_union_left⟩

/-! ## The joined code -/

/- The pairs `(V,S)` the encoding ranges over. -/
noncomputable def pairs (𝓕 : Finset (Finset α)) (X U : Finset α) (v : ℕ) :
    Finset (Finset α × Finset α) :=
  ((X \ U).powersetCard v) ×ˢ 𝓕

lemma mem_pairs {p : Finset α × Finset α} :
    p ∈ pairs 𝓕 X U v ↔ p.1 ∈ (X \ U).powersetCard v ∧ p.2 ∈ 𝓕 := by
  rw [pairs, Finset.mem_product]

/- Case 2 of the split, as a predicate on a pair of the index type. -/
def IsCase2 (𝓕 : Finset (Finset α)) (X U : Finset α) (v w : ℕ) (R ρ vn : ℝ)
    (p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v}) : Prop :=
  Case2 𝓕 X U p.1.2 p.1.1 v w R ρ vn

/- The case-1 branch, restricted to the pairs that are not in case 2. -/
noncomputable def branch1 (hSX : ∀ T ∈ 𝓕, T ⊆ X) (kD : ℕ → ℕ)
    (hD : ∀ a, (Dcands X U v a).card ≤ 2 ^ kD a)
    (kt : ℕ → Finset α → Finset α → ℕ)
    (ht : ∀ a D A, (tau 𝓕 U A D a).card ≤ 2 ^ kt a D A) :
    Coding.Code {p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v} //
      ¬ IsCase2 𝓕 X U v w R ρ vn p} :=
  (case1PairCode 𝓕 X U v hSX kD hD kt ht).comap (fun p => ⟨p.1.1, p.1.2⟩)
    (by
      intro p q hpq
      have h : p.1.1 = q.1.1 := congrArg Subtype.val hpq
      exact Subtype.ext (Subtype.ext h))

/- The case-2 branch. -/
noncomputable def branch2 (kF : ℕ) (hF : 𝓕.card ≤ 2 ^ kF)
    (kE : Finset α → Finset α → ℕ)
    (hE : ∀ S A : Finset α, (exceptional 𝓕 X U S A v (chi 𝓕 S U).card
        (phi R ρ vn w (chi 𝓕 S U).card A.card)).card ≤ 2 ^ kE S A) :
    Coding.Code {p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v} //
      IsCase2 𝓕 X U v w R ρ vn p} :=
  (case2PairCode 𝓕 X U v w R ρ vn kF hF kE hE).comap
    (fun p => ⟨p.1.1, (mem_pairs.mp p.1.2).2, p.2⟩)
    (by
      intro p q hpq
      have h := congrArg
        (fun z : {r : Finset α × Finset α // r.2 ∈ 𝓕 ∧ Case2 𝓕 X U r.2 r.1 v w R ρ vn} =>
          z.val) hpq
      exact Subtype.ext (Subtype.ext h))

open scoped Classical in
/- **Rao's encoding**: the tag bit, then whichever branch applies. -/
noncomputable def raoCode (hSX : ∀ T ∈ 𝓕, T ⊆ X) (kD : ℕ → ℕ)
    (hD : ∀ a, (Dcands X U v a).card ≤ 2 ^ kD a)
    (kt : ℕ → Finset α → Finset α → ℕ)
    (ht : ∀ a D A, (tau 𝓕 U A D a).card ≤ 2 ^ kt a D A)
    (kF : ℕ) (hF : 𝓕.card ≤ 2 ^ kF) (kE : Finset α → Finset α → ℕ)
    (hE : ∀ S A : Finset α, (exceptional 𝓕 X U S A v (chi 𝓕 S U).card
        (phi R ρ vn w (chi 𝓕 S U).card A.card)).card ≤ 2 ^ kE S A) :
    Coding.Code {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v} :=
  Coding.Code.byCases (IsCase2 𝓕 X U v w R ρ vn)
    (branch1 hSX kD hD kt ht) (branch2 kF hF kE hE)

/- Codewords are nonempty: the tag bit alone guarantees it. -/
theorem raoCode_enc_ne_nil (hSX : ∀ T ∈ 𝓕, T ⊆ X) (kD : ℕ → ℕ)
    (hD : ∀ a, (Dcands X U v a).card ≤ 2 ^ kD a)
    (kt : ℕ → Finset α → Finset α → ℕ)
    (ht : ∀ a D A, (tau 𝓕 U A D a).card ≤ 2 ^ kt a D A)
    (kF : ℕ) (hF : 𝓕.card ≤ 2 ^ kF) (kE : Finset α → Finset α → ℕ)
    (hE : ∀ S A : Finset α, (exceptional 𝓕 X U S A v (chi 𝓕 S U).card
        (phi R ρ vn w (chi 𝓕 S U).card A.card)).card ≤ 2 ^ kE S A)
    (p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v}) :
    (raoCode hSX kD hD kt ht kF hF kE hE).enc p ≠ [] := by
  classical
  exact Coding.Code.byCases_enc_ne_nil _ _ _ p

/-! ## From lengths to the contraction

`Coding.sum_le_of_code` does the rest: with `N = R^w·C(n−u,v)` objects and lengths
`log₂ N + A·a − B·b`, the sums satisfy `B·∑b ≤ A·∑a`. -/

/- **The contraction, given the per-branch length bounds.** This is Rao's "applying Lemma 5,
we conclude … and so `E|χ(X,W)| ≤ (2/3)·E|χ(X,U)|`", with the two branches supplying the
hypothesis. -/
theorem contraction_of_lengths (C : Coding.Code {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v})
    {N A B : ℝ} (hN : 0 < N) (hne : (pairs 𝓕 X U v).Nonempty)
    (hcard : N ≤ ((pairs 𝓕 X U v).card : ℝ))
    (hnil : ∀ p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v}, C.enc p ≠ [])
    (hlen : ∀ p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v},
      ((C.enc p).length : ℝ)
        ≤ Real.logb 2 N + A * ((chi 𝓕 p.1.2 U).card : ℝ)
            - B * ((chi 𝓕 p.1.2 (U ∪ p.1.1)).card : ℝ)) :
    B * ∑ p ∈ pairs 𝓕 X U v, ((chi 𝓕 p.2 (U ∪ p.1)).card : ℝ)
      ≤ A * ∑ p ∈ pairs 𝓕 X U v, ((chi 𝓕 p.2 U).card : ℝ) := by
  classical
  have hcardι : (Finset.univ : Finset {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v}).card
      = (pairs 𝓕 X U v).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  have huniv :
      (Finset.univ : Finset {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v}).Nonempty := by
    rw [← Finset.card_pos, hcardι]
    exact Finset.card_pos.mpr hne
  have hsum : ∀ g : Finset α × Finset α → ℝ,
      ∑ p ∈ (Finset.univ : Finset {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v}), g p.1
        = ∑ p ∈ pairs 𝓕 X U v, g p := by
    intro g
    rw [← Finset.sum_attach (pairs 𝓕 X U v) g]
    rfl
  have hmain := Coding.sum_le_of_code C huniv (A := A) (B := B)
    (f := fun p => ((chi 𝓕 p.1.2 U).card : ℝ))
    (g := fun p => ((chi 𝓕 p.1.2 (U ∪ p.1.1)).card : ℝ)) hN
    (by rw [hcardι]; exact hcard) (fun p _ => hnil p) (fun p _ => hlen p)
  rw [hsum (fun p => ((chi 𝓕 p.2 U).card : ℝ)),
    hsum (fun p => ((chi 𝓕 p.2 (U ∪ p.1)).card : ℝ))] at hmain
  exact hmain

end Rao

end Sunflower
end

/-! Adapted from Sunflower.RaoWidths -/
section
/-
# Field widths, and Rao's constant chase

Two things remain between `RaoJoin.contraction_of_lengths` and the contraction itself.

**The widths.** Every "index into a set of known size" field is `⌈log₂ N⌉` bits, where `N` is
whatever the counting lemmas bound that set by. `card_le_two_pow_ceil_logb` says that width
suffices, and `ceil_logb_le` says it costs at most `log₂ N + 1` — Rao's "+1"s.

**The constants.** Adding up the fields, the two branches cost

  case 1:  `log₂(R^w·C) + a·(log₂ρ + 3) − b·log₂κ + 3`
  case 2:  `log₂(R^w·C) + a·(3 − log₂ρ) + 2`

where `a = |χ(S,U)|`, `b = |χ(S,W)|`, `C = C(n−u,v)` and `κ = R·v/(n−u)`. Rao closes by
choosing `ρ` and `κ` so that both fit the common shape `log₂N + A·a − B·b` with `A/B ≤ 2/3`:

> Set `ρ` to be large enough so that `(log ρ + c)/(2 log ρ + c − c′) ≤ 2/3`, and `κ` large
> enough so that `log(κ/2) ≥ 2 log ρ + c − c′`.

`branch1_fits`/`branch2_fits`/`ratio_ok` below are that, with the constants made explicit:
`A = log₂ρ + 7`, `B = log₂κ`, and `log₂ρ = 21`, `log₂κ = 42` do it — `A/B = 28/42 = 2/3`
exactly. Case 2 has no `−b` term of its own, so it is brought into the common shape using
`b ≤ a` (`RaoChi.chi_card_mono`), exactly as Rao does by "adding
`(2 log ρ + c − c′)(|χ(X,U)| − |χ(X,W)|)`, which is non-negative".

The `+3` and `+2` are absorbed into `a·(…)` using `a ≥ 1`, which is where the `a = 0`
dichotomy of `RaoJoin.chi_pos_or_all_covered` is needed.
-/

open Finset

namespace Sunflower

namespace Rao

/-! ## Widths from counting bounds -/

/- A set of size at most `N` is indexed by `⌈log₂ N⌉` bits. -/
theorem card_le_two_pow_ceil_logb {n : ℕ} {N : ℝ} (hN : 0 < N) (h : (n : ℝ) ≤ N) :
    n ≤ 2 ^ ⌈Real.logb 2 N⌉₊ := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have h1 : N = (2 : ℝ) ^ (Real.logb 2 N) := (Real.rpow_logb (by norm_num) (by norm_num) hN).symm
  have h2 : (2 : ℝ) ^ (Real.logb 2 N) ≤ (2 : ℝ) ^ ((⌈Real.logb 2 N⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_left_iff hb |>.mpr (Nat.le_ceil _)
  have h3 : (2 : ℝ) ^ ((⌈Real.logb 2 N⌉₊ : ℕ) : ℝ) = ((2 ^ ⌈Real.logb 2 N⌉₊ : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    push_cast
    ring
  have h4 : (n : ℝ) ≤ ((2 ^ ⌈Real.logb 2 N⌉₊ : ℕ) : ℝ) := by
    rw [← h3]
    exact le_trans h (le_trans (le_of_eq h1) h2)
  exact_mod_cast h4

/- …and that width costs at most `log₂ N + 1` bits: Rao's "+1". -/
theorem ceil_logb_le {N : ℝ} (hN : 1 ≤ N) :
    ((⌈Real.logb 2 N⌉₊ : ℕ) : ℝ) ≤ Real.logb 2 N + 1 := by
  have h0 : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) hN
  exact le_of_lt (Nat.ceil_lt_add_one h0)

/-! ## The constant chase

Everything below is arithmetic in the logarithms: `LN = log₂(R^w·C)`, `Lρ = log₂ρ`,
`Lκ = log₂κ`. -/

/- **Case 1 fits the common shape.** Its cost `LN + a(Lρ+3) − b·Lκ + 3`, plus the tag bit, is
at most `LN + a(Lρ+7) − b·Lκ` once `a ≥ 1`. -/
theorem branch1_fits {LN Lρ Lκ len : ℝ} {a b : ℕ} (ha : 1 ≤ a)
    (h : len ≤ 1 + (LN + (a : ℝ) * (Lρ + 3) - (b : ℝ) * Lκ + 3)) :
    len ≤ LN + (a : ℝ) * (Lρ + 7) - (b : ℝ) * Lκ := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  nlinarith [h, ha1]

/- **Case 2 fits the common shape.** It has no `−b` term of its own; `b ≤ a` supplies one, and
`Lκ ≤ 2Lρ` is what makes the exchange affordable. This is Rao's "adding
`(2 log ρ + c − c′)(|χ(X,U)| − |χ(X,W)|)`, which is non-negative for `ρ` chosen large enough". -/
  -- `−b·Lκ ≥ −a·Lκ`, and then the inequality is linear in `a`
/- **The ratio is `2/3`.** At `Lρ = 21` and `Lκ = 42` the common shape has
`A = 28`, `B = 42`, so `3A ≤ 2B` — which is what `sum_le_of_code` turns into
`E|χ(S,W)| ≤ (2/3)·E|χ(S,U)|`. -/
/- The two constraints on `κ` are compatible: `Lκ = 2Lρ` satisfies both `Lκ ≤ 2Lρ` (needed by
case 2) and `3(Lρ+7) ≤ 2Lκ` (the `2/3` ratio), as soon as `Lρ ≥ 21`. Rao's `ρ` and `κ`
"large enough" are this pair of inequalities. -/
/-! ### The constants after trimming
`RaoRobust.isSatisfying_of_trimmed` reduces to a family at the threshold, but trimming lands at
`⌈R^w⌉`, so the bound comes back as `|𝓕| ≤ R^w + 1` rather than `R^w`. That unit of slack
enters in exactly two places — the empty-trace fiber bound and case 2's `k_𝓕` width — costing a
factor `2` in the first (so `(4/ρ)^a` becomes `(8/ρ)^a`) and one bit in the second. Case 2's
cost is then `LN + a·(4 − log₂ρ) + 3`.
The chase still closes, with `log₂κ ≤ 2log₂ρ − 1` in place of `≤ 2log₂ρ`, at `log₂ρ = 23` and
`log₂κ = 45` — where both that and the `2/3` ratio hold with equality. -/
/- Case 2 fits the common shape after trimming: cost `LN + a(4 − Lρ) + 3` plus the tag. -/
theorem branch2_fits_trimmed {LN Lρ Lκ len : ℝ} {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ a)
    (hκ0 : 0 ≤ Lκ) (hκ2ρ : Lκ ≤ 2 * Lρ - 1)
    (h : len ≤ 1 + (LN + (a : ℝ) * (4 - Lρ) + 3)) :
    len ≤ LN + (a : ℝ) * (Lρ + 7) - (b : ℝ) * Lκ := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hb
  have hswap : -((b : ℝ) * Lκ) ≥ -((a : ℝ) * Lκ) := by nlinarith [hba, hκ0]
  nlinarith [h, ha1, hswap, hκ2ρ, hκ0]

/- And the two constraints remain compatible: `log₂ρ = 23`, `log₂κ = 45`. -/
/- The `2/3` ratio with the trimmed constants: `Lκ = 2Lρ − 1` and `Lρ ≥ 23`. -/
theorem ratio_ok_trimmed {Lρ Lκ : ℝ} (hρ : 23 ≤ Lρ) (hκ : Lκ = 2 * Lρ - 1) :
    3 * (Lρ + 7) ≤ 2 * Lκ := by
  rw [hκ]; linarith

/- **The contraction, from the two branch bounds.** Given a code whose case-1 pairs cost
`LN + a(Lρ+3) − b·Lκ + 3` and whose case-2 pairs cost `LN + a(4 − Lρ) + 3` (each plus
the tag bit), with `a ≥ 1` throughout and the trimmed constants — the case-2 costs and the
`Lκ = 2Lρ − 1` relation carry the slack of a family known only up to `|𝓕| ≤ R^w + 1` — the
summed residual contracts by `2/3`. -/
theorem contraction_of_branch_bounds {α : Type*} [DecidableEq α] {𝓕 : Finset (Finset α)}
    {X U : Finset α} {v : ℕ}
    (C : Coding.Code {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v})
    {N Lρ Lκ : ℝ} (hN : 0 < N) (hne : (pairs 𝓕 X U v).Nonempty)
    (hcard : N ≤ ((pairs 𝓕 X U v).card : ℝ))
    (hnil : ∀ p, C.enc p ≠ [])
    (ha : ∀ p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v}, 1 ≤ (chi 𝓕 p.1.2 U).card)
    (hb : ∀ p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v},
      (chi 𝓕 p.1.2 (U ∪ p.1.1)).card ≤ (chi 𝓕 p.1.2 U).card)
    (hκ0 : 0 ≤ Lκ) (hκ2ρ : Lκ ≤ 2 * Lρ - 1) (hρ : 23 ≤ Lρ) (hLκ : Lκ = 2 * Lρ - 1)
    (hlen : ∀ p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v},
      ((C.enc p).length : ℝ)
        ≤ 1 + (Real.logb 2 N + ((chi 𝓕 p.1.2 U).card : ℝ) * (Lρ + 3)
            - ((chi 𝓕 p.1.2 (U ∪ p.1.1)).card : ℝ) * Lκ + 3)
      ∨ ((C.enc p).length : ℝ)
        ≤ 1 + (Real.logb 2 N + ((chi 𝓕 p.1.2 U).card : ℝ) * (4 - Lρ) + 3)) :
    3 * ∑ p ∈ pairs 𝓕 X U v, ((chi 𝓕 p.2 (U ∪ p.1)).card : ℝ)
      ≤ 2 * ∑ p ∈ pairs 𝓕 X U v, ((chi 𝓕 p.2 U).card : ℝ) := by
  -- every pair fits the common shape
  have hcommon : ∀ p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v},
      ((C.enc p).length : ℝ)
        ≤ Real.logb 2 N + (Lρ + 7) * ((chi 𝓕 p.1.2 U).card : ℝ)
            - Lκ * ((chi 𝓕 p.1.2 (U ∪ p.1.1)).card : ℝ) := by
    intro p
    have hmul : ∀ y z : ℝ, y * z = z * y := fun y z => mul_comm y z
    rcases hlen p with h | h
    · have := branch1_fits (a := (chi 𝓕 p.1.2 U).card)
        (b := (chi 𝓕 p.1.2 (U ∪ p.1.1)).card) (ha p) h
      linarith [this]
    · have := branch2_fits_trimmed (a := (chi 𝓕 p.1.2 U).card)
        (b := (chi 𝓕 p.1.2 (U ∪ p.1.1)).card) (ha p) (hb p) hκ0 hκ2ρ h
      linarith [this]
  have hsum := contraction_of_lengths C (A := Lρ + 7) (B := Lκ) hN hne hcard hnil hcommon
  -- and `3(Lρ+7) ≤ 2Lκ` turns that into the `2/3` contraction
  have hratio : 3 * (Lρ + 7) ≤ 2 * Lκ := ratio_ok_trimmed hρ hLκ
  have hnn : 0 ≤ ∑ p ∈ pairs 𝓕 X U v, ((chi 𝓕 p.2 (U ∪ p.1)).card : ℝ) :=
    Finset.sum_nonneg fun p _ => by positivity
  have hnn' : 0 ≤ ∑ p ∈ pairs 𝓕 X U v, ((chi 𝓕 p.2 U).card : ℝ) :=
    Finset.sum_nonneg fun p _ => by positivity
  nlinarith [hsum, hratio, hnn, hnn']

end Rao

end Sunflower
end

/-! Adapted from Sunflower.RaoLengths -/
section
/-
# Instantiating the field widths

`RaoWidths` shows that a `⌈log₂N⌉`-bit field indexes a set of size `N` at a cost of
`log₂N + 1`. What remains is to *use* that: define each field's width as the width its own set
demands, which makes the `card ≤ 2^k` side conditions trivial, and then bound the widths — per
pair, where the counting lemmas apply — to reach the two shapes `branch1_fits`/`branch2_fits`
consume.

The design point: `width n = ⌈log₂ n⌉` for the **actual** cardinality, not for the bound. The
code is then always well-defined, and the estimates enter only in the length calculation. That
matters for case 1, whose `τ`-field is bounded by `φ` *only on case-1 pairs* — a width defined
from `φ` would not give a code at all.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

namespace Rao

variable {α : Type*} [DecidableEq α] {𝓕 : Finset (Finset α)} {X U S V : Finset α}
variable {v w : ℕ} {R ρ vn : ℝ}

/-! ## Widths -/

/- The width of an "index into this set" field: as many bits as its size demands. -/
noncomputable def width (n : ℕ) : ℕ := ⌈Real.logb 2 (n : ℝ)⌉₊

/- The width always suffices — so the code is defined unconditionally. -/
theorem card_le_two_pow_width (n : ℕ) : n ≤ 2 ^ width n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [width]
  · have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact card_le_two_pow_ceil_logb hn' le_rfl

/- And it costs `log₂N + 1` for any bound `N` on the size: Rao's "+1". -/
theorem width_le {n : ℕ} {N : ℝ} (hn : 1 ≤ n) (h : (n : ℝ) ≤ N) :
    ((width n : ℕ) : ℝ) ≤ Real.logb 2 N + 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : ((width n : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := ceil_logb_le hn1
  have h2 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 N :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) h
  linarith

/-! ## What the case-1 branch knows

Being outside case 2 says precisely that the class of the transmitted `A` does not overflow
`φ` — which is what bounds the width of case 1's fifth field. -/

/- **Case 1's `τ`-bound.** If `(V,S)` is not in case 2, then for any `A` of the right size the
class is within `φ`. -/
theorem tau_card_le_phi_of_not_case2 {A : Finset α} (hAS : A ⊆ chi 𝓕 S U)
    (hAb : A.card = (chi 𝓕 S (U ∪ V)).card) (hV : V ∈ (X \ U).powersetCard v)
    (h : ¬ Case2 𝓕 X U S V v w R ρ vn) :
    ((tau 𝓕 U A (V ∪ chi 𝓕 S U) (chi 𝓕 S U).card).card : ℝ)
      ≤ phi R ρ vn w (chi 𝓕 S U).card A.card := by
  by_contra hlt
  push Not at hlt
  exact h ⟨A, hAS, hAb, by
    rw [exceptional, Finset.mem_filter]
    exact ⟨hV, hlt⟩⟩

/- `S` itself is in the class, so the class is nonempty — which `width_le` needs. -/
theorem one_le_tau_card {A : Finset α} (hS : S ∈ 𝓕) (hAS : A ⊆ chi 𝓕 S U) :
    1 ≤ (tau 𝓕 U A (V ∪ chi 𝓕 S U) (chi 𝓕 S U).card).card :=
  Finset.card_pos.mpr ⟨S, by
    have := mem_tau_self (W := V) hS hAS
    rw [show V ∪ chi 𝓕 S U = V ∪ chi 𝓕 S U from rfl]
    exact mem_tau.mpr ⟨hS, hAS, Finset.subset_union_right, rfl⟩⟩

/- Likewise `D = V ∪ χ(S,U)` is among its own candidates. -/
theorem one_le_Dcands_card {X : Finset α} (hS : S ∈ 𝓕) (hSX : S ⊆ X)
    (hV : V ∈ (X \ U).powersetCard v) :
    1 ≤ (Dcands X U v (chi 𝓕 S U).card).card := by
  obtain ⟨hVX, hVcard⟩ := Finset.mem_powersetCard.mp hV
  exact Finset.card_pos.mpr ⟨V ∪ chi 𝓕 S U, mem_Dcands_of_pair hS hSX hVX hVcard⟩

/-! ## Expanding `log₂ φ`

`φ = R^{w−b}·(ρ·vn)^a·vn^{−b}`, so its logarithm is linear in `a` and `b`, and the `a·log₂vn`
inside it is exactly what cancels the `a·log₂(n'/v)` that field (3) costs. That cancellation is
why case 1's bound has no `vn` in it at all. -/

theorem logb_phi (hR : 0 < R) (hρ : 0 < ρ) (hvn : 0 < vn) {a b : ℕ} (hbw : b ≤ w) :
    Real.logb 2 (phi R ρ vn w a b)
      = (w : ℝ) * Real.logb 2 R + (a : ℝ) * (Real.logb 2 ρ + Real.logb 2 vn)
        - (b : ℝ) * (Real.logb 2 R + Real.logb 2 vn) := by
  have hρvn : 0 < ρ * vn := mul_pos hρ hvn
  rw [phi]
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
    (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_inv,
    Real.logb_mul (ne_of_gt hρ) (ne_of_gt hvn)]
  have hsub : ((w - b : ℕ) : ℝ) = (w : ℝ) - (b : ℝ) := by
    have : (b : ℝ) ≤ (w : ℝ) := by exact_mod_cast hbw
    push_cast [Nat.cast_sub hbw]
    ring
  rw [hsub]
  ring

/- The reciprocal form used by field (3): `log₂(n'/v) = −log₂ vn` for `vn = v/n'`. -/
theorem logb_inv_vn (hv : 0 < v) {n' : ℕ} (hn' : 0 < n') :
    Real.logb 2 ((n' : ℝ) / (v : ℝ)) = - Real.logb 2 ((v : ℝ) / (n' : ℝ)) := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hn'R : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'
  rw [← Real.logb_inv]
  congr 1
  field_simp

/-! ## Case 2's length, instantiated

With the widths taken from the actual cardinalities, case 2's three fields cost
`log₂(R^w·C) + a·(1 + log₂6 − log₂ρ) + 2` — the shape `branch2_fits` consumes. -/

/- The case-2 code with its widths instantiated. -/
/- **Case 2's length bound.** The three fields cost
`log₂(R^w·C(n−u,v)) + a·(4 − log₂ρ) + 3`: the trimming slack `|𝓕| ≤ R^w + 1` costs one bit in
the `k_𝓕` width and one more `a` in the exceptional count's `(8/ρ)^a`. -/
theorem case2Code'_length_le {A : Finset α} {a b : ℕ}
    (hsp : IsRaoSpread R w 𝓕) (hSX : ∀ T ∈ 𝓕, T ⊆ X) (hS : S ∈ 𝓕)
    (hAS : A ⊆ chi 𝓕 S U) (hFcard : ((𝓕.card : ℕ) : ℝ) ≤ R ^ w + 1) (hv0 : 0 < v)
    (hAb : A.card = b) (hSa : (chi 𝓕 S U).card = a) (ha1 : 1 ≤ a) (hR : 1 ≤ R) (hρ : 0 < ρ)
    (hav : a ≤ v) (hvX : v ≤ (X \ U).card) (han : a < (X \ U).card) (haw : a ≤ w)
    (h3 : (((X \ U).card : ℕ) : ℝ) ≤ 3 * ((((X \ U).card - a : ℕ)) : ℝ))
    (hRx : 1 ≤ R * ((v : ℝ) / ((((X \ U).card - a : ℕ)) : ℝ)))
    (hRvn : 1 ≤ R * ((v : ℝ) / (((X \ U).card : ℕ) : ℝ)))
    (hVmem : V ∈ exceptional 𝓕 X U S A v a (phi R ρ vn w a b))
    (hvn : vn = (v : ℝ) / (((X \ U).card : ℕ) : ℝ)) (_hab : b = a ∨ b ≤ a) :
    ((width 𝓕.card : ℕ) : ℝ) + (a : ℝ)
        + ((width (exceptional 𝓕 X U S A v a (phi R ρ vn w a b)).card : ℕ) : ℝ)
      ≤ ((w : ℝ) * Real.logb 2 R
            + Real.logb 2 ((((X \ U).card.choose v : ℕ)) : ℝ))
          + (a : ℝ) * (4 - Real.logb 2 ρ) + 3 := by
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
  -- field (2): `S` among the members — `R^w + 1 ≤ 2R^w` costs the extra bit
  have hF1 : 1 ≤ 𝓕.card := Finset.card_pos.mpr ⟨S, hS⟩
  have hkF : ((width 𝓕.card : ℕ) : ℝ) ≤ (w : ℝ) * Real.logb 2 R + 2 := by
    have h2Rw : ((𝓕.card : ℕ) : ℝ) ≤ 2 * R ^ w := by
      have h1 : (1 : ℝ) ≤ R ^ w := one_le_pow₀ hR
      linarith
    have hwl := width_le hF1 h2Rw
    have hsplit : Real.logb 2 (2 * R ^ w) = 1 + (w : ℝ) * Real.logb 2 R := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
    rw [hsplit] at hwl
    linarith
  -- field (4): `V` among the exceptional sets
  have hE1 : 1 ≤ (exceptional 𝓕 X U S A v a (phi R ρ vn w a b)).card :=
    Finset.card_pos.mpr ⟨V, hVmem⟩
  have hEbound := card_exceptional_le (b := b) hsp hSX hAS hFcard hv0 hAb hSa ha1 hR hρ hav hvX
    han haw h3 hRx hRvn
  rw [← hvn] at hEbound
  have hCpos : (0 : ℝ) < (((X \ U).card.choose v : ℕ) : ℝ) := by
    have : 0 < (X \ U).card.choose v := Nat.choose_pos hvX
    exact_mod_cast this
  have hkE : ((width (exceptional 𝓕 X U S A v a (phi R ρ vn w a b)).card : ℕ) : ℝ)
      ≤ Real.logb 2 ((((X \ U).card.choose v : ℕ)) : ℝ)
          + (a : ℝ) * (3 - Real.logb 2 ρ) + 1 := by
    have hb := width_le hE1 hEbound
    have h8 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hsplit : Real.logb 2 (((((X \ U).card.choose v : ℕ)) : ℝ) * (8 / ρ) ^ a)
        = Real.logb 2 ((((X \ U).card.choose v : ℕ)) : ℝ)
            + (a : ℝ) * (3 - Real.logb 2 ρ) := by
      rw [Real.logb_mul (ne_of_gt hCpos) (by positivity), Real.logb_pow,
        Real.logb_div (by norm_num) (ne_of_gt hρ), h8]
    rw [hsplit] at hb
    linarith
  linarith

/-! ## Case 1's length, instantiated

The five fields cost `log₂(R^w·C) + a·(log₂ρ + 3) − b·log₂κ + 3`. The cancellation to watch:
field (3) costs `a·log₂(n'/v) = −a·log₂vn`, and `log₂φ` contributes `+a·log₂vn` — so `vn`
disappears from the total, leaving only `a·log₂ρ` and the `−b·log₂κ` that pays for the
contraction. -/

/- The case-1 code with its widths instantiated. -/
/- **Case 1's length bound.** -/
theorem case1_length_le {A : Finset α} {a b : ℕ}
    (hS : S ∈ 𝓕) (hSX : S ⊆ X) (hV : V ∈ (X \ U).powersetCard v)
    (hAS : A ⊆ chi 𝓕 S U) (hAb : A.card = b)
    (hAb' : A.card = (chi 𝓕 S (U ∪ V)).card) (hSa : (chi 𝓕 S U).card = a)
    (hnot2 : ¬ Case2 𝓕 X U S V v w R ρ vn)
    (hR : 0 < R) (hρ : 0 < ρ) (hvn : vn = (v : ℝ) / (((X \ U).card : ℕ) : ℝ))
    (hv1 : 1 ≤ v) (hvX : v ≤ (X \ U).card) (hbw : b ≤ w) :
    ((a : ℝ) + 1) + ((width (Dcands X U v a).card : ℕ) : ℝ)
        + (((chi 𝓕 (jWitness 𝓕 U (V ∪ chi 𝓕 S U)) U).card : ℕ) : ℝ)
        + ((width (tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℕ) : ℝ) + (a : ℝ)
      ≤ ((w : ℝ) * Real.logb 2 R
            + Real.logb 2 ((((X \ U).card.choose v : ℕ)) : ℝ))
          + (a : ℝ) * (Real.logb 2 ρ + 3)
          - (b : ℝ) * (Real.logb 2 R + Real.logb 2 vn) + 3 := by
  have hn'0 : 0 < (X \ U).card := lt_of_lt_of_le hv1 hvX
  have hn'R : (0 : ℝ) < (((X \ U).card : ℕ) : ℝ) := by exact_mod_cast hn'0
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
  have hvnpos : 0 < vn := by rw [hvn]; positivity
  have hCpos : (0 : ℝ) < (((X \ U).card.choose v : ℕ) : ℝ) := by
    have : 0 < (X \ U).card.choose v := Nat.choose_pos hvX
    exact_mod_cast this
  obtain ⟨hVX, hVcard⟩ := Finset.mem_powersetCard.mp hV
  -- field (3): the candidates for `D`
  have hD1 : 1 ≤ (Dcands X U v a).card := by
    have := one_le_Dcands_card (𝓕 := 𝓕) (V := V) hS hSX hV
    rwa [hSa] at this
  have hDb : ((width (Dcands X U v a).card : ℕ) : ℝ)
      ≤ Real.logb 2 ((((X \ U).card.choose v : ℕ)) : ℝ) - (a : ℝ) * Real.logb 2 vn + 1 := by
    have hbound := card_Dcands_le (X := X) (U := U) hv1 hvX a
    have hb := width_le hD1 hbound
    have hsplit : Real.logb 2 (((((X \ U).card.choose v : ℕ)) : ℝ)
          * ((((X \ U).card : ℕ) : ℝ) / (v : ℝ)) ^ a)
        = Real.logb 2 ((((X \ U).card.choose v : ℕ)) : ℝ) - (a : ℝ) * Real.logb 2 vn := by
      rw [Real.logb_mul (ne_of_gt hCpos) (by positivity), Real.logb_pow, hvn,
        logb_inv_vn (n' := (X \ U).card) hv1 hn'0]
      ring
    rw [hsplit] at hb
    exact hb
  -- field (4): `|χ(j,U)| ≤ a`
  have hj : (((chi 𝓕 (jWitness 𝓕 U (V ∪ chi 𝓕 S U)) U).card : ℕ) : ℝ) ≤ (a : ℝ) := by
    have := jWitness_card_le (𝓕 := 𝓕) (U := U) (W := V) (S := S) hS
    rw [hSa] at this
    exact_mod_cast this
  -- field (5): the class, bounded by `φ` because we are not in case 2
  have hτ1 : 1 ≤ (tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card := by
    have := one_le_tau_card (𝓕 := 𝓕) (U := U) (V := V) hS hAS
    rwa [hSa] at this
  have hτb : ((width (tau 𝓕 U A (V ∪ chi 𝓕 S U) a).card : ℕ) : ℝ)
      ≤ ((w : ℝ) * Real.logb 2 R + (a : ℝ) * (Real.logb 2 ρ + Real.logb 2 vn)
          - (b : ℝ) * (Real.logb 2 R + Real.logb 2 vn)) + 1 := by
    have hbound := tau_card_le_phi_of_not_case2 (X := X) (v := v) hAS hAb' hV hnot2
    rw [hSa, hAb] at hbound
    have hb := width_le hτ1 hbound
    rwa [logb_phi hR hρ hvnpos hbw] at hb
  linarith

/-! ## Rao's Lemma 4

Both branch bounds are now unconditional, so the contraction is too. -/

open scoped Classical in
/- Rao's encoding with every width instantiated. -/
noncomputable def raoCode' (𝓕 : Finset (Finset α)) (X U : Finset α) (v w : ℕ) (R ρ vn : ℝ)
    (hSX : ∀ T ∈ 𝓕, T ⊆ X) : Coding.Code {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v} :=
  raoCode (w := w) (R := R) (ρ := ρ) (vn := vn) hSX
    (fun a => width (Dcands X U v a).card) (fun _ => card_le_two_pow_width _)
    (fun a D A => width (tau 𝓕 U A D a).card) (fun _ _ _ => card_le_two_pow_width _)
    (width 𝓕.card) (card_le_two_pow_width _)
    (fun S A => width (exceptional 𝓕 X U S A v (chi 𝓕 S U).card
      (phi R ρ vn w (chi 𝓕 S U).card A.card)).card) (fun _ _ => card_le_two_pow_width _)

/- **Rao's Lemma 4**: one round of sampling contracts the summed residual by `2/3`. -/
theorem contraction (hu : IsUniform w 𝓕) (hsp : IsRaoSpread R w 𝓕)
    (hSX : ∀ T ∈ 𝓕, T ⊆ X)
    (hFle : ((𝓕.card : ℕ) : ℝ) ≤ R ^ w + 1) (hFge : R ^ w ≤ ((𝓕.card : ℕ) : ℝ))
    (hR : 1 ≤ R) (hρ : 0 < ρ) (hvn : vn = (v : ℝ) / (((X \ U).card : ℕ) : ℝ))
    (hv1 : 1 ≤ v) (hvX : v ≤ (X \ U).card) (hwv : w ≤ v) (hwn : w < (X \ U).card)
    (h3 : (((X \ U).card : ℕ) : ℝ) ≤ 3 * ((((X \ U).card - w : ℕ)) : ℝ))
    (hRx : 1 ≤ R * ((v : ℝ) / (((X \ U).card : ℕ) : ℝ)))
    (hane : ∀ T ∈ 𝓕, 1 ≤ (chi 𝓕 T U).card)
    (hρ23 : 23 ≤ Real.logb 2 ρ)
    (hκ : Real.logb 2 R + Real.logb 2 vn = 2 * Real.logb 2 ρ - 1)
    (hne : (pairs 𝓕 X U v).Nonempty) :
    3 * ∑ p ∈ pairs 𝓕 X U v, ((chi 𝓕 p.2 (U ∪ p.1)).card : ℝ)
      ≤ 2 * ∑ p ∈ pairs 𝓕 X U v, ((chi 𝓕 p.2 U).card : ℝ) := by
  classical
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
  have hn'0 : 0 < (X \ U).card := lt_of_lt_of_le hv1 hvX
  have hn'R : (0 : ℝ) < (((X \ U).card : ℕ) : ℝ) := by exact_mod_cast hn'0
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
  have hvnpos : 0 < vn := by rw [hvn]; positivity
  have hCpos : (0 : ℝ) < (((X \ U).card.choose v : ℕ) : ℝ) := by
    have : 0 < (X \ U).card.choose v := Nat.choose_pos hvX
    exact_mod_cast this
  set C := raoCode' 𝓕 X U v w R ρ vn hSX with hC
  set N : ℝ := R ^ w * (((X \ U).card.choose v : ℕ) : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; positivity
  have hlogN : Real.logb 2 N
      = (w : ℝ) * Real.logb 2 R + Real.logb 2 ((((X \ U).card.choose v : ℕ)) : ℝ) := by
    rw [hNdef, Real.logb_mul (by positivity) (ne_of_gt hCpos), Real.logb_pow]
  -- the pair set is big enough
  have hcard : N ≤ ((pairs 𝓕 X U v).card : ℝ) := by
    have hpc : (pairs 𝓕 X U v).card = ((X \ U).card.choose v) * 𝓕.card := by
      rw [pairs, Finset.card_product, Finset.card_powersetCard]
    rw [hNdef, hpc]
    push_cast
    calc R ^ w * (((X \ U).card.choose v : ℕ) : ℝ)
        ≤ ((𝓕.card : ℕ) : ℝ) * (((X \ U).card.choose v : ℕ) : ℝ) := by
          exact mul_le_mul_of_nonneg_right hFge (le_of_lt hCpos)
      _ = (((X \ U).card.choose v : ℕ) : ℝ) * ((𝓕.card : ℕ) : ℝ) := by ring
  -- residuals: positive, and shrinking in `W`
  have ha : ∀ p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v},
      1 ≤ (chi 𝓕 p.1.2 U).card := fun p => hane _ (mem_pairs.mp p.2).2
  have hb : ∀ p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v},
      (chi 𝓕 p.1.2 (U ∪ p.1.1)).card ≤ (chi 𝓕 p.1.2 U).card := fun p =>
    chi_card_mono (mem_pairs.mp p.2).2 Finset.subset_union_left
  -- the per-pair length bound, branch by branch
  have hlen : ∀ p : {p : Finset α × Finset α // p ∈ pairs 𝓕 X U v},
      ((C.enc p).length : ℝ)
        ≤ 1 + (Real.logb 2 N + ((chi 𝓕 p.1.2 U).card : ℝ) * (Real.logb 2 ρ + 3)
            - ((chi 𝓕 p.1.2 (U ∪ p.1.1)).card : ℝ) * (Real.logb 2 R + Real.logb 2 vn) + 3)
      ∨ ((C.enc p).length : ℝ)
        ≤ 1 + (Real.logb 2 N + ((chi 𝓕 p.1.2 U).card : ℝ)
            * (4 - Real.logb 2 ρ) + 3) := by
    intro p
    obtain ⟨hV, hS⟩ := mem_pairs.mp p.2
    set S := p.1.2 with hSdef
    set V := p.1.1 with hVdef
    have hSXm : S ⊆ X := hSX S hS
    have haw : (chi 𝓕 S U).card ≤ w := by
      calc (chi 𝓕 S U).card ≤ S.card := Finset.card_le_card (chi_subset hS)
        _ = w := hu hS
    have hbw : (chi 𝓕 S (U ∪ V)).card ≤ w :=
      le_trans (chi_card_mono hS Finset.subset_union_left) haw
    have hlength := Coding.Code.length_byCases (IsCase2 𝓕 X U v w R ρ vn)
      (branch1 hSX (fun a => width (Dcands X U v a).card) (fun _ => card_le_two_pow_width _)
        (fun a D A => width (tau 𝓕 U A D a).card) (fun _ _ _ => card_le_two_pow_width _))
      (branch2 (width 𝓕.card) (card_le_two_pow_width _)
        (fun S A => width (exceptional 𝓕 X U S A v (chi 𝓕 S U).card
          (phi R ρ vn w (chi 𝓕 S U).card A.card)).card) (fun _ _ => card_le_two_pow_width _)) p
    by_cases hcase : IsCase2 𝓕 X U v w R ρ vn p
    · -- case 2
      refine Or.inr ?_
      rw [hC, raoCode', raoCode, hlength, dif_pos hcase]
      have hlen2 : ((branch2 (𝓕 := 𝓕) (X := X) (U := U) (v := v) (w := w) (R := R) (ρ := ρ)
          (vn := vn) (width 𝓕.card) (card_le_two_pow_width _)
          (fun S A => width (exceptional 𝓕 X U S A v (chi 𝓕 S U).card
            (phi R ρ vn w (chi 𝓕 S U).card A.card)).card)
          (fun _ _ => card_le_two_pow_width _)).enc ⟨p, hcase⟩).length
          = width 𝓕.card + (chi 𝓕 S U).card
            + width (exceptional 𝓕 X U S (Classical.choose hcase) v (chi 𝓕 S U).card
                (phi R ρ vn w (chi 𝓕 S U).card (Classical.choose hcase).card)).card := by
        exact case2Code_length 𝓕 X U v w R ρ vn (width 𝓕.card) (card_le_two_pow_width _)
          (fun S A => width (exceptional 𝓕 X U S A v (chi 𝓕 S U).card
            (phi R ρ vn w (chi 𝓕 S U).card A.card)).card) (fun _ _ => card_le_two_pow_width _)
          (case2Encode 𝓕 X U v w R ρ vn ⟨p.1, (mem_pairs.mp p.2).2, hcase⟩)
      rw [hlen2]
      obtain ⟨hAS, hAb, hAmem⟩ := Classical.choose_spec hcase
      push_cast
      have := case2Code'_length_le (V := V) (A := Classical.choose hcase)
        (a := (chi 𝓕 S U).card) (b := (Classical.choose hcase).card)
        hsp hSX hS hAS hFle (by omega) rfl rfl (hane S hS) hR hρ (le_trans haw hwv) hvX
        (lt_of_le_of_lt haw hwn) haw
        (by
          have hmono : ((((X \ U).card - w : ℕ)) : ℝ)
              ≤ ((((X \ U).card - (chi 𝓕 S U).card : ℕ)) : ℝ) := by
            have : ((X \ U).card - w : ℕ) ≤ ((X \ U).card - (chi 𝓕 S U).card : ℕ) := by omega
            exact_mod_cast this
          linarith)
        (by
          have hmono : ((((X \ U).card : ℕ)) : ℝ)
              ≥ ((((X \ U).card - (chi 𝓕 S U).card : ℕ)) : ℝ) := by
            have : ((X \ U).card - (chi 𝓕 S U).card : ℕ) ≤ (X \ U).card := by omega
            exact_mod_cast this
          have hden : (0 : ℝ) < ((((X \ U).card - (chi 𝓕 S U).card : ℕ)) : ℝ) := by
            have : 0 < ((X \ U).card - (chi 𝓕 S U).card : ℕ) := by omega
            exact_mod_cast this
          have hdiv : (v : ℝ) / (((X \ U).card : ℕ) : ℝ)
              ≤ (v : ℝ) / ((((X \ U).card - (chi 𝓕 S U).card : ℕ)) : ℝ) := by
            apply div_le_div_of_nonneg_left (le_of_lt hvR) hden hmono
          nlinarith [hRx, hdiv, hR0])
        hRx hAmem hvn (Or.inr (by rw [hAb]; exact chi_card_mono hS Finset.subset_union_left))
      rw [hlogN]
      linarith [this]
    · -- case 1
      refine Or.inl ?_
      rw [hC, raoCode', raoCode, hlength, dif_neg hcase]
      have hlen1 : ((branch1 (𝓕 := 𝓕) (X := X) (U := U) (v := v) (w := w) (R := R) (ρ := ρ)
          (vn := vn) hSX (fun a => width (Dcands X U v a).card)
          (fun _ => card_le_two_pow_width _)
          (fun a D A => width (tau 𝓕 U A D a).card)
          (fun _ _ _ => card_le_two_pow_width _)).enc ⟨p, hcase⟩).length
          = ((chi 𝓕 S U).card + 1) + width (Dcands X U v (chi 𝓕 S U).card).card
            + (chi 𝓕 (jWitness 𝓕 U (V ∪ chi 𝓕 S U)) U).card
            + width (tau 𝓕 U (Classical.choose
                (exists_A_field (𝓕 := 𝓕) (U := U) (V := V) (S := S) hS))
                (V ∪ chi 𝓕 S U) (chi 𝓕 S U).card).card
            + (chi 𝓕 S U).card := by
        exact case1PairCode_length 𝓕 X U v hSX (fun a => width (Dcands X U v a).card)
          (fun _ => card_le_two_pow_width _) (fun a D A => width (tau 𝓕 U A D a).card)
          (fun _ _ _ => card_le_two_pow_width _) ⟨p.1, p.2⟩
      rw [hlen1]
      obtain ⟨hAj, hAb, hAtau⟩ := Classical.choose_spec
        (exists_A_field (𝓕 := 𝓕) (U := U) (V := V) (S := S) hS)
      have hAS : Classical.choose
          (exists_A_field (𝓕 := 𝓕) (U := U) (V := V) (S := S) hS) ⊆ chi 𝓕 S U :=
        (mem_tau.mp hAtau).2.1
      push_cast
      have := case1_length_le (A := Classical.choose
          (exists_A_field (𝓕 := 𝓕) (U := U) (V := V) (S := S) hS))
        (a := (chi 𝓕 S U).card) (b := (chi 𝓕 S (U ∪ V)).card)
        hS hSXm hV hAS hAb hAb rfl hcase hR0 hρ hvn hv1 hvX hbw
      rw [hlogN]
      linarith [this]
  exact contraction_of_branch_bounds C hN hne hcard
    (fun p => raoCode_enc_ne_nil hSX _ _ _ _ _ _ _ _ p) ha hb
    (by rw [hκ]; linarith) (by rw [hκ]) hρ23 hκ hlen

end Rao

end Sunflower
end

/-! Adapted from Sunflower.RaoCover -/
section
/-
# Iterating the contraction

`RaoLengths.contraction` bounds one round: for a *fixed* `U`, sampling `V` contracts the summed
residual by `2/3`. Rao then iterates it, sampling `W = U₁ ∪ ⋯ ∪ U_m` in `m` rounds and
concluding `E|χ(X,W)| ≤ k·(2/3)^m`.

Turning "one round" into "`m` rounds" needs the exact decomposition of a uniform `(u+v)`-set
into a uniform pair `(U,V)`:

  `∑_{|U|=u} ∑_{|V|=v, V ⊆ X\U} f(U ∪ V) = C(u+v, u) · ∑_{|W|=u+v} f(W)`,

since every `W` arises from exactly `C(u+v,u)` pairs. `SpreadCore.failCount_compose` is the
same double count specialized to `failCount` and stated as an inequality; the iteration needs
it as an identity for an arbitrary summand, so it is proved here in that form.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

namespace Rao

variable {α : Type*} [DecidableEq α]

/- **The decomposition identity.** Summing over disjoint pairs `(U,V)` of sizes `u` and `v` is
summing over `(u+v)`-sets, each counted `C(u+v,u)` times — once per way of splitting it. -/
theorem sum_pair_union {X : Finset α} (u v : ℕ) (f : Finset α → ℝ) :
    ∑ U ∈ X.powersetCard u, ∑ V ∈ (X \ U).powersetCard v, f (U ∪ V)
      = ((u + v).choose u : ℝ) * ∑ W ∈ X.powersetCard (u + v), f W := by
  classical
  -- the right side, as a double sum over `(W, U)` with `U ⊆ W`
  have hRHS : ((u + v).choose u : ℝ) * ∑ W ∈ X.powersetCard (u + v), f W
      = ∑ W ∈ X.powersetCard (u + v), ∑ _U ∈ W.powersetCard u, f W := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hW).2,
      nsmul_eq_mul]
  rw [hRHS, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (i := fun x => (⟨x.1 ∪ x.2, x.1⟩ : (_ : Finset α) × Finset α))
    (j := fun y => (⟨y.2, y.1 \ y.2⟩ : (_ : Finset α) × Finset α)) ?_ ?_ ?_ ?_ ?_
  · -- `(U,V) ↦ (U ∪ V, U)` lands in the right set
    rintro ⟨U, V⟩ hx
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hx
    obtain ⟨⟨hUX, hUcard⟩, hVXU, hVcard⟩ := hx
    have hdisj : Disjoint U V := by
      refine Finset.disjoint_left.mpr fun x hxU hxV => ?_
      exact (Finset.mem_sdiff.mp (hVXU hxV)).2 hxU
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.union_subset hUX (le_trans hVXU Finset.sdiff_subset), ?_⟩,
      Finset.subset_union_left, hUcard⟩
    rw [Finset.card_union_of_disjoint hdisj, hUcard, hVcard]
  · -- and `(W,U) ↦ (U, W \ U)` comes back
    rintro ⟨W, U⟩ hy
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hy
    obtain ⟨⟨hWX, hWcard⟩, hUW, hUcard⟩ := hy
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨le_trans hUW hWX, hUcard⟩, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_sdiff.mpr ⟨hWX hx.1, hx.2⟩
    · rw [Finset.card_sdiff_of_subset hUW, hWcard, hUcard]
      omega
  · -- the two maps are mutually inverse
    rintro ⟨U, V⟩ hx
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hx
    obtain ⟨⟨hUX, hUcard⟩, hVXU, hVcard⟩ := hx
    have hdisj : Disjoint V U := by
      refine Finset.disjoint_left.mpr fun x hxV hxU => ?_
      exact (Finset.mem_sdiff.mp (hVXU hxV)).2 hxU
    have : (U ∪ V) \ U = V := by
      rw [Finset.union_sdiff_left]
      exact Finset.sdiff_eq_self_of_disjoint hdisj
    rw [Sigma.mk.injEq]
    exact ⟨rfl, by rw [this]⟩
  · rintro ⟨W, U⟩ hy
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hy
    obtain ⟨⟨hWX, hWcard⟩, hUW, hUcard⟩ := hy
    have h1 : U ∪ (W \ U) = W := Finset.union_sdiff_of_subset hUW
    simp only [Sigma.mk.injEq, heq_eq_eq]
    exact ⟨h1, trivial⟩
  · rintro ⟨U, V⟩ _
    rfl

/- The specialisation the iteration uses: the summed residual at level `u + v`, summed over
all splits, is the residual summed over `(u+v)`-sets. -/
theorem sum_pair_chiSum {X : Finset α} (𝓕 : Finset (Finset α)) (u v : ℕ) :
    ∑ U ∈ X.powersetCard u, ∑ V ∈ (X \ U).powersetCard v,
        ∑ S ∈ 𝓕, ((chi 𝓕 S (U ∪ V)).card : ℝ)
      = ((u + v).choose u : ℝ) * ((chiSum X 𝓕 (u + v) : ℕ) : ℝ) := by
  classical
  have h := sum_pair_union (X := X) u v (fun W => ∑ S ∈ 𝓕, ((chi 𝓕 S W).card : ℝ))
  rw [h]
  congr 1
  rw [chiSum]
  push_cast
  rfl

/- And the other side: for fixed `U` the inner sum does not depend on `V`. -/
/-! ## One round, over all `U`
Summing `contraction` over the `u`-sets and re-assembling with `sum_pair_union` gives a
recursion between consecutive slices. The `U`s that already cover a member contribute `0` to
both sides — that is the `chi_pos_or_all_covered` dichotomy doing its work — and the rest
satisfy the contraction's hypotheses. -/
theorem chiSum_eq_sum {X : Finset α} (𝓕 : Finset (Finset α)) (m : ℕ) :
    ((chiSum X 𝓕 m : ℕ) : ℝ)
      = ∑ W ∈ X.powersetCard m, ∑ S ∈ 𝓕, ((chi 𝓕 S W).card : ℝ) := by
  rw [chiSum]; push_cast; rfl

/- **One round.** `3·chiSum(u+v)·C(n,u) ≤ 2·chiSum(u)·C(n,u+v)`: after normalising by the
number of slices, the summed residual drops by `2/3`. -/
theorem chiSum_step {X : Finset α} {𝓕 : Finset (Finset α)} {u v w : ℕ} {R ρ vn : ℝ}
    (hu : IsUniform w 𝓕) (hsp : IsRaoSpread R w 𝓕) (hSX : ∀ T ∈ 𝓕, T ⊆ X)
    (hFle : ((𝓕.card : ℕ) : ℝ) ≤ R ^ w + 1) (hFge : R ^ w ≤ ((𝓕.card : ℕ) : ℝ))
    (hR : 1 ≤ R) (hρ : 0 < ρ) (hne𝓕 : 𝓕.Nonempty)
    (hvn : vn = (v : ℝ) / (((X.card - u : ℕ)) : ℝ))
    (hv1 : 1 ≤ v) (hvX : v ≤ X.card - u) (hwv : w ≤ v) (hwn : w < X.card - u)
    (h3 : (((X.card - u : ℕ)) : ℝ) ≤ 3 * (((X.card - u - w : ℕ)) : ℝ))
    (hRx : 1 ≤ R * ((v : ℝ) / (((X.card - u : ℕ)) : ℝ)))
    (hρ23 : 23 ≤ Real.logb 2 ρ)
    (hκ : Real.logb 2 R + Real.logb 2 vn = 2 * Real.logb 2 ρ - 1) :
    3 * ((chiSum X 𝓕 (u + v) : ℕ) : ℝ) * ((X.card.choose u : ℕ) : ℝ)
      ≤ 2 * ((chiSum X 𝓕 u : ℕ) : ℝ) * ((X.card.choose (u + v) : ℕ) : ℝ) := by
  classical
  -- the per-`U` bound
  have hper : ∀ U ∈ X.powersetCard u,
      3 * (∑ V ∈ (X \ U).powersetCard v, ∑ S ∈ 𝓕, ((chi 𝓕 S (U ∪ V)).card : ℝ))
        ≤ 2 * ((((X.card - u).choose v : ℕ)) : ℝ) * ∑ S ∈ 𝓕, ((chi 𝓕 S U).card : ℝ) := by
    intro U hU
    obtain ⟨hUX, hUcard⟩ := Finset.mem_powersetCard.mp hU
    have hsdiff : (X \ U).card = X.card - u := by
      rw [Finset.card_sdiff_of_subset hUX, hUcard]
    rcases chi_pos_or_all_covered 𝓕 U with hcov | hpos
    · -- `U` already covers a member: both sides vanish
      have hzero : ∀ S ∈ 𝓕, ((chi 𝓕 S U).card : ℝ) = 0 := by
        intro S hS
        rw [(chi_eq_empty_iff hS).mpr hcov]
        simp
      have hzero' : ∀ V ∈ (X \ U).powersetCard v,
          ∑ S ∈ 𝓕, ((chi 𝓕 S (U ∪ V)).card : ℝ) = 0 := by
        intro V _
        refine Finset.sum_eq_zero fun S hS => ?_
        rw [chi_eq_empty_of_covered hS hcov V]
        simp
      rw [Finset.sum_congr rfl hzero', Finset.sum_congr rfl hzero]
      simp
    · -- otherwise the contraction applies
      have hnepairs : (pairs 𝓕 X U v).Nonempty := by
        obtain ⟨S, hS⟩ := hne𝓕
        obtain ⟨V, hV⟩ : ((X \ U).powersetCard v).Nonempty :=
          Finset.powersetCard_nonempty.mpr (by omega)
        exact ⟨(V, S), mem_pairs.mpr ⟨hV, hS⟩⟩
      have hcon := contraction (U := U) (vn := vn) (ρ := ρ) hu hsp hSX hFle hFge hR hρ
        (by rw [hsdiff]; exact hvn) hv1 (by omega) hwv (by omega)
        (by rw [hsdiff]; exact h3) (by rw [hsdiff]; exact hRx) hpos hρ23 hκ hnepairs
      -- rewrite the sums over pairs as double sums
      rw [pairs, Finset.sum_product, Finset.sum_product] at hcon
      calc 3 * (∑ V ∈ (X \ U).powersetCard v, ∑ S ∈ 𝓕, ((chi 𝓕 S (U ∪ V)).card : ℝ))
          ≤ 2 * ∑ V ∈ (X \ U).powersetCard v, ∑ S ∈ 𝓕, ((chi 𝓕 S U).card : ℝ) := hcon
        _ = 2 * ((((X.card - u).choose v : ℕ)) : ℝ) * ∑ S ∈ 𝓕, ((chi 𝓕 S U).card : ℝ) := by
            rw [Finset.sum_const, Finset.card_powersetCard, hsdiff, nsmul_eq_mul]
            ring
  -- sum over `U`, then re-assemble with the decomposition identity
  have hstep : (∑ U ∈ X.powersetCard u,
        3 * (∑ V ∈ (X \ U).powersetCard v, ∑ S ∈ 𝓕, ((chi 𝓕 S (U ∪ V)).card : ℝ)))
      ≤ ∑ U ∈ X.powersetCard u,
        (2 * ((((X.card - u).choose v : ℕ)) : ℝ) * ∑ S ∈ 𝓕, ((chi 𝓕 S U).card : ℝ)) :=
    Finset.sum_le_sum hper
  rw [← Finset.mul_sum] at hstep
  have hR' : ∑ U ∈ X.powersetCard u,
        (2 * ((((X.card - u).choose v : ℕ)) : ℝ) * ∑ S ∈ 𝓕, ((chi 𝓕 S U).card : ℝ))
      = 2 * ((((X.card - u).choose v : ℕ)) : ℝ) * ((chiSum X 𝓕 u : ℕ) : ℝ) := by
    rw [chiSum_eq_sum, Finset.mul_sum]
  rw [hR', sum_pair_chiSum] at hstep
  -- `hstep : 3 * (C(u+v,u) * chiSum(u+v)) ≤ 2 * C(n−u,v) * chiSum(u)`
  have hun : u ≤ X.card := by omega
  have hidR : ((X.card.choose (u + v) : ℕ) : ℝ) * (((u + v).choose u : ℕ) : ℝ)
      = ((X.card.choose u : ℕ) : ℝ) * ((((X.card - u).choose v : ℕ)) : ℝ) := by
    have hid := Nat.choose_mul (n := X.card) (k := u + v) (s := u) (Nat.le_add_right _ _)
    have h' : u + v - u = v := by omega
    rw [h'] at hid
    exact_mod_cast hid
  have hposc : (0 : ℝ) < (((u + v).choose u : ℕ) : ℝ) := by
    have : 0 < (u + v).choose u := Nat.choose_pos (Nat.le_add_right _ _)
    exact_mod_cast this
  have hnn : (0 : ℝ) ≤ ((chiSum X 𝓕 u : ℕ) : ℝ) := by positivity
  -- multiply by `C(n,u)`, then cancel `C(u+v,u)`
  have hmul := mul_le_mul_of_nonneg_right hstep
    (by positivity : (0 : ℝ) ≤ ((X.card.choose u : ℕ) : ℝ))
  have hgoal : 3 * ((chiSum X 𝓕 (u + v) : ℕ) : ℝ) * ((X.card.choose u : ℕ) : ℝ)
      * (((u + v).choose u : ℕ) : ℝ)
      ≤ 2 * ((chiSum X 𝓕 u : ℕ) : ℝ) * ((X.card.choose (u + v) : ℕ) : ℝ)
      * (((u + v).choose u : ℕ) : ℝ) := by
    calc 3 * ((chiSum X 𝓕 (u + v) : ℕ) : ℝ) * ((X.card.choose u : ℕ) : ℝ)
          * (((u + v).choose u : ℕ) : ℝ)
        = (3 * ((((u + v).choose u : ℕ)) : ℝ) * ((chiSum X 𝓕 (u + v) : ℕ) : ℝ))
            * ((X.card.choose u : ℕ) : ℝ) := by ring
      _ ≤ (2 * ((((X.card - u).choose v : ℕ)) : ℝ) * ((chiSum X 𝓕 u : ℕ) : ℝ))
            * ((X.card.choose u : ℕ) : ℝ) := by
          have h := hmul
          linarith [h]
      _ = 2 * ((chiSum X 𝓕 u : ℕ) : ℝ)
            * (((X.card.choose u : ℕ) : ℝ) * ((((X.card - u).choose v : ℕ)) : ℝ)) := by ring
      _ = 2 * ((chiSum X 𝓕 u : ℕ) : ℝ)
            * (((X.card.choose (u + v) : ℕ) : ℝ) * (((u + v).choose u : ℕ) : ℝ)) := by
          rw [hidR]
      _ = 2 * ((chiSum X 𝓕 u : ℕ) : ℝ) * ((X.card.choose (u + v) : ℕ) : ℝ)
            * (((u + v).choose u : ℕ) : ℝ) := by ring
  exact le_of_mul_le_mul_right hgoal hposc

/-! ## Iterating

Normalised by the number of slices, `chiSum_step` reads `avg(u+v) ≤ (2/3)·avg(u)`. Iterating
from `avg(0) ≤ w·|𝓕|` gives Rao's `E|χ(X,W_j)| ≤ k·(2/3)^j`.

The step is taken as a hypothesis here rather than re-derived: its analytic side conditions
(`v ≤ n−u`, `n−u ≤ 3(n−u−w)`, and the choice of `ρ`, `vn` for that round) depend on `u`, and
supplying them is the schedule chase. Note that `vn` and `ρ` are parameters of the *encoding*
and may differ from round to round — the contraction's conclusion mentions neither. -/

/- The residual averaged over the slices of a given size. -/
noncomputable def chiAvg (X : Finset α) (𝓕 : Finset (Finset α)) (m : ℕ) : ℝ :=
  ((chiSum X 𝓕 m : ℕ) : ℝ) / ((X.card.choose m : ℕ) : ℝ)

/- `chiSum_step`, normalised. -/
theorem chiAvg_step {X : Finset α} {𝓕 : Finset (Finset α)} {u v : ℕ}
    (huv : u + v ≤ X.card)
    (h : 3 * ((chiSum X 𝓕 (u + v) : ℕ) : ℝ) * ((X.card.choose u : ℕ) : ℝ)
      ≤ 2 * ((chiSum X 𝓕 u : ℕ) : ℝ) * ((X.card.choose (u + v) : ℕ) : ℝ)) :
    chiAvg X 𝓕 (u + v) ≤ (2 / 3) * chiAvg X 𝓕 u := by
  have h1 : (0 : ℝ) < ((X.card.choose u : ℕ) : ℝ) := by
    have : 0 < X.card.choose u := Nat.choose_pos (by omega)
    exact_mod_cast this
  have h2 : (0 : ℝ) < ((X.card.choose (u + v) : ℕ) : ℝ) := by
    have : 0 < X.card.choose (u + v) := Nat.choose_pos huv
    exact_mod_cast this
  have hkey : ((chiSum X 𝓕 (u + v) : ℕ) : ℝ) / ((X.card.choose (u + v) : ℕ) : ℝ)
      ≤ (2 * ((chiSum X 𝓕 u : ℕ) : ℝ)) / (3 * ((X.card.choose u : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ h2 (by positivity)]
    linarith [h]
  calc chiAvg X 𝓕 (u + v)
      = ((chiSum X 𝓕 (u + v) : ℕ) : ℝ) / ((X.card.choose (u + v) : ℕ) : ℝ) := rfl
    _ ≤ (2 * ((chiSum X 𝓕 u : ℕ) : ℝ)) / (3 * ((X.card.choose u : ℕ) : ℝ)) := hkey
    _ = (2 / 3) * chiAvg X 𝓕 u := by rw [chiAvg]; field_simp

/- **The iteration.** `j` rounds of size `v` leave average residual `(2/3)^j` of the start. -/
theorem chiAvg_iter {X : Finset α} {𝓕 : Finset (Finset α)} {v : ℕ} :
    ∀ j : ℕ, (∀ i, i < j → chiAvg X 𝓕 (i * v + v) ≤ (2 / 3) * chiAvg X 𝓕 (i * v)) →
      chiAvg X 𝓕 (j * v) ≤ (2 / 3) ^ j * chiAvg X 𝓕 0 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
      intro hstep
      have h1 : chiAvg X 𝓕 ((j + 1) * v) ≤ (2 / 3) * chiAvg X 𝓕 (j * v) := by
        have h := hstep j (by omega)
        rwa [show j * v + v = (j + 1) * v by ring] at h
      have h2 := ih fun i hi => hstep i (by omega)
      calc chiAvg X 𝓕 ((j + 1) * v)
          ≤ (2 / 3) * chiAvg X 𝓕 (j * v) := h1
        _ ≤ (2 / 3) * ((2 / 3) ^ j * chiAvg X 𝓕 0) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (2 / 3) ^ (j + 1) * chiAvg X 𝓕 0 := by ring

/- The starting point: with nothing sampled, the average residual is at most `w` per member. -/
theorem chiAvg_zero_le {X : Finset α} {𝓕 : Finset (Finset α)} {w : ℕ} (hu : IsUniform w 𝓕) :
    chiAvg X 𝓕 0 ≤ ((𝓕.card : ℕ) : ℝ) * (w : ℝ) := by
  have h := chiSum_le (X := X) (m := 0) hu
  have hc : X.card.choose 0 = 1 := Nat.choose_zero_right _
  rw [chiAvg, hc]
  have hR : ((chiSum X 𝓕 0 : ℕ) : ℝ) ≤ ((𝓕.card * w : ℕ) : ℝ) := by
    rw [hc] at h
    exact_mod_cast le_trans h (le_of_eq (by ring))
  simpa using le_trans hR (le_of_eq (by push_cast; ring))

/- **Rao's `k·(2/3)^j`.** -/
theorem chiAvg_iter_le {X : Finset α} {𝓕 : Finset (Finset α)} {v w : ℕ} (hu : IsUniform w 𝓕)
    (j : ℕ) (hstep : ∀ i, i < j → chiAvg X 𝓕 (i * v + v) ≤ (2 / 3) * chiAvg X 𝓕 (i * v)) :
    chiAvg X 𝓕 (j * v) ≤ (2 / 3) ^ j * (((𝓕.card : ℕ) : ℝ) * (w : ℝ)) := by
  refine le_trans (chiAvg_iter j hstep) ?_
  exact mul_le_mul_of_nonneg_left (chiAvg_zero_le hu) (by positivity)

/-! ## The schedule

Two things are needed to turn the iteration into a covering statement: enough rounds that
`(2/3)^j·w` falls below `ε`, and a per-round hypothesis that a single condition on `R` can
discharge.

For the first, `log(3/2) ≥ 1/3` (i.e. `e ≤ (3/2)³`), so `j > 3·log(w/ε)` suffices — Rao's
`⌊α log(k/ε)/κ⌋` rounds, with the constant made explicit.

For the second, note that `ρ` is determined: `branch2_fits_trimmed` wants `log₂κ ≤ 2log₂ρ − 1`
and the `2/3` ratio wants `3(log₂ρ + 7) ≤ 2log₂κ`, and both hold exactly when `ρ = √(2κ)` and
`log₂κ ≥ 45`. So the round needs only `45 ≤ log₂(R·v/(n−u))`, and `ρ` can be built from it. -/

/- `e ≤ (3/2)³`, hence `log(3/2) ≥ 1/3`. -/
theorem log_three_halves_ge : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
  have he : Real.exp 1 < 3.375 := by
    have := Real.exp_one_lt_d9
    linarith
  have hcube : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpos : (0 : ℝ) < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
  have hle : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    nlinarith [hcube, he, hpos, sq_nonneg (Real.exp (1 / 3 : ℝ) - 3 / 2),
      sq_nonneg (Real.exp (1 / 3 : ℝ) + 3 / 2)]
  have := Real.log_le_log (Real.exp_pos _) hle
  rwa [Real.log_exp] at this

/- **The round count.** `j > 3·log(w/ε)` rounds bring `(2/3)^j·w` below `ε`. -/
theorem two_thirds_pow_lt {j : ℕ} {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε)
    (hj : 3 * Real.log (W / ε) < (j : ℝ)) : (2 / 3 : ℝ) ^ j * W < ε := by
  have h1 : (2 / 3 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log (2 / 3)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h2 : Real.log (2 / 3 : ℝ) = - Real.log (3 / 2 : ℝ) := by
    rw [show (2 : ℝ) / 3 = ((3 : ℝ) / 2)⁻¹ by norm_num, Real.log_inv]
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have h3 : (2 / 3 : ℝ) ^ j ≤ Real.exp (-(j : ℝ) / 3) := by
    rw [h1, h2]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [log_three_halves_ge, hjnn]
  have h4 : Real.exp (-(j : ℝ) / 3) < ε / W := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ε / W)]
    refine Real.exp_lt_exp.mpr ?_
    have hlog : Real.log (ε / W) = - Real.log (W / ε) := by
      rw [← Real.log_inv]
      congr 1
      field_simp
    rw [hlog]
    linarith
  calc (2 / 3 : ℝ) ^ j * W ≤ Real.exp (-(j : ℝ) / 3) * W :=
        mul_le_mul_of_nonneg_right h3 (le_of_lt hW)
    _ < (ε / W) * W := mul_lt_mul_of_pos_right h4 hW
    _ = ε := by field_simp

/- **The round, from a condition on `κ` alone.** `ρ` is not a free parameter: `ρ = √(2κ)` is
what makes both `branch2_fits_trimmed` and the `2/3` ratio hold, so the round needs only
`log₂κ ≥ 45`. -/
theorem chiSum_step_of_kappa {X : Finset α} {𝓕 : Finset (Finset α)} {u v w : ℕ} {R : ℝ}
    (hu : IsUniform w 𝓕) (hsp : IsRaoSpread R w 𝓕) (hSX : ∀ T ∈ 𝓕, T ⊆ X)
    (hFle : ((𝓕.card : ℕ) : ℝ) ≤ R ^ w + 1) (hFge : R ^ w ≤ ((𝓕.card : ℕ) : ℝ))
    (hR : 1 ≤ R) (hne𝓕 : 𝓕.Nonempty)
    (hv1 : 1 ≤ v) (hvX : v ≤ X.card - u) (hwv : w ≤ v) (hwn : w < X.card - u)
    (h3 : (((X.card - u : ℕ)) : ℝ) ≤ 3 * (((X.card - u - w : ℕ)) : ℝ))
    (hRx : 1 ≤ R * ((v : ℝ) / (((X.card - u : ℕ)) : ℝ)))
    (hκ45 : 45 ≤ Real.logb 2 R + Real.logb 2 ((v : ℝ) / (((X.card - u : ℕ)) : ℝ))) :
    3 * ((chiSum X 𝓕 (u + v) : ℕ) : ℝ) * ((X.card.choose u : ℕ) : ℝ)
      ≤ 2 * ((chiSum X 𝓕 u : ℕ) : ℝ) * ((X.card.choose (u + v) : ℕ) : ℝ) := by
  set vn : ℝ := (v : ℝ) / (((X.card - u : ℕ)) : ℝ) with hvndef
  set L : ℝ := Real.logb 2 R + Real.logb 2 vn with hLdef
  refine chiSum_step (ρ := (2 : ℝ) ^ ((L + 1) / 2)) (vn := vn) hu hsp hSX hFle hFge hR ?_ hne𝓕
    hvndef hv1 hvX hwv hwn h3 hRx ?_ ?_
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · rw [Real.logb_rpow (by norm_num) (by norm_num)]
    linarith [hκ45]
  · rw [Real.logb_rpow (by norm_num) (by norm_num)]
    ring

/- **The schedule.** `j` rounds of size `v` drive the average residual below `ε` per member.

The per-round hypotheses are discharged from conditions stated at the two extremes: the
geometric ones (`v` fits, `w` is small against what is left, `3w ≤ 2(n−u)`) are hardest at the
*end* of the schedule, so they are required at `u = jv`; the `κ`-condition is hardest at the
*start*, since `v/(n−u)` only grows as `u` does, so it is required at `u = 0`. That the two
pull in opposite directions is exactly why the total sampled has to stay below a constant
fraction of `n`. -/
theorem chiAvg_schedule {X : Finset α} {𝓕 : Finset (Finset α)} {v w j : ℕ} {R ε : ℝ}
    (hu : IsUniform w 𝓕) (hsp : IsRaoSpread R w 𝓕) (hSX : ∀ T ∈ 𝓕, T ⊆ X)
    (hFle : ((𝓕.card : ℕ) : ℝ) ≤ R ^ w + 1) (hFge : R ^ w ≤ ((𝓕.card : ℕ) : ℝ))
    (hR : 1 ≤ R) (hne𝓕 : 𝓕.Nonempty) (hw1 : 1 ≤ w)
    (hv1 : 1 ≤ v) (hwv : w ≤ v)
    (hjv : j * v + v ≤ X.card) (_hw3 : 3 * w ≤ 2 * (X.card - j * v))
    (_hwn : w < X.card - j * v)
    (hRv : 1 ≤ R * ((v : ℝ) / (((X.card : ℕ)) : ℝ)))
    (hκ : 45 ≤ Real.logb 2 R + Real.logb 2 ((v : ℝ) / (((X.card : ℕ)) : ℝ)))
    (hε : 0 < ε) (hj : 3 * Real.log ((w : ℝ) / ε) < (j : ℝ)) :
    chiAvg X 𝓕 (j * v) < ε * ((𝓕.card : ℕ) : ℝ) := by
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
  have hn0 : 0 < X.card := by omega
  have hnR : (0 : ℝ) < (((X.card : ℕ)) : ℝ) := by exact_mod_cast hn0
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
  have hF0 : (0 : ℝ) < ((𝓕.card : ℕ) : ℝ) := by
    have : 0 < 𝓕.card := Finset.card_pos.mpr hne𝓕
    exact_mod_cast this
  -- every round satisfies the step's hypotheses
  have hstep : ∀ i, i < j → chiAvg X 𝓕 (i * v + v) ≤ (2 / 3) * chiAvg X 𝓕 (i * v) := by
    intro i hi
    have hiv : i * v + v ≤ j * v := by
      have h := Nat.mul_le_mul_right v (show i + 1 ≤ j by omega)
      simpa [Nat.succ_mul] using h
    have hivn : i * v + v ≤ X.card := by omega
    have hA0 : 0 < X.card - i * v := by omega
    have hA0R : (0 : ℝ) < (((X.card - i * v : ℕ)) : ℝ) := by exact_mod_cast hA0
    have hAn : (((X.card - i * v : ℕ)) : ℝ) ≤ (((X.card : ℕ)) : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    -- `v/(n−u)` only grows with `u`, so the `κ`-condition at `u = 0` is the strongest
    have hdiv : (v : ℝ) / (((X.card : ℕ)) : ℝ) ≤ (v : ℝ) / (((X.card - i * v : ℕ)) : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hvR) hA0R hAn
    refine chiAvg_step hivn ?_
    refine chiSum_step_of_kappa hu hsp hSX hFle hFge hR hne𝓕 hv1 (by omega) hwv (by omega)
      ?_ ?_ ?_
    · -- `n−u ≤ 3(n−u−w)`
      have hnat : X.card - i * v ≤ 3 * (X.card - i * v - w) := by omega
      exact_mod_cast hnat
    · -- `1 ≤ R·v/(n−u)`
      calc (1 : ℝ) ≤ R * ((v : ℝ) / (((X.card : ℕ)) : ℝ)) := hRv
        _ ≤ R * ((v : ℝ) / (((X.card - i * v : ℕ)) : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (le_of_lt hR0)
    · -- `45 ≤ log₂R + log₂(v/(n−u))`
      have hmono : Real.logb 2 ((v : ℝ) / (((X.card : ℕ)) : ℝ))
          ≤ Real.logb 2 ((v : ℝ) / (((X.card - i * v : ℕ)) : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv
      linarith [hκ, hmono]
  -- iterate, then apply the round count
  have hiter := chiAvg_iter_le hu j hstep
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  have hpow := two_thirds_pow_lt (W := (w : ℝ)) (ε := ε) hwR hε hj
  calc chiAvg X 𝓕 (j * v)
      ≤ (2 / 3) ^ j * (((𝓕.card : ℕ) : ℝ) * (w : ℝ)) := hiter
    _ = ((𝓕.card : ℕ) : ℝ) * ((2 / 3) ^ j * (w : ℝ)) := by ring
    _ < ((𝓕.card : ℕ) : ℝ) * ε := mul_lt_mul_of_pos_left hpow hF0
    _ = ε * ((𝓕.card : ℕ) : ℝ) := by ring

/-! ## From residual to coverage

`RaoChi.fixedCount_mul_card_le_chiSum` says every uncovered `W` contributes at least `|𝓕|` to
`chiSum`. So a small average residual means few uncovered slices — which is the statement
Rao's Lemma 4 is for. -/

/- A small average residual bounds the uncovered slices. -/
theorem fixedCount_lt_of_chiAvg {X : Finset α} {𝓕 : Finset (Finset α)} {m : ℕ} {ε : ℝ}
    (hne𝓕 : 𝓕.Nonempty) (hm : m ≤ X.card) (h : chiAvg X 𝓕 m < ε * ((𝓕.card : ℕ) : ℝ)) :
    ((fixedCount X (fun W => ¬ ∃ T ∈ 𝓕, T ⊆ W) m : ℕ) : ℝ)
      < ε * ((X.card.choose m : ℕ) : ℝ) := by
  have hF0 : (0 : ℝ) < ((𝓕.card : ℕ) : ℝ) := by
    have : 0 < 𝓕.card := Finset.card_pos.mpr hne𝓕
    exact_mod_cast this
  have hC0 : (0 : ℝ) < ((X.card.choose m : ℕ) : ℝ) := by
    have : 0 < X.card.choose m := Nat.choose_pos hm
    exact_mod_cast this
  -- `chiSum = chiAvg · C(n,m)`
  have hchi : ((chiSum X 𝓕 m : ℕ) : ℝ) = chiAvg X 𝓕 m * ((X.card.choose m : ℕ) : ℝ) := by
    rw [chiAvg]
    field_simp
  have hcount : ((fixedCount X (fun W => ¬ ∃ T ∈ 𝓕, T ⊆ W) m : ℕ) : ℝ)
      * ((𝓕.card : ℕ) : ℝ) ≤ ((chiSum X 𝓕 m : ℕ) : ℝ) := by
    exact_mod_cast fixedCount_mul_card_le_chiSum X 𝓕 m
  have hlt : ((fixedCount X (fun W => ¬ ∃ T ∈ 𝓕, T ⊆ W) m : ℕ) : ℝ) * ((𝓕.card : ℕ) : ℝ)
      < (ε * ((X.card.choose m : ℕ) : ℝ)) * ((𝓕.card : ℕ) : ℝ) := by
    calc ((fixedCount X (fun W => ¬ ∃ T ∈ 𝓕, T ⊆ W) m : ℕ) : ℝ) * ((𝓕.card : ℕ) : ℝ)
        ≤ ((chiSum X 𝓕 m : ℕ) : ℝ) := hcount
      _ = chiAvg X 𝓕 m * ((X.card.choose m : ℕ) : ℝ) := hchi
      _ < (ε * ((𝓕.card : ℕ) : ℝ)) * ((X.card.choose m : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right h hC0
      _ = (ε * ((X.card.choose m : ℕ) : ℝ)) * ((𝓕.card : ℕ) : ℝ) := by ring
  exact lt_of_mul_lt_mul_right (le_of_lt hlt |>.lt_of_ne (by
    intro hEq
    exact absurd hEq (ne_of_lt hlt))) (le_of_lt hF0)

/- **Rao's covering estimate** (his Lemma 4, in the fixed-size model). For an absolutely
`R`-spread `w`-uniform family, a uniformly random `m`-subset of the ground set contains a
member except with probability `< ε`, once the schedule fits:

  `#{W : |W| = m, no member of 𝓕 inside W} < ε·C(n,m)`.

This is the endpoint of Phase C — the statement Phase D transfers to the `p`-biased model. -/
theorem rao_fixed_cover {X : Finset α} {𝓕 : Finset (Finset α)} {v w j : ℕ} {R ε : ℝ}
    (hu : IsUniform w 𝓕) (hsp : IsRaoSpread R w 𝓕) (hSX : ∀ T ∈ 𝓕, T ⊆ X)
    (hFle : ((𝓕.card : ℕ) : ℝ) ≤ R ^ w + 1) (hFge : R ^ w ≤ ((𝓕.card : ℕ) : ℝ))
    (hR : 1 ≤ R) (hne𝓕 : 𝓕.Nonempty) (hw1 : 1 ≤ w)
    (hv1 : 1 ≤ v) (hwv : w ≤ v)
    (hjv : j * v + v ≤ X.card) (hw3 : 3 * w ≤ 2 * (X.card - j * v))
    (hwn : w < X.card - j * v)
    (hRv : 1 ≤ R * ((v : ℝ) / (((X.card : ℕ)) : ℝ)))
    (hκ : 45 ≤ Real.logb 2 R + Real.logb 2 ((v : ℝ) / (((X.card : ℕ)) : ℝ)))
    (hε : 0 < ε) (hj : 3 * Real.log ((w : ℝ) / ε) < (j : ℝ)) :
    ((fixedCount X (fun W => ¬ ∃ T ∈ 𝓕, T ⊆ W) (j * v) : ℕ) : ℝ)
      < ε * ((X.card.choose (j * v) : ℕ) : ℝ) :=
  fixedCount_lt_of_chiAvg hne𝓕 (by omega)
    (chiAvg_schedule hu hsp hSX hFle hFge hR hne𝓕 hw1 hv1 hwv hjv hw3 hwn hRv hκ hε hj)

end Rao

end Sunflower
end

/-! Adapted from Sunflower.BridgeBack -/
section
/-
# The bridge in the other direction

`Sunflower.Bridge` transports a `p`-biased bound to the fixed-size model
(`fixedCount_le_two_mul_pBiased`), which is what the Janson chain consumes. Theorem 1.9 needs
the converse: the width-schedule iteration produces a bound on `failCount X σ m₀` — a count of
*`m₀`-element* subsets — while `IsSatisfying` (Definition 1.5) asks about a `p`-biased set.

Conditioning on `|R|` gives, for a **decreasing** event `P`,

  `Pr_p[P] ≤ f(m₀) + Pr_p[|R| < m₀]`,   `f(m) = fixedCount X P m / C(|X|, m)`,

since `f` is antitone in `m` (`Bridge.fixedCount_antitone_mul`) and `f ≤ 1` below `m₀`. So the
converse costs exactly one thing the development did not have: a **lower tail** for `|R|`.
`Bridge`'s Markov bound is the wrong direction — it controls `Pr[|R| > m₀]`, and Markov says
nothing about a variable falling below its mean.

This file supplies the missing estimate at the cheapest honest strength, Chebyshev:

* `expected_card_sq`, `variance_card` — the exact second moment, `E|R|² = p²n² + p(1−p)n`, by
  the same double count over `X × X` that `Bridge.expected_card` does over `X`
  (`pBiased_mem` on the diagonal, `pBiased_mem_pair` off it);
* `pBiased_card_lt_le` — `Pr[|R| < m₀]·(pn − m₀)² ≤ p(1−p)n`, hence `≤ 4/(pn)` at `2m₀ ≤ pn`;
* `pBiased_le_fixedCount_add_tail` and `pBiased_le_fixedCount_add_chebyshev` — the bridge
  itself, division-free.

Chebyshev rather than Chernoff is deliberate, and it suffices: ALWZ's Corollary 2.9 replaces
the ground set by a much larger one before sampling, and enlarging `X` is free here
(`pBiased_marginal_sdiff`: dummy elements outside every member do not change the probability,
and `IsSpread` never mentions the ground set). Once `p·|X| ≳ 1/β` the `4/(p|X|)` tail is below
`β`, with no exponential inequality anywhere.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

variable {α : Type*} [DecidableEq α]

/-! ## The second moment of `|R|` -/

/- `E|R|² = p²·n² + p(1−p)·n`, by double counting over `X × X`: the diagonal contributes
`Pr[i ∈ R] = p` and the off-diagonal `Pr[i, j ∈ R] = p²`. -/
  -- `|R|² = ∑_{i,j} 1_{i ∈ R} 1_{j ∈ R}`
  -- swap the sums
  -- each inner sum is `Pr[i ∈ R ∧ j ∈ R]`
  -- `∑_{i,j} (p or p²) = n·p + (n² − n)·p²`
/- `Var|R| = p(1−p)·n`, exactly. -/
/-! ## Chebyshev: the lower tail -/
/- **Chebyshev for `|R|`**: `Pr[|R| < m₀]·(p·n − m₀)² ≤ p(1−p)·n`. -/
/- The tail in the form the bridge uses: at `2m₀ ≤ p·n`, `Pr[|R| < m₀] ≤ 4/(p·n)`. -/
  -- `(pn − m₀)² ≥ (pn/2)²`
/-! ## Chernoff: the lower tail, exponentially
Chebyshev needs `p·|X| ≳ 1/β`, which forces the ground-set enlargement. The exponential bound
needs only `p·|X| ≳ log(1/β)`, which the spread hypothesis already supplies (`κ ≤ |X|`), so it
removes the enlargement from the path entirely. It costs one identity: the moment generating
function of `|R|` is `(pz + 1 − p)^{|X|}`, by the same `Finset.prod_add` that makes the weights
sum to `1` (`sum_pBiasedWeight`). -/
/- **The moment generating function of `|R|`**: `E z^{|R|} = (p·z + 1 − p)^{|X|}`. -/
lemma mgf_card (X : Finset α) (p z : ℝ) :
    ∑ R ∈ X.powerset, wt X p R * z ^ R.card = (p * z + (1 - p)) ^ X.card := by
  classical
  have h := Finset.prod_add (fun _ : α => p * z) (fun _ : α => 1 - p) X
  simp only [Finset.prod_const] at h
  rw [h]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hRX : R ⊆ X := Finset.mem_powerset.mp hR
  rw [wt_of_subset hRX, Finset.card_sdiff_of_subset hRX, mul_pow]
  ring

/- **Chernoff's lower tail, MGF form**: for `0 < z ≤ 1`,
`Pr[|R| < m₀]·z^{m₀} ≤ (p·z + 1 − p)^{|X|}`. -/
theorem pBiased_card_lt_mul_pow_le (X : Finset α) {p z : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hz0 : 0 < z) (hz1 : z ≤ 1) (m₀ : ℕ) :
    pBiased X p (fun R => R.card < m₀) * z ^ m₀ ≤ (p * z + (1 - p)) ^ X.card := by
  classical
  rw [pBiased_eq_sum_wt, ← mgf_card X p z, Finset.sum_mul]
  refine Finset.sum_le_sum fun R _ => ?_
  by_cases h : R.card < m₀
  · rw [if_pos h, mul_one]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0.le hz1 h.le)
      (wt_nonneg hp0 hp1 R)
  · rw [if_neg h, mul_zero, zero_mul]
    exact mul_nonneg (wt_nonneg hp0 hp1 R) (by positivity)

/- **The lower tail, exponentially.** At `z = 1/2`:
`Pr[|R| < m₀] ≤ exp(m₀·log 2 − p·|X|/2)`.

So `m₀ ≤ p·|X|/4` already gives `exp(−p·|X|/8)`: exponentially small in `p·|X|`, where
Chebyshev gives only `4/(p·|X|)`. -/
theorem pBiased_card_lt_le_exp (X : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m₀ : ℕ) :
    pBiased X p (fun R => R.card < m₀)
      ≤ Real.exp ((m₀ : ℝ) * Real.log 2 - p * (X.card : ℝ) / 2) := by
  have hmgf := pBiased_card_lt_mul_pow_le X hp0 hp1 (z := 1 / 2) (by norm_num) (by norm_num) m₀
  -- `(1 − p/2)^n ≤ exp(−p·n/2)`
  have hstep : (p * (1 / 2) + (1 - p)) ^ X.card ≤ Real.exp (- (p * (X.card : ℝ) / 2)) := by
    have hbase : p * (1 / 2) + (1 - p) = 1 + (- (p / 2)) := by ring
    have hle : (1 : ℝ) + (- (p / 2)) ≤ Real.exp (- (p / 2)) := Real.add_one_le_exp _ |>.trans_eq' (by ring)
    have hnn : (0 : ℝ) ≤ 1 + (- (p / 2)) := by linarith
    calc (p * (1 / 2) + (1 - p)) ^ X.card = (1 + (- (p / 2))) ^ X.card := by rw [hbase]
      _ ≤ (Real.exp (- (p / 2))) ^ X.card := pow_le_pow_left₀ hnn hle _
      _ = Real.exp (- (p / 2) * X.card) := by rw [← Real.exp_nat_mul]; ring_nf
      _ = Real.exp (- (p * (X.card : ℝ) / 2)) := by ring_nf
  -- divide by `(1/2)^{m₀}`
  have hpow : ((1 : ℝ) / 2) ^ m₀ = Real.exp (- ((m₀ : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    rw [one_div, inv_pow]
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ m₀ := by positivity
  rw [← le_div_iff₀ hpos] at hmgf
  refine le_trans hmgf ?_
  rw [div_le_iff₀ hpos, hpow, ← Real.exp_add]
  refine le_trans hstep (Real.exp_le_exp.mpr ?_)
  linarith

/-! ## The reverse bridge -/

omit [DecidableEq α] in
/- The count of "small" sets in a layer (strict version of `Bridge.fixedCount_card_le`). -/
lemma fixedCount_card_lt (X : Finset α) (m₀ m : ℕ) :
    fixedCount X (fun R => R.card < m₀) m = if m < m₀ then X.card.choose m else 0 := by
  classical
  rw [fixedCount]
  by_cases h : m < m₀
  · rw [if_pos h, Finset.filter_true_of_mem, Finset.card_powersetCard]
    exact fun R hR => (Finset.mem_powersetCard.mp hR).2 ▸ h
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun R hR => by rw [(Finset.mem_powersetCard.mp hR).2]; exact h

/- The layer weights sum to `1`. -/
lemma sum_layer_weights (X : Finset α) (p : ℝ) :
    ∑ m ∈ Finset.range (X.card + 1),
        (X.card.choose m : ℝ) * (p ^ m * (1 - p) ^ (X.card - m)) = 1 := by
  classical
  have h1 := pBiased_eq_sum_layers X p (fun _ => True)
  have h2 : pBiased X p (fun _ => True) = 1 := by
    rw [pBiased_eq_sum_wt]
    simpa using sum_wt X p
  have h3 : ∀ m, fixedCount X (fun _ => True) m = X.card.choose m := by
    intro m
    rw [fixedCount, Finset.filter_true_of_mem fun _ _ => trivial, Finset.card_powersetCard]
  calc ∑ m ∈ Finset.range (X.card + 1),
        (X.card.choose m : ℝ) * (p ^ m * (1 - p) ^ (X.card - m))
      = ∑ m ∈ Finset.range (X.card + 1),
          (fixedCount X (fun _ => True) m : ℝ) * (p ^ m * (1 - p) ^ (X.card - m)) :=
        Finset.sum_congr rfl fun m _ => by rw [h3 m]
    _ = pBiased X p (fun _ => True) := h1.symm
    _ = 1 := h2

/- **The reverse bridge.** For a decreasing event `P`,

`Pr_p[P] · C(n, m₀) ≤ fixedCount X P m₀ + Pr_p[|R| < m₀] · C(n, m₀)`,

i.e. the `p`-biased probability is at most the fixed-size probability at `m₀` plus the lower
tail. Below `m₀` the layer is bounded by `1`; at and above it, antitonicity of the fixed-size
probability applies and the layer weights sum to at most `1`. -/
theorem pBiased_le_fixedCount_add_tail {X : Finset α} {P : Finset α → Prop} [DecidablePred P]
    (hP : Decreasing P) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m₀ : ℕ} (_hm₀n : m₀ ≤ X.card) :
    pBiased X p P * (X.card.choose m₀ : ℝ)
      ≤ (fixedCount X P m₀ : ℝ)
        + pBiased X p (fun R => R.card < m₀) * (X.card.choose m₀ : ℝ) := by
  classical
  set n := X.card with hn
  set w : ℕ → ℝ := fun m => p ^ m * (1 - p) ^ (n - m) with hw
  have hwnn : ∀ m, 0 ≤ w m := fun m =>
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  -- termwise bound on each layer
  have key : ∀ m ∈ Finset.range (n + 1),
      (fixedCount X P m : ℝ) * w m * (n.choose m₀ : ℝ)
        ≤ (fixedCount X P m₀ : ℝ) * ((n.choose m : ℝ) * w m)
          + (fixedCount X (fun R => R.card < m₀) m : ℝ) * w m * (n.choose m₀ : ℝ) := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [fixedCount_card_lt]
    by_cases hmm : m < m₀
    · -- below `m₀`: bound the layer by the whole layer
      rw [if_pos hmm]
      have hle : (fixedCount X P m : ℝ) ≤ (n.choose m : ℝ) := by
        have : fixedCount X P m ≤ n.choose m := by
          rw [fixedCount, hn]
          calc ((Finset.powersetCard m X).filter P).card ≤ (Finset.powersetCard m X).card :=
                Finset.card_filter_le _ _
            _ = X.card.choose m := Finset.card_powersetCard m X
        exact_mod_cast this
      have h1 : (fixedCount X P m : ℝ) * w m * (n.choose m₀ : ℝ)
          ≤ (n.choose m : ℝ) * w m * (n.choose m₀ : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (hwnn m)) ?_
        exact Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (fixedCount X P m₀ : ℝ) * ((n.choose m : ℝ) * w m) := by
        have := hwnn m
        positivity
      linarith
    · -- at or above `m₀`: antitonicity
      rw [if_neg hmm]
      have hmm' : m₀ ≤ m := by omega
      have hanti := fixedCount_antitone_mul hP hmm' (by omega : m ≤ X.card)
      have hcast : (fixedCount X P m : ℝ) * (n.choose m₀ : ℝ)
          ≤ (fixedCount X P m₀ : ℝ) * (n.choose m : ℝ) := by
        rw [hn]; exact_mod_cast hanti
      have h1 : (fixedCount X P m : ℝ) * w m * (n.choose m₀ : ℝ)
          ≤ (fixedCount X P m₀ : ℝ) * ((n.choose m : ℝ) * w m) := by
        calc (fixedCount X P m : ℝ) * w m * (n.choose m₀ : ℝ)
            = ((fixedCount X P m : ℝ) * (n.choose m₀ : ℝ)) * w m := by ring
          _ ≤ ((fixedCount X P m₀ : ℝ) * (n.choose m : ℝ)) * w m :=
              mul_le_mul_of_nonneg_right hcast (hwnn m)
          _ = (fixedCount X P m₀ : ℝ) * ((n.choose m : ℝ) * w m) := by ring
      simp only [Nat.cast_zero, zero_mul]
      linarith
  -- sum the layers
  rw [pBiased_eq_sum_layers X p P, pBiased_eq_sum_layers X p (fun R => R.card < m₀),
    Finset.sum_mul, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum key) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum : ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℝ) * w m) = 1 := by
    rw [hn, hw]
    exact sum_layer_weights X p
  rw [hsum, mul_one]

/- **The reverse bridge with the tail discharged by Chebyshev.** For a decreasing event and
`2m₀ ≤ p·n`,

`Pr_p[P]·C(n,m₀) ≤ fixedCount X P m₀ + (4/(p·n))·C(n,m₀)`.

Dividing by `C(n,m₀)`: the `p`-biased probability is at most the fixed-size failure fraction
at `m₀`, plus `4/(p·n)` — which enlarging the ground set makes as small as desired. -/
end Sunflower
end

/-! Adapted from Sunflower.RaoSatisfying -/
section
/-
# From fixed-size coverage to the `p`-biased model

`RaoCover.rao_fixed_cover` bounds the uncovered *slices*: `< ε·C(n,m)` of the `m`-subsets miss
every member. Theorem 1.9 and the BCW note both want the `p`-biased statement — Definition 1.5,
`IsSatisfying δ ε X 𝓕` — so the two models have to be bridged.

This is the interface of formalization note **F7**, and the bridge already exists: it was built for
the ALWZ route in `Bridge`/`BridgeBack`, where the direction `p`-biased ⟸ fixed-size was found
to need a *lower tail* for `|R|`. Nothing new is required here; the existing lemmas are stated
for weighted systems (`supp X σ`), so this file supplies the plain-family versions and composes
them with the covering estimate.

The tail is `Pr[|R| < m] ≤ exp(m·log 2 − δ·n/2)` (`BridgeBack.pBiased_card_lt_le_exp`, the
Chernoff bound off the exact MGF). Keeping it as a named hypothesis rather than inlining the
arithmetic keeps the schedule chase in one place.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

namespace Rao

variable {α : Type*} [DecidableEq α]

/-! ## The plain-family versions of the bridge -/

omit [DecidableEq α] in
/- "No member of `𝓕` fits inside `R`" is a decreasing event. -/
lemma decreasing_uncovered_family (𝓕 : Finset (Finset α)) :
    Decreasing (fun R => ¬ ∃ T ∈ 𝓕, T ⊆ R) := by
  intro a b hab h hex
  obtain ⟨T, hT, hTa⟩ := hex
  exact h ⟨T, hT, hTa.trans hab⟩

/- Definition 1.5, from a bound on the uncovered probability. -/
lemma isSatisfying_of_uncovered_lt_family {X : Finset α} {𝓕 : Finset (Finset α)} {p b : ℝ}
    (h : pBiased X p (fun R => ¬ ∃ T ∈ 𝓕, T ⊆ R) < b) :
    IsSatisfying p b X 𝓕 := by
  have hsum := pBiased_add_not X p (fun R => ∃ S ∈ 𝓕, S ⊆ R)
  rw [IsSatisfying]
  linarith [hsum, h]

/- **The transfer.** A fixed-size covering bound plus a lower tail for `|R|` gives Definition
1.5. This is `Satisfying.isSatisfying_of_failCount_tail` for a plain family. -/
theorem isSatisfying_of_fixedCount_tail {X : Finset α} {𝓕 : Finset (Finset α)}
    {p b ε τ : ℝ} {m₀ : ℕ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hm₀n : m₀ ≤ X.card)
    (hfail : ((fixedCount X (fun W => ¬ ∃ T ∈ 𝓕, T ⊆ W) m₀ : ℕ) : ℝ)
      ≤ ε * ((X.card.choose m₀ : ℕ) : ℝ))
    (htail : pBiased X p (fun R => R.card < m₀) ≤ τ)
    (hb : ε + τ < b) :
    IsSatisfying p b X 𝓕 := by
  classical
  refine isSatisfying_of_uncovered_lt_family ?_
  have hCpos : (0 : ℝ) < ((X.card.choose m₀ : ℕ) : ℝ) := by
    have : 0 < X.card.choose m₀ := Nat.choose_pos hm₀n
    exact_mod_cast this
  have hbridge := pBiased_le_fixedCount_add_tail (X := X)
    (P := fun R => ¬ ∃ T ∈ 𝓕, T ⊆ R) (decreasing_uncovered_family 𝓕) hp0.le hp1 hm₀n
  have htail' := mul_le_mul_of_nonneg_right htail hCpos.le
  refine lt_of_mul_lt_mul_right ?_ hCpos.le
  calc pBiased X p (fun R => ¬ ∃ T ∈ 𝓕, T ⊆ R) * ((X.card.choose m₀ : ℕ) : ℝ)
      ≤ ((fixedCount X (fun R => ¬ ∃ T ∈ 𝓕, T ⊆ R) m₀ : ℕ) : ℝ)
          + pBiased X p (fun R => R.card < m₀) * ((X.card.choose m₀ : ℕ) : ℝ) := hbridge
    _ ≤ ε * ((X.card.choose m₀ : ℕ) : ℝ) + τ * ((X.card.choose m₀ : ℕ) : ℝ) :=
        add_le_add hfail htail'
    _ = (ε + τ) * ((X.card.choose m₀ : ℕ) : ℝ) := by ring
    _ < b * ((X.card.choose m₀ : ℕ) : ℝ) := by
        exact mul_lt_mul_of_pos_right hb hCpos

/-! ## Rao's technical estimate, `p`-biased

BCW's Theorem 3: an `R`-spread `w`-uniform family with `|𝓕| ≥ R^w` is `(δ, ε)`-satisfying. -/

/- **BCW's Theorem 3** (Rao's Lemma 4 in the `p`-biased model), with the schedule and the tail
supplied. Splitting `ε` between the two sources of failure — uncovered slices and a short `R` —
is the `2ε² ≤ ε` step of the plan, here `ε/4 + ε/2 < ε`. -/
theorem rao_isSatisfying {X : Finset α} {𝓕 : Finset (Finset α)} {v w j : ℕ} {R δ ε : ℝ}
    (hu : IsUniform w 𝓕) (hsp : IsRaoSpread R w 𝓕) (hSX : ∀ T ∈ 𝓕, T ⊆ X)
    (hFle : ((𝓕.card : ℕ) : ℝ) ≤ R ^ w + 1) (hFge : R ^ w ≤ ((𝓕.card : ℕ) : ℝ))
    (hR : 1 ≤ R) (hne𝓕 : 𝓕.Nonempty) (hw1 : 1 ≤ w)
    (hv1 : 1 ≤ v) (hwv : w ≤ v)
    (hjv : j * v + v ≤ X.card) (hw3 : 3 * w ≤ 2 * (X.card - j * v))
    (hwn : w < X.card - j * v)
    (hRv : 1 ≤ R * ((v : ℝ) / (((X.card : ℕ)) : ℝ)))
    (hκ : 45 ≤ Real.logb 2 R + Real.logb 2 ((v : ℝ) / (((X.card : ℕ)) : ℝ)))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hj : 3 * Real.log ((w : ℝ) / (ε / 4)) < (j : ℝ))
    (htail : Real.exp (((j * v : ℕ) : ℝ) * Real.log 2 - δ * ((X.card : ℕ) : ℝ) / 2) ≤ ε / 2) :
    IsSatisfying δ ε X 𝓕 := by
  refine isSatisfying_of_fixedCount_tail (m₀ := j * v) (ε := ε / 4) (τ := ε / 2)
    hδ0 hδ1 (by omega) ?_ ?_ (by linarith)
  · exact le_of_lt (rao_fixed_cover hu hsp hSX hFle hFge hR hne𝓕 hw1 hv1 hwv hjv hw3 hwn
      hRv hκ (by linarith) hj)
  · exact le_trans (pBiased_card_lt_le_exp X hδ0.le hδ1 (j * v)) htail

end Rao

end Sunflower
end

/-! Adapted from Sunflower.RaoRobust -/
section
/-
# Towards Theorem 1.9 on the Rao route

`RaoSatisfying.rao_isSatisfying` says an absolutely `R`-spread family is satisfying. To get a
*robust sunflower* out of an arbitrary large family, one first has to find a core whose link is
absolutely spread — the structured/pseudorandom dichotomy, in the absolute rather than the
normalized sense.

`Spread.exists_spread_link` does this for ALWZ's normalized `IsSpread`. Rao's condition is
absolute (`RaoSpread`), so the extraction is different: take a core `Z` of **maximum size**
among those whose link is still large in absolute terms. Maximality is then exactly absolute
spreadness of that link — every proper extension has a link that fell below the threshold,
which is the bound `IsRaoSpread` asks for.

The boundary case is the one ALWZ handle with a parenthetical ("we cannot have `|K| = w`, as
otherwise `|F_K| = 1 < κ^{−w}|F|`): an extension reaching width `w` has a link of size at most
one, and `R^0 = 1`, so it is covered without appealing to maximality at all.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

namespace Rao

variable {α : Type*} [DecidableEq α]

/- The link of a link is the link at the union: `(𝓕_Z)_Y = 𝓕_{Z ∪ Y}`. -/
/- A link at a core meeting `Z` is empty: members of `𝓕_Z` avoid `Z`. -/
/- **The absolute-spread dichotomy.** A family with at least `R^w` members has a core `Z` of
size `< w` whose link is still large — at least `R^{w−|Z|}` — and is absolutely `R`-spread at
width `w − |Z|`.
Take `Z` of maximum size among the cores whose link is large. Every extension `Z ∪ Y` either
reaches width `w`, where the link has size at most one, or fails the largeness test by
maximality; both give the bound `IsRaoSpread` wants. -/
/-! ## From a satisfying link to a robust sunflower
The last two steps of the route. Both pieces already exist — `isSpread_of_isRaoSpread` turns
Rao's absolute condition into ALWZ's normalized one, and
`isRobustSunflower_above_spread_core` is the assembly — so what remains is to check the side
conditions the extraction supplies: the link is nonempty (its size is at least `R^{w−|Z|} ≥ 1`)
and `Z` itself is not a member (it is too small, by `|Z| < w` and uniformity). -/
/- The extracted link is nonempty. -/
/- A core smaller than the uniform width is not itself a member. -/
/- **The assembly.** Given the core extracted by `exists_rao_spread_link` and the satisfying
property of its link, the members above the core form an `(a,b)`-robust sunflower. -/
  -- the link is `(w − |Z|)`-uniform
/- **Theorem 1.9 on the Rao route, modulo the schedule.** A large enough `w`-uniform family
contains an `(a,b)`-robust sunflower, provided the extracted link is satisfying.
Supplying that last hypothesis is the constant chase: it is `rao_isSatisfying` at `δ = a`,
`ε = b`, applied to the link, with the schedule `(v, j)` chosen so that
`κ₀ = (C/a)·lg(w/b)` clears its conditions. -/
/-! ## Trimming the family to size
`rao_isSatisfying` wants `|𝓕| ≤ R^w` as well as `R^w ≤ |𝓕|` — the family must be *at* the
threshold, not merely above it. That is Rao's `ℓ = ⌈r^k⌉`.
He gets there with "removing sets from the sequence can only increase the expectation". The
plan flags that sentence as one not to rely on: after the uniform law of `S` changes, deleting
sets is not a pointwise monotonicity statement. The sound route is to pass to a subfamily of
the required size, apply the covering theorem there, and come back by monotonicity of the
covering *event* — which is `IsSatisfying.mono`, and is genuinely monotone.
Trimming lands at `⌈R^w⌉`, so the upper bound comes back as `R^w + 1` rather than `R^w`. -/
omit [DecidableEq α] in
/- A subfamily at the threshold: `R^{w} ≤ |𝓗'| ≤ R^{w} + 1`, inheriting uniformity and
absolute spreadness. -/
theorem exists_trimmed_subfamily {𝓗 : Finset (Finset α)} {w' : ℕ} {R : ℝ}
    (hR : 1 ≤ R) (hcard : R ^ w' ≤ (((𝓗.card : ℕ)) : ℝ)) :
    ∃ 𝓗' ⊆ 𝓗, R ^ w' ≤ (((𝓗'.card : ℕ)) : ℝ)
      ∧ (((𝓗'.card : ℕ)) : ℝ) ≤ R ^ w' + 1 := by
  classical
  have hR0 : (0 : ℝ) ≤ R ^ w' := by positivity
  have hceil : ⌈R ^ w'⌉₊ ≤ 𝓗.card := Nat.ceil_le.mpr hcard
  obtain ⟨𝓗', hsub, hcard'⟩ := Finset.exists_subset_card_eq hceil
  refine ⟨𝓗', hsub, ?_, ?_⟩
  · rw [hcard']
    exact Nat.le_ceil _
  · rw [hcard']
    exact le_of_lt (Nat.ceil_lt_add_one hR0)

omit [DecidableEq α] in
/- Coverage is monotone in the family, so satisfying a subfamily is enough. This is the step
Rao's "removing sets can only increase the expectation" is doing, in the form where it is
actually true. -/
theorem isSatisfying_of_subset {X : Finset α} {𝓗' 𝓗 : Finset (Finset α)} {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hsub : 𝓗' ⊆ 𝓗) (h : IsSatisfying a b X 𝓗') :
    IsSatisfying a b X 𝓗 :=
  h.mono ha0 ha1 hsub

omit [DecidableEq α] in
/- **The reduction to a trimmed family.** To show a link is satisfying it suffices to show it
for a subfamily at the threshold — which is the shape `rao_isSatisfying` consumes, once its
`|𝓕| ≤ R^w` is relaxed to `≤ R^w + 1`. -/
theorem isSatisfying_of_trimmed {X : Finset α} {𝓗 : Finset (Finset α)} {w' : ℕ} {R a b : ℝ}
    (hR : 1 ≤ R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hcard : R ^ w' ≤ (((𝓗.card : ℕ)) : ℝ))
    (hsat : ∀ 𝓗' ⊆ 𝓗, R ^ w' ≤ (((𝓗'.card : ℕ)) : ℝ) →
      (((𝓗'.card : ℕ)) : ℝ) ≤ R ^ w' + 1 → IsSatisfying a b X 𝓗') :
    IsSatisfying a b X 𝓗 := by
  obtain ⟨𝓗', hsub, hge, hle⟩ := exists_trimmed_subfamily hR hcard
  exact isSatisfying_of_subset ha0 ha1 hsub (hsat 𝓗' hsub hge hle)

end Rao

end Sunflower
end

/-! Adapted from Sunflower.Lg -/
section
/-
# The base-1.9 logarithm of ALWZ

The `lg` convention (arXiv v3) and its basic estimates, split out of `ALWZ.lean`
so that the spread-lemma assembly can use them. See `Sunflower.ALWZ` for why the
base is `1.9`.
-/

namespace Sunflower

/- The logarithm used throughout ALWZ, base `1.9`. The unusual base is not an aesthetic
choice: it is exactly what makes `log log w > 0` at `w = 2`. See the module docstring. -/
noncomputable def lg (x : ℝ) : ℝ := Real.logb 1.9 x

/- `lg 2 > 1`: the point of the base-1.9 convention. -/
/- Under the base-1.9 convention, `log log 2 > 0`, as required at `w = 2`. -/
/- Under the base-2 reading, `log log 2 = 0`. See the formalization notes for the resulting
boundary issue in the pre-v3 statement. -/
/- `lg` is monotone (the base `1.9` exceeds `1`). -/
/- For `2 ≤ x`, `lg x > 1`. -/
/- For `2 ≤ x`, `lg (lg x) ≥ lg (lg 2)`. -/
/- For `2 ≤ x`, `lg (lg x) > 0` — the positivity supplied by the base-1.9 convention. -/
end Sunflower
end

/-! Adapted from Sunflower.RaoSchedule -/
section
/-
# The schedule, in closed form — Theorem 1.9 on the Rao route

`RaoSatisfying.rao_isSatisfying` takes the slice schedule `(v, j)` as parameters, with eight
side conditions. This file chooses them:

  `v = ⌈2⁴⁵·n/R⌉,   j = ⌈3·log(4w/ε)⌉ + 1`,

and shows one condition on `R` discharges everything:

  `2⁵⁵ · δ⁻¹ · (log(w/ε) + 1) ≤ R`.

The two facts doing the work are Rao's ground-set bound `w·R ≤ n` (`RaoSpread.card_ground_ge`),
which makes `v ≥ w` and keeps the sampled fraction `jv/n` below `δ/32`, and the `2/3`-round
count `j > 3·log(4w/ε)`. Every inequality closes with large slack, which is what lets a single
power of two absorb all the ceilings.

The endpoint is the improved ALWZ Theorem 1.9: `exists_isRobustSunflower_rao`, with

  `κ₀ = raoKappa 2⁶⁰ a b w = (2⁶⁰/a) · lg(w/b)`,

which is `O(lg w)` for fixed `a, b` — against `O(lg w · lg lg w)` for the formalized ALWZ
`exists_isRobustSunflower_pad`. The dichotomy (`exists_rao_spread_link`), the trimming
reduction (`isSatisfying_of_trimmed`), and the final assembly all live in `RaoRobust`; here
they are fed the schedule.

Rao's technical range is `δ, ε ≤ 1/2`, but nothing in the formalized chase needs it: the
`ε/4 + ε/2 < ε` split is internal to `rao_isSatisfying`, and the chase below only uses
`ε ≤ 1 ≤ w`. So Theorem 1.9 is exported directly at ALWZ's full range `0 < a, b ≤ 1`, with no
`min(a, 1/2)` wrapper.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

namespace Rao

variable {α : Type*} [DecidableEq α]

/-! ## The schedule chase -/

/- **BCW's Theorem 3, schedule in closed form.** An absolutely `R`-spread `w`-uniform family
at the trimmed threshold `R^w ≤ |𝓗| ≤ R^w + 1` is `(δ, ε)`-satisfying as soon as

  `2⁵⁵ · δ⁻¹ · (log(w/ε) + 1) ≤ R`. -/
private theorem bound_schedule_tail {j v N w : ℕ} {δ ε L : ℝ}
    (hstrong : ((j : ℝ) + 1) * (v : ℝ) ≤ δ * (N : ℝ) / 32)
    (hε0 : 0 < ε) (hw : (1 : ℝ) ≤ w) (hL : L = Real.log ((w : ℝ)/ε))
    (hL0 : 0 ≤ L) (hLn : L + 1 ≤ δ * (N : ℝ) / 4) :
    Real.exp (((j * v : ℕ) : ℝ) * Real.log 2 - δ * (N : ℝ) / 2) ≤ ε / 2 := by
  have hlog : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hjv : ((j * v : ℕ) : ℝ) * Real.log 2 ≤ δ * (N : ℝ) / 32 := by
    calc
      _ ≤ ((j * v : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ ≤ ((j : ℝ) + 1) * (v : ℝ) := by
        rw [Nat.cast_mul, mul_one, add_mul, one_mul]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ ≤ _ := hstrong
  have hpos : 0 < (w : ℝ) / ε := div_pos (lt_of_lt_of_le zero_lt_one hw) hε0
  have hq : (2 : ℝ) / ε ≤ 2 * ((w : ℝ) / ε) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hw]) hε0.le
  have hlogq := Real.log_le_log (div_pos (by norm_num) hε0) hq
  rw [Real.log_mul (by norm_num) hpos.ne', ← hL] at hlogq
  calc
    _ ≤ Real.exp (-Real.log (2 / ε)) := Real.exp_le_exp.mpr (by
      linarith only [hjv, hlogq, hlog, hLn, hL0])
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

theorem rao_isSatisfying_of_kappa {X : Finset α} {𝓗 : Finset (Finset α)} {w : ℕ} {R δ ε : ℝ}
    (hu : IsUniform w 𝓗) (hsp : IsRaoSpread R w 𝓗) (hSX : ∀ T ∈ 𝓗, T ⊆ X)
    (hFge : R ^ w ≤ ((𝓗.card : ℕ) : ℝ)) (hFle : ((𝓗.card : ℕ) : ℝ) ≤ R ^ w + 1)
    (hne : 𝓗.Nonempty) (hw1 : 1 ≤ w)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hR : 2 ^ 55 * δ⁻¹ * (Real.log ((w : ℝ) / ε) + 1) ≤ R) :
    IsSatisfying δ ε X 𝓗 := by
  classical
  have hw1R : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  -- `L = log(w/ε) ≥ 0`, since `w/ε ≥ 1`
  have hwε1 : (1 : ℝ) ≤ (w : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith [hw1R, hε1]
  set L : ℝ := Real.log ((w : ℝ) / ε) with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg hwε1
  -- clear the `δ⁻¹`: `2⁵⁵(L+1) ≤ δR`
  have hRδ : (2 : ℝ) ^ 55 * (L + 1) ≤ δ * R := by
    calc (2 : ℝ) ^ 55 * (L + 1) = δ * (2 ^ 55 * δ⁻¹ * (L + 1)) := by
          rw [show δ * (2 ^ 55 * δ⁻¹ * (L + 1)) = (δ * δ⁻¹) * (2 ^ 55 * (L + 1)) from by ring,
            mul_inv_cancel₀ (ne_of_gt hδ0), one_mul]
      _ ≤ δ * R := mul_le_mul_of_nonneg_left hR hδ0.le
  have hδR0 : (0 : ℝ) < δ * R := lt_of_lt_of_le (by nlinarith [hL0]) hRδ
  have hR0 : (0 : ℝ) < R := by nlinarith [hδR0, hδ0]
  have hδRle : δ * R ≤ R := by nlinarith [hδ1, hR0]
  have hR2 : (2 : ℝ) ^ 55 ≤ R := by nlinarith [hRδ, hL0, hδRle]
  have hR1 : (1 : ℝ) ≤ R := by nlinarith [hR2]
  -- Rao's ground-set bound, and its consequences
  have hn_ge : (w : ℝ) * R ≤ (X.card : ℝ) := card_ground_ge hR1 hw1 hu hSX hsp hFge
  have hn0R : (0 : ℝ) < (X.card : ℝ) := by nlinarith [hn_ge, hw1R, hR1]
  have hnR : R ≤ (X.card : ℝ) := by nlinarith [hn_ge, hw1R, hR0]
  -- the schedule
  set jr : ℝ := 3 * Real.log ((w : ℝ) / (ε / 4)) with hjrdef
  set j : ℕ := ⌈jr⌉₊ + 1 with hjdef
  set v : ℕ := ⌈(2 : ℝ) ^ 45 * (X.card : ℝ) / R⌉₊ with hvdef
  -- bounds on `jr` and `j`
  have hwε4 : (w : ℝ) / (ε / 4) = 4 * ((w : ℝ) / ε) := by
    rw [div_div_eq_mul_div]
    ring
  have hjr_pos : 0 < jr := by
    rw [hjrdef, hwε4]
    have h4 : (1 : ℝ) < 4 * ((w : ℝ) / ε) := by nlinarith [hwε1]
    nlinarith [Real.log_pos h4]
  have hjr_le : jr ≤ 3 * L + 9 / 2 := by
    rw [hjrdef, hwε4, Real.log_mul (by norm_num) (by positivity), ← hLdef]
    have hlog4 : Real.log 4 ≤ 3 / 2 := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h4, Real.log_mul (by norm_num) (by norm_num)]
      nlinarith [Real.log_two_lt_d9]
    linarith
  have hj_gt : jr < (j : ℝ) := by
    rw [hjdef]
    push_cast
    linarith [Nat.le_ceil jr]
  have hj_ub : (j : ℝ) ≤ jr + 2 := by
    rw [hjdef]
    push_cast
    linarith [Nat.ceil_lt_add_one hjr_pos.le]
  have hj1R : (j : ℝ) + 1 ≤ 9 * (L + 1) := by linarith [hj_ub, hjr_le, hL0]
  -- bounds on `v`
  have hv_lb : (2 : ℝ) ^ 45 * (X.card : ℝ) / R ≤ (v : ℝ) := Nat.le_ceil _
  have hv_ub : (v : ℝ) ≤ (2 : ℝ) ^ 45 * (X.card : ℝ) / R + 1 := by
    rw [hvdef]
    exact (Nat.ceil_lt_add_one (div_nonneg (by positivity) hR0.le)).le
  have hv1 : 1 ≤ v :=
    Nat.ceil_pos.mpr (div_pos (mul_pos (by positivity) hn0R) hR0)
  have hv0R : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
  have hwv_r : (w : ℝ) ≤ (v : ℝ) := by
    have h3 : (w : ℝ) ≤ (2 : ℝ) ^ 45 * (X.card : ℝ) / R := by
      rw [le_div_iff₀ hR0]
      nlinarith [hn_ge, hn0R.le]
    linarith [hv_lb]
  have hwv : w ≤ v := by exact_mod_cast hwv_r
  have hδn : δ * R ≤ δ * (X.card : ℝ) := by nlinarith [hnR, hδ0]
  -- the sampled fraction stays below `δ/32`
  have hstrong : ((j : ℝ) + 1) * (v : ℝ) ≤ δ * (X.card : ℝ) / 32 := by
    have hvR : (v : ℝ) * R ≤ (2 : ℝ) ^ 45 * (X.card : ℝ) + R := by
      have h2 : (v : ℝ) * R ≤ ((2 : ℝ) ^ 45 * (X.card : ℝ) / R + 1) * R :=
        mul_le_mul_of_nonneg_right hv_ub hR0.le
      calc (v : ℝ) * R ≤ ((2 : ℝ) ^ 45 * (X.card : ℝ) / R + 1) * R := h2
        _ = (2 : ℝ) ^ 45 * (X.card : ℝ) + R := by
            rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hR0)]
    have hA55 : ((j : ℝ) + 1) * 2 ^ 55 ≤ 9 * (δ * R) := by nlinarith [hj1R, hRδ]
    have hA55' : ((j : ℝ) + 1) * 2 ^ 55 ≤ 9 * (δ * (X.card : ℝ)) := by linarith
    have hA0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have h5 : ((j : ℝ) + 1) * ((v : ℝ) * R)
        ≤ ((j : ℝ) + 1) * ((2 : ℝ) ^ 45 * (X.card : ℝ) + R) :=
      mul_le_mul_of_nonneg_left hvR hA0
    have hint1 : ((j : ℝ) + 1) * 2 ^ 55 * (X.card : ℝ) ≤ 9 * (δ * R) * (X.card : ℝ) :=
      mul_le_mul_of_nonneg_right hA55 hn0R.le
    have hint2 : ((j : ℝ) + 1) * 2 ^ 55 * R ≤ 9 * (δ * (X.card : ℝ)) * R :=
      mul_le_mul_of_nonneg_right hA55' hR0.le
    have h6 : ((j : ℝ) + 1) * (v : ℝ) * R ≤ (δ * (X.card : ℝ) / 32) * R := by
      nlinarith [h5, hint1, hint2]
    exact le_of_mul_le_mul_right h6 hR0
  have hkey : ((j : ℝ) + 1) * (v : ℝ) ≤ (X.card : ℝ) / 2 := by
    nlinarith [hstrong, hδ1, hn0R]
  -- the natural-number side conditions
  have hjv : j * v + v ≤ X.card := by
    have hc : ((j * v + v : ℕ) : ℝ) = ((j : ℝ) + 1) * (v : ℝ) := by push_cast; ring
    have h : ((j * v + v : ℕ) : ℝ) ≤ ((X.card : ℕ) : ℝ) := by
      rw [hc]
      linarith [hkey, hn0R]
    exact_mod_cast h
  have hjvn : j * v ≤ X.card := le_trans (Nat.le_add_right _ _) hjv
  have hsub_cast : ((X.card - j * v : ℕ) : ℝ) = (X.card : ℝ) - (j : ℝ) * (v : ℝ) := by
    rw [Nat.cast_sub hjvn]
    push_cast
    ring
  have hjv_half : (j : ℝ) * (v : ℝ) ≤ (X.card : ℝ) / 2 := by
    nlinarith [hkey, hv0R.le]
  have hw255 : (w : ℝ) * 2 ^ 55 ≤ (X.card : ℝ) := by
    nlinarith [hn_ge, mul_nonneg (sub_nonneg.mpr hR2) (by positivity : (0 : ℝ) ≤ (w : ℝ))]
  have hwn : w < X.card - j * v := by
    have hr : (w : ℝ) < ((X.card - j * v : ℕ) : ℝ) := by
      rw [hsub_cast]
      linarith [hw255, hw1R, hjv_half]
    exact_mod_cast hr
  have hw3 : 3 * w ≤ 2 * (X.card - j * v) := by
    have hr : ((3 * w : ℕ) : ℝ) ≤ ((2 * (X.card - j * v) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, hsub_cast]
      push_cast
      linarith [hw255, hw1R, hjv_half]
    exact_mod_cast hr
  -- the `κ` condition
  have hprod : (2 : ℝ) ^ (45 : ℕ) ≤ R * ((v : ℝ) / (X.card : ℝ)) := by
    have h1 : (2 : ℝ) ^ 45 * (X.card : ℝ) ≤ (v : ℝ) * R := by
      have := hv_lb
      rwa [div_le_iff₀ hR0] at this
    rw [← mul_div_assoc, le_div_iff₀ hn0R]
    linarith [h1]
  have hRv : 1 ≤ R * ((v : ℝ) / (X.card : ℝ)) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (45 : ℕ) := by norm_num
    linarith [hprod]
  have hκ : 45 ≤ Real.logb 2 R + Real.logb 2 ((v : ℝ) / (X.card : ℝ)) := by
    have h45 : Real.logb 2 ((2 : ℝ) ^ (45 : ℕ)) = 45 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity) hprod
    rw [h45] at hmono
    rwa [Real.logb_mul (ne_of_gt hR0) (by positivity)] at hmono
  -- the round count
  have hj : 3 * Real.log ((w : ℝ) / (ε / 4)) < (j : ℝ) := hj_gt
  -- the tail
  have htail := bound_schedule_tail hstrong hε0 hw1R hLdef hL0
    (by linarith only [hRδ, hδn, hL0])
  exact rao_isSatisfying hu hsp hSX hFle hFge hR1 hne hw1 hv1 hwv hjv hw3 hwn hRv hκ
    hδ0 hδ1 hε0 hj htail

/- **The untrimmed form.** The trimming reduction composed with the schedule: a family with
`R^w ≤ |𝓕|` and no upper bound is `(δ, ε)`-satisfying under the same condition on `R`. This
is the interface everything downstream consumes — BCW's Theorem 3, both disjointness lemmas,
and the robust-sunflower assembly. -/
theorem isSatisfying_of_raoSpread {X : Finset α} {𝓕 : Finset (Finset α)} {w : ℕ} {R δ ε : ℝ}
    (hw : 1 ≤ w) (hu : IsUniform w 𝓕) (hsp : IsRaoSpread R w 𝓕) (hSX : ∀ T ∈ 𝓕, T ⊆ X)
    (hcard : R ^ w ≤ ((𝓕.card : ℕ) : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hR : 2 ^ 55 * δ⁻¹ * (Real.log ((w : ℝ) / ε) + 1) ≤ R) :
    IsSatisfying δ ε X 𝓕 := by
  have hw1R : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hδinv1 : (1 : ℝ) ≤ δ⁻¹ := by
    nlinarith [mul_inv_cancel₀ (ne_of_gt hδ0), inv_pos.mpr hδ0, hδ1]
  have hwε1 : (1 : ℝ) ≤ (w : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith [hw1R, hε1]
  have hL0 : 0 ≤ Real.log ((w : ℝ) / ε) := Real.log_nonneg hwε1
  have hR1 : (1 : ℝ) ≤ R := by
    nlinarith [hR, hδinv1, hL0,
      mul_nonneg (le_trans zero_le_one hδinv1) hL0]
  refine isSatisfying_of_trimmed hR1 hδ0.le hδ1 hcard ?_
  intro 𝓗 hsub hge hle
  have hne : 𝓗.Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (1 : ℝ) ≤ R ^ w := one_le_pow₀ hR1
    have h2 : (0 : ℝ) < ((𝓗.card : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans h1 hge)
    exact_mod_cast h2
  exact rao_isSatisfying_of_kappa (fun _ hS => hu (hsub hS)) (hsp.subset hsub)
    (fun T hT => hSX T (hsub hT)) hge hle hne hw hδ0 hδ1 hε0 hε1 hR

end Rao

variable {α : Type*} [DecidableEq α]

/-! ## Theorem 1.9, improved -/

/- The Rao-route threshold: `κ₀ = (C/a)·lg(w/b)`. For fixed `a, b` this is `O(lg w)`,
against the `O(lg w · lg lg w)` of `kappaZeroPad`. -/
/- **ALWZ Theorem 1.9 with Rao's threshold.** For `w ≥ 2` and `0 < a, b ≤ 1`, every
`w`-uniform family of size at least `((2⁶⁰/a)·lg(w/b))^w` contains an `(a, b)`-robust
sunflower.

The pipeline: the absolute-spread dichotomy extracts a core `Z` whose link is large and
absolutely spread (`exists_rao_spread_link`); trimming reduces the link to the threshold
`R^{w'} ≤ |𝓗| ≤ R^{w'} + 1` (`isSatisfying_of_trimmed`); the coding argument makes the
trimmed link `(a, b)`-satisfying (`rao_isSatisfying_of_kappa`, using
`lg((w−|Z|)/b) ≤ lg(w/b)`); and the members above `Z` assemble into the robust sunflower
(`isRobustSunflower_of_link_satisfying`). -/
  -- `w/b ≥ 2`, so `lg(w/b) > 1`, so `κ₀ > 1`
  -- the link data, restricted to the trimmed subfamily
  -- the constant chase: `2⁵⁵·a⁻¹·(log(w'/b) + 1) ≤ (2⁶⁰/a)·lg(w/b)`
end Sunflower
end

/-! Adapted from Sunflower.SunflowerNote -/
section
/-
# The Bell–Chueluecha–Warnke improvement: `2r` colours

ALWZ's Lemma 1.6 (`Robust.exists_pairwiseDisjoint_of_isSatisfying`) colours the ground set
with `r` colours and needs **every** class to swallow a member — hence the failure budget
`b = 1/r`, which is what puts the `log r` into the final bound.

The note's observation: colour with `q = 2r` colours instead and ask only that **at least
`r` of the `q`** classes succeed. Linearity of expectation replaces the union bound: each
class succeeds with probability more than `1 − b`, so the expected number of successful
classes exceeds `q(1 − b)`, and some colouring realises at least `⌈q(1−b)⌉ ≥ r` successes.
Now `b = 1/2` suffices, the `log r` disappears, and the sunflower bound drops to
`(C r log w)^w`.

`exists_pairwiseDisjoint_of_many_colours` is that argument for any `(q, r, b)` with
`r ≤ q(1 − b)`; it double-counts successful `(colouring, colour)` pairs through
`card_colourings_eq_pBiased`, exactly as Lemma 1.6 did, and swaps the union bound for the
average. `exists_pairwiseDisjoint_of_raoSpread` is the note's specialization
`q = 2r, δ = 1/(2r), b = 1/2`, fed by the Rao-route satisfying theorem: an absolutely
`R`-spread `w`-uniform family with `R ≥ 2⁵⁶·r·(log(2w) + 1)` and at least `R^w` members
contains `r` pairwise disjoint members.

The closing section exports the note's statements source-shaped: `bcw_theorem3` is
Theorem 3 verbatim (existential absolute `B`, `k ≥ 2`, `0 < δ, ε ≤ 1/2`, natural log, and
only the lower bound `|𝓕| ≥ r^k` — the trimming is composed in); `bcw_disjoint` is the
generalized corollary giving `⌊δ⁻¹⌋(1 − ε)` disjoint sets; and `rao_disjoint_original`
preserves Rao's own `δ = ε = 1/r` union-bound route (ALWZ Lemma 1.6) independently of the
`2r`-colour improvement. Lemma 4, the matching lower bound, is `Sunflower.BCWLower`.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

variable {α : Type*} [DecidableEq α]

/- **The `q`-colour extraction.** If `𝓕` is `(1/q, b)`-satisfying on `X` and
`r ≤ q(1 − b)`, then `𝓕` contains `r` pairwise disjoint members: colour `X` with `q`
colours; by linearity of expectation some colouring has at least `r` successful classes,
and members inside distinct classes are disjoint. ALWZ's Lemma 1.6 is the case `q = r`,
`b = 1/r`, where "at least `r` of `r`" degenerates to the union bound. -/
theorem exists_pairwiseDisjoint_of_many_colours {q r : ℕ} (hq : 0 < q) {X : Finset α}
    {𝓕 : Finset (Finset α)} {b : ℝ} (hemp : ∅ ∉ 𝓕)
    (h : IsSatisfying (1 / (q : ℝ)) b X 𝓕) (hrate : (r : ℝ) ≤ (q : ℝ) * (1 - b)) :
    ∃ 𝒟 ⊆ 𝓕, 𝒟.card = r ∧ (𝒟 : Set (Finset α)).PairwiseDisjoint id := by
  classical
  have hpow : (0 : ℝ) < (q : ℝ) ^ X.card := by
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    positivity
  -- each colour class succeeds on more than a `(1−b)`-fraction of the colourings
  have hsucc : ∀ i : Fin q,
      (q : ℝ) ^ X.card * (1 - b)
        < (((Finset.univ : Finset ({x // x ∈ X} → Fin q)).filter
            (fun c => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card : ℝ) := by
    intro i
    rw [card_colourings_eq_pBiased hq X i (fun R => ∃ S ∈ 𝓕, S ⊆ R)]
    exact mul_lt_mul_of_pos_left h hpow
  -- double count successful `(colouring, colour)` pairs
  have hswap : ∑ c : {x // x ∈ X} → Fin q,
        ((Finset.univ : Finset (Fin q)).filter
          (fun i => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card
      = ∑ i : Fin q, (((Finset.univ : Finset ({x // x ∈ X} → Fin q)).filter
          (fun c => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  -- linearity of expectation: some colouring has at least `r` successful classes
  have hexists : ∃ c : {x // x ∈ X} → Fin q,
      r ≤ ((Finset.univ : Finset (Fin q)).filter
        (fun i => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card := by
    by_contra hcon
    push Not at hcon
    have hcardu : ((Finset.univ : Finset ({x // x ∈ X} → Fin q)).card : ℝ)
        = (q : ℝ) ^ X.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      push_cast
      ring
    -- upper bound: every colouring contributes at most `r − 1`
    have hub : ∑ c : {x // x ∈ X} → Fin q,
        (((Finset.univ : Finset (Fin q)).filter
          (fun i => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card : ℝ)
        ≤ (q : ℝ) ^ X.card * ((r : ℝ) - 1) := by
      calc ∑ c : {x // x ∈ X} → Fin q,
            (((Finset.univ : Finset (Fin q)).filter
              (fun i => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card : ℝ)
          ≤ ∑ _c : {x // x ∈ X} → Fin q, ((r : ℝ) - 1) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hlt := hcon c
            have h1 : (((Finset.univ : Finset (Fin q)).filter
                (fun i => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card : ℝ) + 1 ≤ (r : ℝ) := by
              exact_mod_cast hlt
            linarith
        _ = ((Finset.univ : Finset ({x // x ∈ X} → Fin q)).card : ℝ) * ((r : ℝ) - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (q : ℝ) ^ X.card * ((r : ℝ) - 1) := by rw [hcardu]
    -- lower bound: the column sums each exceed `q^n(1−b)`
    have hlb : (q : ℝ) ^ X.card * ((q : ℝ) * (1 - b))
        < ∑ i : Fin q, (((Finset.univ : Finset ({x // x ∈ X} → Fin q)).filter
            (fun c => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card : ℝ) := by
      have hsum := Finset.sum_lt_sum_of_nonempty
        (s := (Finset.univ : Finset (Fin q))) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
        (f := fun _ : Fin q => (q : ℝ) ^ X.card * (1 - b))
        (g := fun i : Fin q => (((Finset.univ : Finset ({x // x ∈ X} → Fin q)).filter
            (fun c => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card : ℝ))
        (fun i _ => hsucc i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      calc (q : ℝ) ^ X.card * ((q : ℝ) * (1 - b))
          = (q : ℝ) * ((q : ℝ) ^ X.card * (1 - b)) := by ring
        _ < _ := hsum
    -- combine through the swap
    have hswapR : ∑ c : {x // x ∈ X} → Fin q,
          (((Finset.univ : Finset (Fin q)).filter
            (fun i => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card : ℝ)
        = ∑ i : Fin q, (((Finset.univ : Finset ({x // x ∈ X} → Fin q)).filter
            (fun c => ∃ S ∈ 𝓕, S ⊆ colourClass X c i)).card : ℝ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hswap
    have hrq : (q : ℝ) ^ X.card * (r : ℝ) ≤ (q : ℝ) ^ X.card * ((q : ℝ) * (1 - b)) :=
      mul_le_mul_of_nonneg_left hrate hpow.le
    rw [← hswapR] at hlb
    linarith [hub, hlb, hrq, hpow]
  -- select `r` successful classes and one member inside each
  obtain ⟨c, hc⟩ := hexists
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hc
  have hIsucc : ∀ i ∈ I, ∃ S ∈ 𝓕, S ⊆ colourClass X c i := fun i hi =>
    (Finset.mem_filter.mp (hIsub hi)).2
  choose S hS hSsub using hIsucc
  have hSne : ∀ i (hi : i ∈ I), S i hi ≠ ∅ := fun i hi h0 => hemp (h0 ▸ hS i hi)
  have hdisj : ∀ i (hi : i ∈ I) j (hj : j ∈ I), i ≠ j → Disjoint (S i hi) (S j hj) :=
    fun i hi j hj hij => (colourClass_disjoint hij).mono (hSsub i hi) (hSsub j hj)
  have hinj : ∀ i (hi : i ∈ I) j (hj : j ∈ I), S i hi = S j hj → i = j := by
    intro i hi j hj heq
    by_contra hne
    have hd := hdisj i hi j hj hne
    rw [heq] at hd
    exact hSne j hj (Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      Finset.disjoint_left.mp hd hx hx)
  have hinj' : Function.Injective (fun i : {i // i ∈ I} => S i.1 i.2) := by
    intro i j heq
    exact Subtype.ext (hinj i.1 i.2 j.1 j.2 heq)
  refine ⟨I.attach.image (fun i => S i.1 i.2), ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hT
    exact hS i.1 i.2
  · rw [Finset.card_image_of_injective _ hinj', Finset.card_attach, hIcard]
  · intro T hT U hU hTU
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hT)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
    refine hdisj i.1 i.2 j.1 j.2 fun hij => hTU ?_
    have hij' : i = j := Subtype.ext hij
    rw [hij']

open Rao in
/- **The note's disjointness lemma.** An absolutely `R`-spread `w`-uniform family with at
least `R^w` members contains `r` pairwise disjoint members once

  `R ≥ 2⁵⁶ · r · (log(2w) + 1)`.

This is Rao's spread-to-disjoint estimate with the `2r`-colour improvement: trimming reduces
to the threshold, `rao_isSatisfying_of_kappa` at `δ = 1/(2r), ε = 1/2` makes the family
satisfying, and `exists_pairwiseDisjoint_of_many_colours` at `q = 2r, b = 1/2` extracts the
disjoint members — the rate condition `r ≤ 2r·(1 − 1/2)` holding with equality. -/
theorem exists_pairwiseDisjoint_of_raoSpread {w r : ℕ} {R : ℝ} {X : Finset α}
    {𝓕 : Finset (Finset α)} (hr : 1 ≤ r) (hw : 1 ≤ w) (hu : IsUniform w 𝓕)
    (hsp : IsRaoSpread R w 𝓕) (hSX : ∀ S ∈ 𝓕, S ⊆ X)
    (hcard : R ^ w ≤ ((𝓕.card : ℕ) : ℝ))
    (hR : 2 ^ 56 * (r : ℝ) * (Real.log (2 * (w : ℝ)) + 1) ≤ R) :
    ∃ 𝒟 ⊆ 𝓕, 𝒟.card = r ∧ (𝒟 : Set (Finset α)).PairwiseDisjoint id := by
  classical
  have hq : 0 < 2 * r := by omega
  have hq0 : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by exact_mod_cast hq
  -- the family is `(1/(2r), 1/2)`-satisfying, via trimming and the schedule
  have hsat : IsSatisfying (1 / ((2 * r : ℕ) : ℝ)) (1 / 2) X 𝓕 := by
    refine isSatisfying_of_raoSpread hw hu hsp hSX hcard
      (one_div_pos.mpr hq0) ?_ (by norm_num) (by norm_num) ?_
    · rw [div_le_one hq0]
      exact_mod_cast hq
    · -- `2⁵⁵·(1/(2r))⁻¹·(log(w/(1/2)) + 1) = 2⁵⁶·r·(log(2w) + 1)`
      rw [one_div, inv_inv, one_div, div_inv_eq_mul, mul_comm (w : ℝ) 2]
      push_cast
      linarith [hR]
  -- extract via the `2r`-colour argument
  have hemp : ∅ ∉ 𝓕 := fun h0 => by
    have hc := hu h0
    rw [Finset.card_empty] at hc
    omega
  have hrate : (r : ℝ) ≤ ((2 * r : ℕ) : ℝ) * (1 - 1 / 2) := by
    push_cast
    linarith
  exact exists_pairwiseDisjoint_of_many_colours hq hemp hsat hrate

/-! ## The note's statements, source-shaped -/

/- **BCW Theorem 3, as stated in the note.** There is a `B ≥ 1` such that for every integer
`k ≥ 2`, reals `0 < δ, ε ≤ 1/2` and `r ≥ B·δ⁻¹·log(k/ε)`, every `r`-spread family of
`k`-element subsets of `X` with at least `r^k` members is `(δ, ε)`-satisfying. (Here
`w`, `R` play the note's `k`, `r`, and the trimming to `⌈R^w⌉` is composed in — only the
lower bound `|𝓕| ≥ R^w` remains.) The proved statement is stronger — `w ≥ 1` and
`0 < δ, ε ≤ 1` suffice, see `Rao.isSatisfying_of_raoSpread` — but this is the note's
shape. -/
  -- `log(w/ε) ≥ log 4 ≥ 1`, so `L + 1 ≤ 2L` and `2⁵⁵·δ⁻¹·(L+1) ≤ 2⁵⁶·δ⁻¹·L ≤ R`
/- Existential form of `bcw_theorem3_explicit`. -/
/- **Rao's spread-to-disjoint estimate, preserved as its own route.** At `δ = ε = 1/r` and
the union bound (`exists_pairwiseDisjoint_of_isSatisfying` — ALWZ Lemma 1.6, `r` colours),
an absolutely `R`-spread family with `R ≥ 2⁵⁵·r·(log(rw) + 1)` contains `r` disjoint
members. This is the `O(r·log(rw))` estimate of *Coding for Sunflowers*, independent of the
note's `2r`-colour improvement — the two routes to disjointness share only the satisfying
theorem. -/
/- **The note's generalized disjointness corollary**: Theorem 3's hypotheses at `(δ, ε)`
yield `⌊δ⁻¹⌋·(1 − ε)` pairwise disjoint members — any `r` up to that rate. The colouring uses
`q = ⌊δ⁻¹⌋` classes of density `1/q ≥ δ`, so the satisfying theorem is invoked at `1/q`
directly, where its condition on `R` is weaker than at `δ` — no monotonicity of the
`p`-biased measure in the density is needed. `δ = ε = 1/r` recovers the rate of
`rao_disjoint_original` (there via the union bound), and `δ = 1/(2r)`, `ε = 1/2` is
`exists_pairwiseDisjoint_of_raoSpread`. -/
end Sunflower
end

/-! Adapted from Sunflower.Padding -/
section
/-
# Uniformization by private dummy elements

Both `Sunflower.erdos_rado` and `Sunflower.alwz` are proved for *`w`-uniform* families —
every member has cardinality exactly `w`. ALWZ state their theorems for **`w`-set systems**:

> "We call `F` a `w`-set system if each set in `F` has size at most `w`." (§1)

and both their Lemma 1.2 (Erdős–Rado) and their Theorem 1.4 (the main theorem) carry that
hypothesis, in *every* arXiv version. Uniformity enters only in the proof — arXiv v2 changed
the *robust*-sunflower theorem (1.9) to "`w`-uniform set system" — and is bridged by one
sentence of §1, which v2 also added:

> "Any `w`-set system can be turned into a `w`-uniform system by adding `w − |S|` distinct
> dummy elements to the sets `S` of the system with `|S| < w` so that no dummy element
> appears in more than one set."

This file supplies exactly that construction, so that the paper's own "at most `w`"
statement is exported rather than assumed away. The padded universe is

  `Padded α := α ⊕ (Finset α × ℕ)`,

and `S` is padded with the `w - |S|` dummies `(S, 0), …, (S, w - |S| - 1)` — tagged by `S`
itself, hence **private to `S`**: distinct members receive disjoint dummy sets. Privacy is
what makes the reduction faithful in both directions (`pad_inter`): for `S ≠ T`,

  `pad w S ∩ pad w T = (S ∩ T).image Sum.inl`,

so intersections — and therefore sunflower cores — are transported exactly.

**Scope note.** This is the §1 *set-system* padding, and it is elementary: the family is a
`Finset (Finset α)`, so distinct members are distinct sets, and tagging each dummy by the
member it belongs to already realizes "no dummy element appears in more than one set".

It is **not** the second, superficially similar padding sentence discussed in formalization
note A3 (`docs/sunflower/SUNFLOWER_FORMALIZATION_NOTES.md`) — the one inside ALWZ's Lemma 2.10
("we may also assume that all sets in `F′` have size exactly `w`, by adding different dummy
elements … we take care to scale by a large enough factor so that a negligible amount of
weight falls on each dummy element, and so the spreadness hypothesis is preserved"). That
one pads a *weighted multiset* system and must preserve *spreadness*; it is load-bearing and its
justification is unstated. The formalization avoids it entirely by restricting to the
heaviest size class (`SpreadBottom.bottom_le`). What is padded here is only the top-level
statement, where nothing but cardinalities and intersections has to survive — and both are
preserved exactly (`card_padFamily`, `pad_inter`).
-/

open Finset

namespace Sunflower

variable {α : Type*} [DecidableEq α]

/-! ## The padded universe -/

/- The ground set used to uniformize a `w`-set system over `α`: the original points, plus
one private dummy `(S, i)` for each set `S` and index `i`. Same universe as `α`, so the
uniform theorems apply verbatim. -/
abbrev Padded (α : Type*) := α ⊕ (Finset α × ℕ)

/- The dummies assigned to `S` when padding to width `w`: the `w - |S|` points
`(S, 0), …, (S, w - |S| - 1)`. Tagging by `S` makes them private to `S`. -/
def dummies (w : ℕ) (S : Finset α) : Finset (Padded α) :=
  (range (w - S.card)).image fun i => Sum.inr (S, i)

/- `S` padded to width `w`: `S` itself, together with its private dummies. -/
def pad (w : ℕ) (S : Finset α) : Finset (Padded α) :=
  S.image Sum.inl ∪ dummies w S

/- Undo padding: keep the original points, discard the dummies. -/
def unpad (T : Finset (Padded α)) : Finset α :=
  T.biUnion (Sum.elim (fun a => {a}) fun _ => ∅)

/- A `w`-set system padded to a `w`-uniform one. -/
def padFamily (w : ℕ) (𝓕 : Finset (Finset α)) : Finset (Finset (Padded α)) :=
  𝓕.image (pad w)

/-! ## Membership -/

@[simp] lemma inr_mem_dummies {w : ℕ} {S U : Finset α} {i : ℕ} :
    (Sum.inr (U, i) : Padded α) ∈ dummies w S ↔ U = S ∧ i < w - S.card := by
  simp only [dummies, mem_image, mem_range, Sum.inr.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hi⟩; exact ⟨i, hi, rfl, rfl⟩

@[simp] lemma inl_notMem_dummies {w : ℕ} {S : Finset α} {a : α} :
    (Sum.inl a : Padded α) ∉ dummies w S := by
  simp [dummies]

@[simp] lemma inl_mem_pad {w : ℕ} {S : Finset α} {a : α} :
    (Sum.inl a : Padded α) ∈ pad w S ↔ a ∈ S := by
  simp [pad]

@[simp] lemma inr_mem_pad {w : ℕ} {S U : Finset α} {i : ℕ} :
    (Sum.inr (U, i) : Padded α) ∈ pad w S ↔ U = S ∧ i < w - S.card := by
  simp [pad]

@[simp] lemma mem_unpad {T : Finset (Padded α)} {a : α} :
    a ∈ unpad T ↔ (Sum.inl a : Padded α) ∈ T := by
  simp only [unpad, mem_biUnion]
  constructor
  · rintro ⟨x, hx, hax⟩
    cases x with
    | inl b => rw [Sum.elim_inl, mem_singleton] at hax; exact hax ▸ hx
    | inr p => simp at hax
  · exact fun h => ⟨Sum.inl a, h, by simp⟩

/-! ## Padding is a bijection onto its image, preserving size and intersections -/

lemma card_dummies (w : ℕ) (S : Finset α) : (dummies w S).card = w - S.card :=
  (card_image_of_injective _ fun _ _ h => by simpa using h).trans (card_range _)

/- Padding to width `w` makes every set of size at most `w` have size exactly `w`. -/
lemma card_pad {w : ℕ} {S : Finset α} (h : S.card ≤ w) : (pad w S).card = w := by
  have hd : Disjoint (S.image Sum.inl) (dummies w S) := by
    rw [Finset.disjoint_left]
    rintro x hx hx'
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    exact inl_notMem_dummies hx'
  rw [pad, card_union_of_disjoint hd, card_image_of_injective _ Sum.inl_injective,
    card_dummies]
  omega

@[simp] lemma unpad_pad (w : ℕ) (S : Finset α) : unpad (pad w S) = S := by
  ext a; simp

/- `unpad` commutes with intersection: it is a preimage. -/
lemma unpad_inter (T₁ T₂ : Finset (Padded α)) :
    unpad (T₁ ∩ T₂) = unpad T₁ ∩ unpad T₂ := by
  ext a; simp

lemma pad_injective (w : ℕ) : Function.Injective (pad w (α := α)) :=
  Function.LeftInverse.injective (unpad_pad w)

/- **Privacy of the dummies.** Distinct sets share no dummy, so padding transports
intersections exactly. This is what makes the reduction faithful in both directions. -/
    -- no dummy is an original point, and `(U, i)` cannot be private to both `S` and `T`
/-! ## The padded family -/
@[simp] lemma mem_padFamily {w : ℕ} {𝓕 : Finset (Finset α)} {T : Finset (Padded α)} :
    T ∈ padFamily w 𝓕 ↔ ∃ S ∈ 𝓕, pad w S = T := by
  simp [padFamily]

@[simp] lemma card_padFamily (w : ℕ) (𝓕 : Finset (Finset α)) :
    (padFamily w 𝓕).card = 𝓕.card :=
  card_image_of_injective _ (pad_injective w)

/- Padding a `w`-set system yields a `w`-uniform family. -/
lemma isUniform_padFamily {w : ℕ} {𝓕 : Finset (Finset α)} (h : IsBounded w 𝓕) :
    IsUniform w (padFamily w 𝓕) := by
  rintro T hT
  obtain ⟨S, hS, rfl⟩ := mem_padFamily.mp hT
  exact card_pad (h hS)

/- If `T` is in the padded family, `unpad T` is in the original one. -/
/- `unpad` is injective on the padded family: it inverts `pad` there. -/
/-! ## Transfer of sunflowers -/
/- **Pullback.** A sunflower in the padded family is a sunflower in the original one:
`unpad` is injective there and commutes with intersections, so the core `K` pulls back to
`unpad K`. -/
/- **Pushforward.** A sunflower in the original family is a sunflower in the padded one,
with core `K` padded by inclusion. This direction is where *privacy* of the dummies is
needed (`pad_inter`): shared dummies would inflate the intersections. -/
/- The padding reduction is **faithful**: `𝓕` contains an `r`-sunflower iff its padding
does. Together with `card_padFamily` and `isUniform_padFamily` this is the whole content of
the paper's "we may assume all sets have size exactly `w`". -/
/- **The uniform-to-bounded transfer.** Any sunflower theorem of the shape "a `w`-uniform
family whose cardinality satisfies `P` contains an `r`-sunflower" upgrades, *with no loss in
the size requirement `P`*, to the same statement for `w`-set systems: padding changes
neither the width nor the number of members. Both `erdos_rado_bounded` and `alwz_bounded`
are instances. -/
end Sunflower
end

/-! Adapted from Sunflower.RaoBCW -/
section
/-
# The sunflower theorem at `(C·r·log w)^w`

Rao's induction, with the note's `2r`-colour disjointness lemma at its base. Fix `r` and the
spread parameter `R`. For a `w`-uniform family with at least `R^w` members:

* if the family is absolutely `R`-spread, `SunflowerNote.exists_pairwiseDisjoint_of_raoSpread`
  produces `r` pairwise disjoint members — a sunflower with empty core;
* otherwise some nonempty core `Z` violates the spread condition, so its link has **more**
  than `R^{w−|Z|}` members. The link is `(w−|Z|)`-uniform of strictly smaller width, the
  `κ`-condition on `R` is monotone in the width, and a sunflower in the link reattaches `Z`.

This is the induction as Rao runs it (Coding for Sunflowers, proof of the theorem), and it is
where the *absolute* spread condition earns its keep: a violating core hands the induction a
link that is large in absolute terms, with the same `R`.

The endpoint: `rao_bcw` — every `w`-uniform family of size at least `(2⁶⁰·r·lg w)^w`
contains an `r`-sunflower — and `rao_bcw_bounded`, the same threshold for `w`-set systems via
the private-dummy padding, exactly as `alwz_bounded`. Against `alwz`'s
`(C·r³·lg w·lg lg w)^w`, this removes both the `r³` (Rao's coding argument needs no `log r`
rounds, and the note's `b = 1/2` removes the union bound's `1/r` budget) and the `lg lg w`
(the coding estimate replaces the ALWZ iteration). `rao_bcw_original` re-exports Rao's own
`(C·r·log(rw))^w` shape as a regression check.
-/

open Finset

set_option maxHeartbeats 400000

namespace Sunflower

variable {α : Type*} [DecidableEq α]

/- **Lifting a sunflower out of a link.** A sunflower in `𝓕_Z` with core `K` reattaches to
a sunflower in `𝓕` with core `K ∪ Z`: members of the link are disjoint from `Z`, so
`P ↦ P ∪ Z` is injective on it and `(P ∪ Z) ∩ (Q ∪ Z) = (P ∩ Q) ∪ Z`. -/
theorem hasSunflower_of_hasSunflower_link {𝓕 : Finset (Finset α)} {Z : Finset α} {r : ℕ}
    (h : HasSunflower r (link 𝓕 Z)) : HasSunflower r 𝓕 := by
  classical
  obtain ⟨𝒮, hsub, hcard, K, hK⟩ := h
  have hdisjZ : ∀ ⦃P⦄, P ∈ 𝒮 → Disjoint P Z := fun P hP =>
    disjoint_of_mem_link (hsub hP)
  have hcancel : ∀ ⦃P⦄, P ∈ 𝒮 → (P ∪ Z) \ Z = P := by
    intro P hP
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · intro hx
      exact ⟨Or.inl hx, fun hxZ => Finset.disjoint_left.mp (hdisjZ hP) hx hxZ⟩
  have hinj : Set.InjOn (fun P => P ∪ Z) (𝒮 : Set (Finset α)) := by
    intro A hA B hB hAB
    calc A = (A ∪ Z) \ Z := (hcancel hA).symm
      _ = (B ∪ Z) \ Z := by rw [show A ∪ Z = B ∪ Z from hAB]
      _ = B := hcancel hB
  refine ⟨𝒮.image (fun P => P ∪ Z), ?_, ?_, K ∪ Z, ?_⟩
  · intro S hS
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hS
    exact union_mem_of_mem_link (hsub hP)
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro S hS T hT hne
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hT
    have hPQ : P ≠ Q := fun hpq => hne (by rw [hpq])
    have hcore := hK hP hQ hPQ
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, ← hcore]
    tauto

/- **Rao's induction.** For fixed `r` and `R`: every `w`-uniform family with at least `R^w`
members contains an `r`-sunflower, provided `R` clears the disjointness lemma's condition at
width `w` (the condition is monotone in the width, so it clears it at every smaller width
too). Spread families give the empty-core sunflower directly; a violating core hands the
induction a strictly narrower link with the same `R`. -/
theorem hasSunflower_of_raoKappa {r : ℕ} {R : ℝ} (hr : 1 ≤ r) :
    ∀ w : ℕ, 1 ≤ w → 2 ^ 56 * (r : ℝ) * (Real.log (2 * (w : ℝ)) + 1) ≤ R →
      ∀ 𝓕 : Finset (Finset α), IsUniform w 𝓕 → R ^ w ≤ ((𝓕.card : ℕ) : ℝ) →
      HasSunflower r 𝓕 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw1 hκ 𝓕 hu hcard
    by_cases hsp : IsRaoSpread R w 𝓕
    · -- spread: the `2r`-colour lemma gives `r` disjoint members, an empty-core sunflower
      obtain ⟨𝒟, h𝒟sub, h𝒟card, h𝒟pd⟩ := exists_pairwiseDisjoint_of_raoSpread hr hw1 hu hsp
        (fun S hS => Finset.subset_biUnion_of_mem id hS) hcard hκ
      refine hasSunflower_of_pairwiseDisjoint_link (Z := ∅) ?_ h𝒟card h𝒟pd
      rw [link_empty]
      exact h𝒟sub
    · -- a violating core: its link is large in absolute terms
      obtain ⟨Z, hZne, hZbig⟩ : ∃ Z : Finset α, Z.Nonempty
          ∧ R ^ (w - Z.card) < (((link 𝓕 Z).card : ℕ) : ℝ) := by
        by_contra hcon
        push Not at hcon
        exact hsp fun Z hZ => hcon Z hZ
      have hZpos : 0 < Z.card := Finset.card_pos.mpr hZne
      -- a full-size core has a link of at most one member, below `R^0 = 1`
      have hZlt : Z.card < w := by
        by_contra hge
        push Not at hge
        have h1 : (link 𝓕 Z).card ≤ 1 := card_link_le_one hu hge
        have h2 : (((link 𝓕 Z).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h1
        have h3 : w - Z.card = 0 := by omega
        rw [h3, pow_zero] at hZbig
        linarith
      have hw'1 : 1 ≤ w - Z.card := by omega
      -- the `κ` condition is monotone in the width
      have hκ' : 2 ^ 56 * (r : ℝ) * (Real.log (2 * ((w - Z.card : ℕ) : ℝ)) + 1) ≤ R := by
        have hle : ((w - Z.card : ℕ) : ℝ) ≤ (w : ℝ) := by
          exact_mod_cast Nat.sub_le w Z.card
        have hpos : (0 : ℝ) < 2 * ((w - Z.card : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((w - Z.card : ℕ) : ℝ) := by exact_mod_cast hw'1
          linarith
        have hlogle : Real.log (2 * ((w - Z.card : ℕ) : ℝ)) ≤ Real.log (2 * (w : ℝ)) :=
          Real.log_le_log hpos (by linarith)
        calc 2 ^ 56 * (r : ℝ) * (Real.log (2 * ((w - Z.card : ℕ) : ℝ)) + 1)
            ≤ 2 ^ 56 * (r : ℝ) * (Real.log (2 * (w : ℝ)) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ R := hκ
      exact hasSunflower_of_hasSunflower_link
        (ih (w - Z.card) (by omega) hw'1 hκ' (link 𝓕 Z) (hu.link Z) (le_of_lt hZbig))

/-! ## The explicit threshold -/

/- The Rao–BCW sunflower threshold, `(C·r·lg w)^w`. -/
noncomputable def raoBound (C : ℝ) (r w : ℕ) : ℝ := (C * (r : ℝ) * lg (w : ℝ)) ^ w

/- The `κ`-condition of the disjointness lemma clears at `R = 2⁶⁰·r·lg w` for `w ≥ 2`:
`log(2w) + 1 ≤ 4·log w ≤ 4·lg w`, and `2⁵⁶·4 = 2⁵⁸ ≤ 2⁶⁰`. -/
theorem kappa_cond_of_lg {r w : ℕ} (hr : 1 ≤ r) (hw : 2 ≤ w) :
    2 ^ 56 * (r : ℝ) * (Real.log (2 * (w : ℝ)) + 1) ≤ 2 ^ 60 * (r : ℝ) * lg (w : ℝ) := by
  have hw2R : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlogw : (0.693 : ℝ) ≤ Real.log (w : ℝ) := by
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hw2R
    nlinarith [Real.log_two_gt_d9]
  have hlog2w : Real.log (2 * (w : ℝ)) = Real.log 2 + Real.log (w : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt (by linarith : (0 : ℝ) < (w : ℝ)))
  have hlg : Real.log (w : ℝ) ≤ lg (w : ℝ) := by
    have h0 : (0 : ℝ) ≤ Real.log (w : ℝ) := by linarith
    have hlog19_pos : (0 : ℝ) < Real.log 1.9 := Real.log_pos (by norm_num)
    have hlog19_lt1 : Real.log 1.9 < 1 := by
      have h1 : (1.9 : ℝ) < Real.exp 1 :=
        lt_of_lt_of_le (by norm_num) (le_of_lt Real.exp_one_gt_d9)
      have h2 := Real.log_lt_log (by norm_num : (0 : ℝ) < 1.9) h1
      rwa [Real.log_exp] at h2
    simp only [lg, Real.logb]
    rw [le_div_iff₀ hlog19_pos]
    nlinarith
  have hkey : Real.log (2 * (w : ℝ)) + 1 ≤ 4 * lg (w : ℝ) := by
    rw [hlog2w]
    nlinarith [Real.log_two_lt_d9]
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := by linarith
  have hlg0 : (0 : ℝ) ≤ lg (w : ℝ) := by linarith
  have h1 : (r : ℝ) * (Real.log (2 * (w : ℝ)) + 1) ≤ (r : ℝ) * (4 * lg (w : ℝ)) :=
    mul_le_mul_of_nonneg_left hkey hr0
  nlinarith [h1, mul_nonneg hr0 hlg0]

/- **The uniform sunflower theorem at `(2⁶⁰·r·lg w)^w`.** -/
theorem rao_bcw_uniform {r w : ℕ} (hr : 2 ≤ r) (hw : 2 ≤ w)
    {𝓕 : Finset (Finset α)} (hu : IsUniform w 𝓕)
    (hcard : raoBound (2 ^ 60) r w ≤ ((𝓕.card : ℕ) : ℝ)) : HasSunflower r 𝓕 := by
  rw [raoBound] at hcard
  exact hasSunflower_of_raoKappa (by omega) w (by omega)
    (kappa_cond_of_lg (by omega) hw) 𝓕 hu hcard

/- **The sunflower theorem on the Rao route**: for some absolute `C`, every `w`-uniform
family of size at least `(C·r·lg w)^w` contains an `r`-sunflower (`r, w ≥ 2`). Compare
`alwz`: the `r³` and the `lg lg w` are both gone. -/
/- **The `w`-set-system version** — ALWZ Theorem 1.4 with the improved threshold. The
private-dummy padding changes neither the width nor the number of members, so the constant
and the bound are the same as in the uniform statement. -/
/-! ## Rao's original shape, as a regression check -/
/- Rao's own threshold, `(C·r·log(rw))^w`. -/
/- **Rao's theorem in its original shape** (Coding for Sunflowers, Theorem 1): the
`(C·r·log(rw))^w` bound. This is a *statement*-level regression check only — the proof
simply weakens the improved bound by `lg w ≤ lg(rw)`. The proof-route regression — Rao's
own union-bound disjointness argument at `δ = ε = 1/r`, kept independent of the note's
`2r`-colour improvement — is `SunflowerNote.rao_disjoint_original`. -/
end Sunflower
end


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Alweiss-Lovett-Wu-Zhang (2020) / Rao (2020) / Bell-Chueluecha-Warnke
    sunflower lemma exponent `α`: there exists `C > 0` such that any family `F` of `w`-element sets
    with `|F| > (C * r * (log (w + 2))^α)^w` contains an `r`-sunflower (ALWZ/BCW proved `α = 1`). -/
def B23SunflowerAlwzLogWBound (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (w r : ℕ) (F : Finset (Finset ℕ)), 2 ≤ w → 3 ≤ r →
    (∀ A ∈ F, A.card = w) →
    (C * (r : ℝ) * (Real.log ((w + 2 : ℕ) : ℝ)) ^ α) ^ w < (F.card : ℝ) →
    ∃ (G : Finset (Finset ℕ)) (core : Finset ℕ), G ⊆ F ∧ G.card = r ∧
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = core

end SharpBounds

namespace SharpBounds

set_option maxRecDepth 4000 in
theorem target_bound : B23SunflowerAlwzLogWBound 1 := by
  let C : ℝ := 2 ^ 60 / Real.log 1.9
  have hlog : 0 < Real.log (1.9 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro w r F hw hr hF hcard
  have hw' : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hw₁ : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have hle : Real.log (w : ℝ) ≤ Real.log ((w + 2 : ℕ) : ℝ) :=
    Real.log_le_log hw' (by exact_mod_cast Nat.le_add_right w 2)
  rw [Real.rpow_one] at hcard
  have hstep : C * (r : ℝ) * Real.log (w : ℝ) ≤
      C * (r : ℝ) * Real.log ((w + 2 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hle (mul_nonneg hC.le (Nat.cast_nonneg _))
  have hpos : 0 ≤ C * (r : ℝ) * Real.log (w : ℝ) :=
    mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.log_nonneg hw₁)
  have hbound : Sunflower.raoBound (2 ^ 60) r w ≤ (F.card : ℝ) := by
    unfold Sunflower.raoBound Sunflower.lg Real.logb
    calc
      ((2 : ℝ)^60 * r * (Real.log (w : ℝ) / Real.log 1.9)) ^ w =
          (C * (r : ℝ) * Real.log (w : ℝ)) ^ w := by unfold C; ring
      _ ≤ _ := (pow_le_pow_left₀ hpos hstep _).trans hcard.le
  obtain ⟨G, hGF, hG, core, hcore⟩ := Sunflower.rao_bcw_uniform
    (show 2 ≤ r by omega) hw (show Sunflower.IsUniform w F from by intro A ha; exact hF A ha) hbound
  exact ⟨G, core, hGF, hG, fun _ hA _ hB hab => hcore hA hB hab⟩

#print axioms target_bound
end SharpBounds

#print axioms SharpBounds.target_bound
