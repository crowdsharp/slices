import MengerDualityDag.Specs
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.TypeStar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

/- Derived from the pinned Apache-2.0 CSLib Frontier Menger development.
https://github.com/cslib-community/cslib-frontier/tree/475f7e0432519773d2c0640a8f48506afcaa7f35
Trimmed to directed vertex Menger and adapted to Lean 4.36 and the locked interface.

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

/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Consecutive pairs in lists

This module relates `List.consecutivePairs` to `List.IsChain` and describes its endpoints,
length, distinctness, and interaction with `flatMap`.
-/


namespace List

@[simp] theorem consecutivePairs_nil {α : Type*} :
    List.consecutivePairs ([] : List α) = [] := rfl

@[simp] theorem consecutivePairs_cons_cons {α : Type*} (a b : α) (l : List α) :
    List.consecutivePairs (a :: b :: l) = (a, b) :: List.consecutivePairs (b :: l) := rfl

@[simp] theorem consecutivePairs_singleton {α : Type*} (a : α) :
    List.consecutivePairs [a] = [] := rfl

theorem length_consecutivePairs {α : Type*} (l : List α) :
    l.consecutivePairs.length = l.length - 1 := by
  simp only [consecutivePairs, length_zip, length_tail, Nat.min_eq_right (Nat.sub_le _ _)]

private theorem zip_dropLast_tail {α : Type*} (l : List α) :
    l.dropLast.zip l.tail = l.consecutivePairs := by
  symm
  calc
    l.consecutivePairs = l.consecutivePairs.take l.tail.length := by
      rw [take_of_length_le (by rw [length_consecutivePairs, length_tail])]
    _ = l.dropLast.zip l.tail := by
      rw [consecutivePairs, zip_eq_zipWith, take_zipWith, take_length, length_tail,
        ← dropLast_eq_take, ← zip_eq_zipWith]

/-- A list is an `r`-chain exactly when each consecutive pair satisfies `r`. -/
theorem isChain_iff_forall_mem_consecutivePairs {α : Type*} {r : α → α → Prop} {l : List α} :
    l.IsChain r ↔ ∀ e ∈ l.consecutivePairs, r e.1 e.2 := by
  rw [isChain_iff_forall₂, forall₂_iff_zip, zip_dropLast_tail]
  exact ⟨fun h ⟨_, _⟩ he => h.2 he,
    fun h => ⟨length_dropLast.trans length_tail.symm, fun he => h _ he⟩⟩

theorem fst_mem_of_mem_consecutivePairs {α : Type*} {l : List α} {e : α × α}
    (he : e ∈ l.consecutivePairs) : e.1 ∈ l :=
  (of_mem_zip he).1

theorem snd_mem_of_mem_consecutivePairs {α : Type*} {l : List α} {e : α × α}
    (he : e ∈ l.consecutivePairs) : e.2 ∈ l :=
  mem_of_mem_tail (of_mem_zip he).2

theorem map_fst_consecutivePairs {α : Type*} (l : List α) :
    l.consecutivePairs.map Prod.fst = l.dropLast := by
  rw [← zip_dropLast_tail, map_fst_zip (by rw [length_dropLast, length_tail])]

theorem map_snd_consecutivePairs {α : Type*} (l : List α) :
    l.consecutivePairs.map Prod.snd = l.tail :=
  map_snd_zip (length_tail.trans_le (Nat.sub_le _ _))

theorem length_consecutivePairs_add_one {α : Type*} {l : List α} (hl : l ≠ []) :
    l.consecutivePairs.length + 1 = l.length := by
  rw [length_consecutivePairs, Nat.sub_add_cancel (length_pos_iff_ne_nil.mpr hl)]

theorem consecutivePairs_ne_nil_of_head?_ne_getLast? {α : Type*} {l : List α} {a b : α}
    (hab : a ≠ b) (ha : l.head? = some a) (hb : l.getLast? = some b) :
    l.consecutivePairs ≠ [] := by
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp at ha
  · simp only [head?_cons, Option.some.injEq] at ha
    simp only [getLast?_singleton, Option.some.injEq] at hb
    exact absurd (ha.symm.trans hb) hab
  · simp

theorem ne_of_mem_consecutivePairs {α : Type*} {l : List α} (hl : l.Nodup) {a b : α}
    (he : (a, b) ∈ l.consecutivePairs) : a ≠ b :=
  isChain_iff_forall_mem_consecutivePairs.mp (Pairwise.isChain hl) (a, b) he

theorem Nodup.consecutivePairs {α : Type*} {l : List α} (hl : l.Nodup) :
    l.consecutivePairs.Nodup :=
  Nodup.of_map Prod.fst (map_fst_consecutivePairs l ▸ hl.sublist (dropLast_sublist l))

theorem not_swap_mem_consecutivePairs {α : Type*} {l : List α} (hl : l.Nodup) {a b : α}
    (he : (a, b) ∈ l.consecutivePairs) : (b, a) ∉ l.consecutivePairs := by
  induction l using twoStepInduction with
  | nil => simp at he
  | singleton => simp at he
  | cons_cons x y rest _ ih =>
    obtain ⟨hx, hnodup⟩ := nodup_cons.mp hl
    simp only [consecutivePairs_cons_cons, mem_cons, Prod.mk.injEq] at he ⊢
    intro hswap
    rcases he with ⟨rfl, rfl⟩ | he'
    · rcases hswap with ⟨hyx, _⟩ | hswap'
      · exact hx (hyx ▸ mem_cons_self)
      · exact hx (snd_mem_of_mem_consecutivePairs hswap')
    · rcases hswap with ⟨rfl, rfl⟩ | hswap'
      · exact hx (snd_mem_of_mem_consecutivePairs he')
      · exact ih y hnodup he' hswap'

/-- A list starting inside `S` and ending outside it has a consecutive pair leaving `S`. -/
theorem exists_mem_consecutivePairs_boundary {α : Type*} (S : α → Prop) :
    ∀ {l : List α} {a b : α}, l.head? = some a → l.getLast? = some b → S a → ¬ S b →
      ∃ e ∈ l.consecutivePairs, S e.1 ∧ ¬ S e.2
  | [], _, _, ha, _, _, _ => by simp at ha
  | [x], a, b, ha, hb, hSa, hSb => by
    simp only [head?_cons, Option.some.injEq] at ha
    simp only [getLast?_singleton, Option.some.injEq] at hb
    subst ha hb
    exact absurd hSa hSb
  | x :: y :: rest, a, b, ha, hb, hSa, hSb => by
    simp only [head?_cons, Option.some.injEq] at ha
    subst ha
    by_cases hy : S y
    · obtain ⟨e, he, hSe⟩ :=
        exists_mem_consecutivePairs_boundary S (l := y :: rest) rfl (by simpa using hb) hy hSb
      exact ⟨e, mem_cons_of_mem _ he, hSe⟩
    · exact ⟨(x, y), mem_cons_self, hSa, hy⟩

/-- Every list member distinct from the head is the second entry of a consecutive pair. -/
theorem exists_mem_consecutivePairs_snd_eq {α : Type*} {l : List α} {b : α}
    (hb : b ∈ l) (hh : l.head? ≠ some b) : ∃ a, (a, b) ∈ l.consecutivePairs := by
  have htail : b ∈ l.tail := by
    cases l with
    | nil => simp at hb
    | cons x xs => exact (mem_cons.mp hb).resolve_left fun h => hh (congrArg some h.symm)
  rw [← map_snd_consecutivePairs] at htail
  obtain ⟨⟨a, _⟩, he, rfl⟩ := mem_map.mp htail
  exact ⟨a, he⟩

theorem consecutivePairs_append {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    List.consecutivePairs (l₁ ++ l₂) =
      List.consecutivePairs l₁ ++ (l₁.getLast h₁, l₂.head h₂) :: List.consecutivePairs l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a xs ih =>
    rcases xs with _ | ⟨b, ys⟩
    · rcases l₂ with _ | ⟨c, zs⟩
      · exact absurd rfl h₂
      · rfl
    · simp only [List.cons_append, consecutivePairs_cons_cons,
        List.getLast_cons (List.cons_ne_nil b ys)]
      exact congrArg ((a, b) :: ·) (ih (List.cons_ne_nil b ys))

theorem consecutivePairs_append_singleton {α : Type*} {l : List α} {a b : α} (hl : l ≠ [])
    (ha : l.getLast? = some a) : (l ++ [b]).consecutivePairs = l.consecutivePairs ++ [(a, b)] := by
  rw [getLast?_eq_some_getLast hl, Option.some.injEq] at ha
  simp only [consecutivePairs_append hl (cons_ne_nil _ _), head_cons, consecutivePairs_singleton,
    ha]

theorem flatMap_ne_nil {α β : Type*} {L : List β} (hL : L ≠ [])
    {f : β → List α} (hf : ∀ b ∈ L, f b ≠ []) :
    L.flatMap f ≠ [] := by
  rcases L with _ | ⟨b, bs⟩
  · exact absurd rfl hL
  · simp [hf b List.mem_cons_self]

theorem head_flatMap {α β : Type*} {L : List β} (hL : L ≠ [])
    {f : β → List α} (hf : ∀ b ∈ L, f b ≠ []) :
    (L.flatMap f).head (flatMap_ne_nil hL hf) = (f (L.head hL)).head (hf _ (List.head_mem hL)) := by
  rcases L with _ | ⟨b, bs⟩
  · exact absurd rfl hL
  · simp [List.head_append_of_ne_nil (hf b List.mem_cons_self)]

theorem getLast_flatMap {α β : Type*} {L : List β} (hL : L ≠ [])
    {f : β → List α} (hf : ∀ b ∈ L, f b ≠ []) :
    (L.flatMap f).getLast (flatMap_ne_nil hL hf) =
      (f (L.getLast hL)).getLast (hf _ (List.getLast_mem hL)) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons b bs ih =>
    rcases bs with _ | ⟨b', bs'⟩
    · simp
    · have htail : b' :: bs' ≠ [] := List.cons_ne_nil b' bs'
      have hft : ∀ x ∈ b' :: bs', f x ≠ [] := fun x hx => hf x (List.mem_cons_of_mem b hx)
      have h1 : ((b :: b' :: bs').flatMap f).getLast (flatMap_ne_nil hL hf) =
          ((b' :: bs').flatMap f).getLast (flatMap_ne_nil htail hft) :=
        List.getLast_append_of_ne_nil _ (flatMap_ne_nil htail hft)
      rw [h1, ih htail hft]
      simp only [List.getLast_cons htail]

theorem mem_consecutivePairs_flatMap {α β : Type*} {L : List β} (hL : L ≠ [])
    {f : β → List α} (hf : ∀ b, f b ≠ []) {x y : α} :
    (x, y) ∈ List.consecutivePairs (L.flatMap f) ↔
      (∃ b ∈ L, (x, y) ∈ List.consecutivePairs (f b)) ∨
      (∃ p ∈ List.consecutivePairs L,
        x = (f p.1).getLast (hf p.1) ∧ y = (f p.2).head (hf p.2)) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons b bs ih =>
    rcases bs with _ | ⟨b', bs'⟩
    · simp
    · have htail : b' :: bs' ≠ [] := List.cons_ne_nil b' bs'
      rw [List.flatMap_cons,
        List.consecutivePairs_append (hf b) (flatMap_ne_nil htail fun z _ => hf z),
        List.mem_append, List.mem_cons, Prod.mk.injEq, ih htail,
        head_flatMap htail fun z _ => hf z, List.head_cons]
      simp only [consecutivePairs_cons_cons, List.mem_cons]
      constructor
      · rintro (h | ⟨rfl, rfl⟩ | ⟨c, hc, hxy⟩ | ⟨p, hp, h1, h2⟩)
        · exact Or.inl ⟨b, Or.inl rfl, h⟩
        · exact Or.inr ⟨(b, b'), Or.inl rfl, rfl, rfl⟩
        · exact Or.inl ⟨c, Or.inr hc, hxy⟩
        · exact Or.inr ⟨p, Or.inr hp, h1, h2⟩
      · rintro (⟨c, rfl | hc, hxy⟩ | ⟨⟨p₁, p₂⟩, hbb | hp, h1, h2⟩)
        · exact Or.inl hxy
        · exact Or.inr (Or.inr (Or.inl ⟨c, hc, hxy⟩))
        · cases hbb; exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨(p₁, p₂), hp, h1, h2⟩))

theorem getElem_mem_consecutivePairs {α : Type*} (l : List α) (i : ℕ)
    (hi : i + 1 < l.length) : (l[i], l[i + 1]) ∈ List.consecutivePairs l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    rcases xs, i with ⟨_ | ⟨b, ys⟩, _ | j⟩
    · simp at hi
    · simp at hi
    · simp
    · exact List.mem_cons_of_mem _ (ih j (by simpa using hi))

theorem mem_consecutivePairs_iff_exists_getElem {α : Type*} {l : List α} {x y : α} :
    (x, y) ∈ List.consecutivePairs l ↔
      ∃ i, ∃ hi : i + 1 < l.length, l[i] = x ∧ l[i + 1] = y := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rcases xs with _ | ⟨b, ys⟩
    · simp
    · simp only [consecutivePairs_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
      refine ⟨?_, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨j, hj, h1, h2⟩)
        · exact ⟨0, by simp, rfl, rfl⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hj, h1, h2⟩
      · rintro ⟨_ | j, hi, h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, h1, h2⟩

theorem step_mem_cyclicPairs {α : Type*} (l : List α) [NeZero l.length] (hl : l ≠ [])
    (i : Fin l.length) (h2 : 2 ≤ l.length) :
    (l[i.val], l[(i + 1 : Fin l.length).val]) ∈
      (l.getLast hl, l.head hl) :: List.consecutivePairs l := by
  have h1 : (1 : Fin l.length).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  by_cases hlast : i.val + 1 = l.length
  · have hi1 : (i + 1 : Fin l.length).val = 0 := by
      rw [Fin.val_add, h1, hlast, Nat.mod_self]
    have hlast_eq : l[i.val] = l.getLast hl := by
      rw [List.getLast_eq_getElem hl]
      congr 1
      omega
    rw [hlast_eq]
    simp only [hi1, ← List.head_eq_getElem hl, List.mem_cons, true_or]
  · have hlt : i.val + 1 < l.length := by omega
    have hi1 : (i + 1 : Fin l.length).val = i.val + 1 := by
      rw [Fin.val_add, h1]
      exact Nat.mod_eq_of_lt hlt
    simp only [hi1]
    exact List.mem_cons_of_mem _ (getElem_mem_consecutivePairs l i.val hlt)

theorem cyclicPairs_mem_iff {α : Type*} (l : List α) [NeZero l.length] (hl : l ≠ [])
    (h2 : 2 ≤ l.length) {x y : α} :
    (∃ i : Fin l.length, l[i.val] = x ∧ l[(i + 1 : Fin l.length).val] = y) ↔
      (x, y) ∈ (l.getLast hl, l.head hl) :: List.consecutivePairs l := by
  have h1 : (1 : Fin l.length).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun ⟨i, hxi, hyi⟩ => hxi ▸ hyi ▸ step_mem_cyclicPairs l hl i h2, ?_⟩
  rw [List.mem_cons, Prod.mk.injEq, mem_consecutivePairs_iff_exists_getElem]
  rintro (⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
  · refine ⟨⟨l.length - 1, by omega⟩, (List.getLast_eq_getElem hl).symm, ?_⟩
    have hi1 : (⟨l.length - 1, by omega⟩ + 1 : Fin l.length).val = 0 := by
      rw [Fin.val_add, h1]
      dsimp only
      rw [show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
    simp only [hi1, ← List.head_eq_getElem hl]
  · refine ⟨⟨j, by omega⟩, rfl, ?_⟩
    have hi1 : (⟨j, by omega⟩ + 1 : Fin l.length).val = j + 1 := by
      rw [Fin.val_add, h1]
      exact Nat.mod_eq_of_lt hj
    simp only [hi1]

end List

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate (Mathlib, Mathlib/Algebra/Order/BigOperators/Group/Finset.lean)



namespace Finset

/-- If every `x ∈ s` belongs to `f i` for some `i ∈ t`, then `#s ≤ ∑ i ∈ t, #(f i)`. -/
theorem card_le_sum_card {α ι : Type*} {s : Finset α} {t : Finset ι} {f : ι → Finset α}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) : #s ≤ ∑ i ∈ t, #(f i) := by
  classical exact (card_le_card fun x hx => mem_biUnion.mpr (h x hx)).trans card_biUnion_le

/-- If every `x ∈ s` belongs to `f i` for some `i ∈ t` and each `#(f i) ≤ g i`, then
`#s ≤ ∑ i ∈ t, g i`. -/
theorem card_le_sum_of_forall_exists {α ι : Type*} {s : Finset α} {t : Finset ι}
    (f : ι → Finset α) {g : ι → ℕ}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) (hg : ∀ i ∈ t, #(f i) ≤ g i) : #s ≤ ∑ i ∈ t, g i :=
  (card_le_sum_card h).trans (sum_le_sum hg)


end Finset

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Integral Network Flows and the Max-Flow / Min-Cut Theorem

Formalizes finite directed flow networks with non-negative integral arc capacities, feasible
integral flows, `s`-`t` cuts, residual networks, simple augmenting paths, and the **Ford–Fulkerson
Max-Flow / Min-Cut Theorem** ([FordFulkerson1956], Theorem 1, pp. 400–402; [FordFulkerson1962],
Chapter I, Sections 4–8; [CLRS2009], Sections 26.1–26.2, Theorem 26.6).

## Model and source mapping

* **Flow network (`Network V`):** directed capacities `cap : V → V → ℕ` (`0` for absent arcs) with
  designated source `s : V` and sink `t : V`. Unlike [CLRS2009], Section 26.1, which forbids
  antiparallel arcs, `Network V` permits arbitrary antiparallel capacities `cap u v` and `cap v u`
  (as in [EdmondsKarp1972], Section 1.1, p. 249) as well as arcs entering `s` or leaving `t`.
* **Feasible flow (`Network.Flow`):** non-negative integral arc flow `f : V → V → ℕ` bounded by
  `cap` (`f u v ≤ cap u v`) and satisfying inflow-equals-outflow conservation
  `∑ u, f u v = ∑ w, f v w` at every intermediate vertex `v ≠ s, t`. Its net `value : ℤ` is the net
  outflow from `s` (`(∑ w, (f s w : ℤ)) - (∑ u, (f u s : ℤ))`).
* **Residual capacity (`Flow.resCap`):** `resCap f u v = (cap u v - f u v) + f v u`, combining
  unused forward capacity on `(u, v)` with cancellable reverse flow on `(v, u)`.
* **Source comparison:** [FordFulkerson1956], pp. 399–402 states Theorem 1 (*Minimal cut theorem*)
  in the chain-flow / disconnecting-arc-set model; here we formalize the equivalent arc-flow,
  residual-network, and vertex-partition `s`-`t` cut formulation of [FordFulkerson1962], Chapter I,
  Sections 4–8 and [CLRS2009], Theorem 26.6, specialized to non-negative integral capacities `ℕ`.

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.Network`: integral directed flow network on vertex type `V`
  (with equivalence transport `Network.reindex`).
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow`: feasible integral flow on `N`.
* `Cslib.Algorithms.Lean.MaxFlow.Network.IsCut`, `Network.cutCapacity`, `Network.IsMinCut`:
  vertex-partition `s`-`t` cuts and their forward capacities.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.resCap`: residual arc capacity.
* `List.consecutivePairs`, `Flow.IsAugmentingPath`, `Flow.bottleneck`,
  `Flow.augment`: simple residual `s`-`t` augmenting paths and bottleneck flow augmentation.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.reachableCut`: residual-reachability `s`-`t` cut.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value_eq_netFlow_across_cut`: net flow across any
  `s`-`t` cut equals `f.value`.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value_le_cutCapacity`: weak duality
  (`f.value ≤ cutCapacity S` for every feasible flow `f` and `s`-`t` cut `S`).
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value_eq_cutCapacity_of_resCap_eq_zero`: a flow with
  no residual capacity leaving a cut has the cut's capacity as value.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.isMaxFlow_iff_not_exists_augmentingPath` and
  `isMaxFlow_iff_exists_cut_value_eq`: Ford–Fulkerson optimality characterizations.
* `Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut`: existence of an integral
  maximum flow and minimum `s`-`t` cut of equal value when `N.s ≠ N.t`.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value_eq_zero_of_s_eq_t`: every flow has value `0`
  when `N.s = N.t`.
* `exists_list_of_reflTransGen`, `exists_nodup_list_of_reflTransGen`, and
  `reflTransGen_of_pathArcs`: the bridge between consecutive pairs and relation closure, via
  `List.isChain_iff_forall_mem_consecutivePairs`.
* `List.exists_mem_consecutivePairs_boundary`, `List.exists_mem_consecutivePairs_snd_eq`:
  a vertex list leaving a set has a boundary arc, and every non-head vertex is entered by an arc.

## References

* [L. R. Ford, Jr. and D. R. Fulkerson, *Maximal Flow Through a Network*][FordFulkerson1956]
* [L. R. Ford, Jr. and D. R. Fulkerson, *Flows in Networks*][FordFulkerson1962]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*][CLRS2009]
-/


namespace Cslib.Algorithms.Lean.MaxFlow

/-- A directed flow network on vertex type `V` with non-negative integral arc capacities `cap`,
source `s`, and sink `t`. -/
structure Network (V : Type*) where
  /-- Non-negative integral capacity of each directed arc `(u, v)`. -/
  cap : V → V → ℕ
  /-- Source vertex. -/
  s : V
  /-- Sink vertex. -/
  t : V

/-- Tail suffix of `ys` starting at the first occurrence of `x` (`[]` when `x ∉ ys`). -/
private def suffixFrom {V : Type*} [DecidableEq V] (x : V) : List V → List V
  | [] => []
  | y :: ys => if y = x then y :: ys else suffixFrom x ys

/-- Constructive loop erasure turning any walk into a duplicate-free (`Nodup`) simple path with the
same endpoints and a subset of directed arcs. -/
def loopErase {V : Type*} [DecidableEq V] : List V → List V
  | [] => []
  | x :: xs =>
    let ys := loopErase xs
    if x ∈ ys then suffixFrom x ys else x :: ys

section PathLemmas

variable {V : Type*}

/-- A reflexive–transitive chain of `r`-steps from `u` to `v` is realized by a vertex list from `u`
to `v` whose consecutive pairs are `r`-steps (`List.exists_isChain_ne_nil_of_relationReflTransGen`
in `List.consecutivePairs` form). -/
theorem exists_list_of_reflTransGen {r : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen r u v) :
    ∃ p : List V, p.head? = some u ∧ p.getLast? = some v ∧ ∀ e ∈ p.consecutivePairs, r e.1 e.2 := by
  obtain ⟨p, hne, hc, hu, hv⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
  exact ⟨p, by rw [List.head?_eq_some_head hne, hu], by rw [List.getLast?_eq_some_getLast hne, hv],
    List.isChain_iff_forall_mem_consecutivePairs.mp hc⟩

/-- A vertex list from `u` to `v` whose consecutive pairs are `r`-steps gives a
reflexive–transitive chain of `r`-steps (`List.relationReflTransGen_of_exists_isChain` in
`List.consecutivePairs` form). -/
theorem reflTransGen_of_pathArcs {r : V → V → Prop} {p : List V} {u v : V}
    (hu : p.head? = some u) (hv : p.getLast? = some v) (hp : ∀ e ∈ p.consecutivePairs, r e.1 e.2) :
    Relation.ReflTransGen r u v := by
  have hne : p ≠ [] := by grind
  rw [List.head?_eq_some_head hne, Option.some.injEq] at hu
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hv
  subst hu hv
  exact List.relationReflTransGen_of_exists_isChain p
    (List.isChain_iff_forall_mem_consecutivePairs.mpr hp) hne

private theorem pathArcs_suffix {l₁ l₂ : List V} (h : l₁ <:+ l₂) :
    l₁.consecutivePairs <:+ l₂.consecutivePairs := by
  obtain ⟨pre, rfl⟩ := h
  induction pre with
  | nil => exact List.suffix_refl _
  | cons a pre' ih =>
    refine ih.trans ?_
    simp only [List.cons_append]
    rcases htail : pre' ++ l₁ with _ | ⟨b, rest⟩
    · exact List.suffix_refl []
    · exact List.suffix_cons (a, b) (List.consecutivePairs (b :: rest))

private theorem suffixFrom_eq_cons_and_suffix [DecidableEq V] {ys : List V} {x : V} (hx : x ∈ ys) :
    ∃ rest, suffixFrom x ys = x :: rest ∧ (x :: rest) <:+ ys := by
  induction ys with
  | nil => simp at hx
  | cons y ys' ih =>
    simp only [suffixFrom]
    by_cases hxy : y = x
    · subst hxy
      exact ⟨ys', by simp, List.suffix_refl _⟩
    · have hx' : x ∈ ys' := by grind
      obtain ⟨rest, hdrop, hsuf⟩ := ih hx'
      exact ⟨rest, by simp [hxy, hdrop], hsuf.trans (List.suffix_cons y ys')⟩

theorem head?_loopErase [DecidableEq V] (p : List V) : (loopErase p).head? = p.head? := by
  fun_induction loopErase p with
  | case1 | case3 => rfl
  | case2 x xs ys hx =>
    obtain ⟨rest, hdrop, _⟩ := suffixFrom_eq_cons_and_suffix hx
    rw [hdrop]
    rfl

theorem getLast?_loopErase [DecidableEq V] (p : List V) :
    (loopErase p).getLast? = p.getLast? := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases xs with _ | ⟨y, xs'⟩
    · rfl
    · have hys_ne : loopErase (y :: xs') ≠ [] := by
        intro hnil
        have hhead := head?_loopErase (y :: xs')
        rw [hnil] at hhead
        simp at hhead
      rw [loopErase]
      split_ifs with hx
      · obtain ⟨rest, hdrop, hsuf⟩ := suffixFrom_eq_cons_and_suffix hx
        obtain ⟨pre, hpre⟩ := hsuf
        rw [hdrop]
        have hlast : (pre ++ x :: rest).getLast? = (x :: rest).getLast? :=
          List.getLast?_append_of_ne_nil pre (List.cons_ne_nil x rest)
        rw [← hlast, hpre, ih, List.getLast?_cons_cons]
      · rw [List.getLast?_cons_of_ne_nil hys_ne, ih, List.getLast?_cons_cons]

theorem nodup_loopErase [DecidableEq V] (p : List V) : (loopErase p).Nodup := by
  fun_induction loopErase p with
  | case1 => exact List.nodup_nil
  | case2 x xs ys hx ih =>
    obtain ⟨rest, hdrop, hsuf⟩ := suffixFrom_eq_cons_and_suffix hx
    rw [hdrop]
    exact ih.sublist hsuf.sublist
  | case3 x xs ys hx ih => exact List.nodup_cons.mpr ⟨hx, ih⟩

theorem mem_pathArcs_loopErase [DecidableEq V] {p : List V} {e : V × V}
    (he : e ∈ List.consecutivePairs (loopErase p)) : e ∈ p.consecutivePairs := by
  induction p with
  | nil => simp [loopErase] at he
  | cons x xs ih =>
    rw [loopErase] at he
    split_ifs at he with hx
    · obtain ⟨rest, hdrop, hsuf⟩ := suffixFrom_eq_cons_and_suffix hx
      rw [hdrop] at he
      have he_ys : e ∈ List.consecutivePairs (loopErase xs) := (pathArcs_suffix hsuf).subset he
      have he_xs : e ∈ xs.consecutivePairs := ih he_ys
      rcases xs with _ | ⟨y, xs'⟩
      · simp at he_xs
      · exact List.mem_cons_of_mem (x, y) he_xs
    · rcases xs with _ | ⟨y, xs'⟩
      · simp [loopErase] at he
      · have hhead := head?_loopErase (y :: xs')
        rcases hys : loopErase (y :: xs') with _ | ⟨z, zs⟩
        · rw [hys] at hhead
          simp at hhead
        · rw [hys] at hhead he
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp only [List.consecutivePairs_cons_cons, List.mem_cons] at he ⊢
          rcases he with rfl | he'
          · exact .inl rfl
          · exact .inr (ih (hys ▸ he'))

theorem length_loopErase_le [DecidableEq V] (p : List V) : (loopErase p).length ≤ p.length := by
  fun_induction loopErase p with
  | case1 => rfl
  | case2 x xs ys hx ih =>
    obtain ⟨rest, hdrop, hsuf⟩ := suffixFrom_eq_cons_and_suffix hx
    rw [hdrop]
    exact le_trans hsuf.sublist.length_le (Nat.le_succ_of_le ih)
  | case3 x xs ys hx ih => exact Nat.succ_le_succ ih

/-- A reflexive–transitive chain of `r`-steps from `u` to `v` is realized by a duplicate-free
vertex list from `u` to `v` whose consecutive pairs are `r`-steps (loop erasure). -/
theorem exists_nodup_list_of_reflTransGen {r : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen r u v) :
    ∃ p : List V, p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ e ∈ p.consecutivePairs, r e.1 e.2 := by
  classical
  obtain ⟨p, hs, ht, harcs⟩ := exists_list_of_reflTransGen h
  exact ⟨loopErase p, nodup_loopErase p, by rw [head?_loopErase, hs],
    by rw [getLast?_loopErase, ht], fun e he => harcs e (mem_pathArcs_loopErase he)⟩

private theorem sum_ite_mem_fst [Fintype V] [DecidableEq V] {q : List (V × V)} (hq : q.Nodup)
    (u : V) :
    (∑ v : V, if (u, v) ∈ q then (1 : ℤ) else 0) =
      (q.map fun e => if e.1 = u then (1 : ℤ) else 0).sum := by
  rw [← List.sum_toFinset _ hq, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun v _ => (u, v)) (fun _ hv => by simpa using hv)
    (fun _ _ _ _ h => congrArg Prod.snd h) ?_ (fun _ _ => rfl)
  rintro ⟨a, b⟩ h
  simp only [Finset.mem_filter, List.mem_toFinset] at h
  obtain ⟨hm, rfl⟩ := h
  exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

/-- The in-arc count of `u` in `q`, obtained from `sum_ite_mem_fst` on the reversed arcs. -/
private theorem sum_ite_mem_snd [Fintype V] [DecidableEq V] {q : List (V × V)} (hq : q.Nodup)
    (u : V) :
    (∑ v : V, if (v, u) ∈ q then (1 : ℤ) else 0) =
      (q.map fun e => if e.2 = u then (1 : ℤ) else 0).sum := by
  have hmem : ∀ v, (v, u) ∈ q ↔ (u, v) ∈ q.map Prod.swap := fun v =>
    (List.mem_map_of_injective (a := (v, u)) Prod.swap_injective).symm
  simp only [hmem, sum_ite_mem_fst (hq.map Prod.swap_injective) u, List.map_map]
  rfl

private theorem map_pathArcs_sub_sum [DecidableEq V] {p : List V} {s t : V}
    (hs : p.head? = some s) (ht : p.getLast? = some t) (u : V) :
    ((p.consecutivePairs).map fun e =>
      (if e.1 = u then (1 : ℤ) else 0) - (if e.2 = u then 1 else 0)).sum =
      (if s = u then 1 else 0) - (if t = u then 1 else 0) := by
  induction p generalizing s with
  | nil => simp at hs
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    rcases rest with _ | ⟨y, rest'⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at ht
      subst ht
      simp
    · simp only [List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
      have hrec := ih (s := y) rfl (by simpa using ht)
      omega

theorem sum_pathArcs_sign [Fintype V] [DecidableEq V] {p : List V} {s t : V}
    (hp : p.Nodup) (hs : p.head? = some s) (ht : p.getLast? = some t) (u : V) :
    (∑ v : V, ((if (u, v) ∈ p.consecutivePairs then (1 : ℤ) else 0) -
      (if (v, u) ∈ p.consecutivePairs then (1 : ℤ) else 0))) =
      (if s = u then 1 else 0) - (if t = u then 1 else 0) := by
  have hnodup := List.Nodup.consecutivePairs hp
  rw [Finset.sum_sub_distrib, sum_ite_mem_fst hnodup u, sum_ite_mem_snd hnodup u,
    ← map_pathArcs_sub_sum hs ht u]
  induction p.consecutivePairs with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

end PathLemmas

namespace Network

variable {V : Type*}

section CutsAndFlows

variable [Fintype V] (N : Network V)

/-- A vertex set `S` is an `s`-`t` cut when it contains the source `N.s` and excludes the sink
`N.t`. -/
def IsCut (S : Finset V) : Prop := N.s ∈ S ∧ N.t ∉ S

instance instDecidableIsCut [DecidableEq V] (S : Finset V) :
    Decidable (N.IsCut S) := by
  unfold IsCut
  infer_instance

/-- Forward capacity of an `s`-`t` cut `S`: total capacity of arcs from `S` to `Finset.univ \ S`.
-/
def cutCapacity [DecidableEq V] (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, N.cap u v

/-- `S` is a minimum `s`-`t` cut if it is an `s`-`t` cut of minimum `cutCapacity`. -/
def IsMinCut [DecidableEq V] (S : Finset V) : Prop :=
  N.IsCut S ∧ ∀ T, N.IsCut T → N.cutCapacity S ≤ N.cutCapacity T

/-- A feasible integral flow on `N`: non-negative arc flows bounded by `N.cap` and conserved at
every vertex `v ≠ N.s, N.t`. -/
@[ext]
structure Flow where
  /-- Integral flow assigned to each directed arc `(u, v)`. -/
  toFun : V → V → ℕ
  /-- Capacity bound on every directed arc. -/
  le_cap : ∀ u v, toFun u v ≤ N.cap u v
  /-- Flow conservation (inflow equals outflow) at every intermediate vertex. -/
  conserve : ∀ v, v ≠ N.s → v ≠ N.t → ∑ u, toFun u v = ∑ w, toFun v w

instance : CoeFun N.Flow (fun _ => V → V → ℕ) := ⟨Flow.toFun⟩

namespace Flow

variable {N}

/-- The identically zero feasible flow on `N`. -/
def zero (N : Network V) : N.Flow where
  toFun _ _ := 0
  le_cap _ _ := Nat.zero_le _
  conserve _ _ _ := rfl

@[simp]
theorem zero_apply (u v : V) : Flow.zero N u v = 0 := rfl

/-- Net outflow from vertex `v`: total outgoing flow minus total incoming flow. -/
def netOut (f : N.Flow) (v : V) : ℤ :=
  (∑ w, (f v w : ℤ)) - (∑ u, (f u v : ℤ))

/-- Value of a flow `f`: net outflow from the source `N.s`. -/
def value (f : N.Flow) : ℤ := f.netOut N.s

@[simp]
theorem value_zero : (Flow.zero N).value = 0 := by
  simp [value, netOut]

theorem netOut_eq_zero (f : N.Flow) {v : V} (hvs : v ≠ N.s) (hvt : v ≠ N.t) :
    f.netOut v = 0 := by
  unfold netOut
  have h := congrArg (Nat.cast (R := ℤ)) (f.conserve v hvs hvt)
  rw [Nat.cast_sum, Nat.cast_sum] at h
  omega

theorem netOut_eq_sum_sub (f : N.Flow) (u : V) :
    f.netOut u = ∑ v, ((f u v : ℤ) - (f v u : ℤ)) := by
  rw [netOut, Finset.sum_sub_distrib]

/-- If source and sink coincide, every flow has value `0`: conservation holds at every other
vertex and net outflows sum to `0`. -/
theorem value_eq_zero_of_s_eq_t (f : N.Flow) (hst : N.s = N.t) : f.value = 0 := by
  have htot : ∑ v, f.netOut v = 0 := by
    simp only [netOut, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact sub_self _
  rw [Finset.sum_eq_single N.s (fun v _ hvs => f.netOut_eq_zero hvs (hst ▸ hvs))
    (fun h => absurd (Finset.mem_univ _) h)] at htot
  exact htot

/-- A feasible flow `f` is a maximum flow if every feasible flow on `N` has value at most
`f.value`. -/
def IsMaxFlow (f : N.Flow) : Prop :=
  ∀ g : N.Flow, g.value ≤ f.value

theorem value_nonneg_of_isMaxFlow {f : N.Flow} (hf : f.IsMaxFlow) : 0 ≤ f.value := by
  simpa using hf (Flow.zero N)

private theorem sum_univ_eq_add_sdiff [DecidableEq V] (S : Finset V) (g : V → ℤ) :
    ∑ v, g v = (∑ v ∈ S, g v) + ∑ v ∈ Finset.univ \ S, g v := by
  rw [← Finset.sum_union disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ S)]

/-- **Net-flow-across-cut lemma** ([FordFulkerson1962], Chapter I, Section 4, Lemma 4.1; [CLRS2009],
Lemma 26.4, p. 721): for every feasible flow `f` and `s`-`t` cut `S`, `f.value` equals the total
flow leaving `S` minus the total flow entering `S`. -/
theorem value_eq_netFlow_across_cut [DecidableEq V] (f : N.Flow) {S : Finset V} (hS : N.IsCut S) :
    f.value =
      (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f u v : ℤ)) -
        (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f v u : ℤ)) := by
  have hval : f.value = ∑ u ∈ S, f.netOut u := by
    symm
    exact Finset.sum_eq_single N.s (fun u hu hus => f.netOut_eq_zero hus (fun h => hS.2 (h ▸ hu)))
      (fun hs => absurd hS.1 hs)
  simp only [hval, netOut, Finset.sum_sub_distrib, sum_univ_eq_add_sdiff S, Finset.sum_add_distrib]
  have hcomm : (∑ u ∈ S, ∑ v ∈ S, (f v u : ℤ)) = ∑ u ∈ S, ∑ v ∈ S, (f u v : ℤ) :=
    Finset.sum_comm
  omega

/-- **Weak duality** ([FordFulkerson1956], p. 400; [CLRS2009], Corollary 26.5, p. 723): the value
of any feasible flow is bounded above by the capacity of any `s`-`t` cut. -/
theorem value_le_cutCapacity [DecidableEq V] (f : N.Flow) {S : Finset V} (hS : N.IsCut S) :
    f.value ≤ (N.cutCapacity S : ℤ) := by
  rw [f.value_eq_netFlow_across_cut hS]
  have hle : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f u v : ℤ) ≤
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (N.cap u v : ℤ) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      have := f.le_cap u v
      omega
  have hnonneg : 0 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f v u : ℤ) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by omega
  have hcast : (N.cutCapacity S : ℤ) = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (N.cap u v : ℤ) := by
    simp only [cutCapacity, Nat.cast_sum]
  omega

/-- Every feasible flow has value bounded above by the outgoing capacity of `{N.s}`. -/
theorem value_le_source_outCap [DecidableEq V] (f : N.Flow) :
    f.value ≤ (N.cutCapacity {N.s} : ℤ) := by
  by_cases hst : N.s = N.t
  · rw [f.value_eq_zero_of_s_eq_t hst]
    exact Int.natCast_nonneg _
  · exact f.value_le_cutCapacity ⟨Finset.mem_singleton_self N.s, by simp [Ne.symm hst]⟩

/-- Residual capacity of directed pair `(u, v)` with respect to `f`: unused forward capacity
`N.cap u v - f u v` plus cancellable reverse flow `f v u`. -/
def resCap (f : N.Flow) (u v : V) : ℕ :=
  (N.cap u v - f u v) + f v u

theorem resCap_coe (f : N.Flow) (u v : V) :
    (f.resCap u v : ℤ) = (N.cap u v : ℤ) - ((f u v : ℤ) - (f v u : ℤ)) := by
  unfold resCap
  have h := f.le_cap u v
  omega

theorem resCap_le_cap_add_cap (f : N.Flow) (u v : V) :
    f.resCap u v ≤ N.cap u v + N.cap v u := by
  unfold resCap
  have h := f.le_cap v u
  omega

/-- A simple residual `s`-`t` augmenting path for `f`: a duplicate-free vertex walk from `N.s` to
`N.t` whose consecutive arcs all have positive residual capacity. -/
def IsAugmentingPath (f : N.Flow) (p : List V) : Prop :=
  p.Nodup ∧ p.head? = some N.s ∧ p.getLast? = some N.t ∧
    ∀ e ∈ p.consecutivePairs, 0 < f.resCap e.1 e.2

theorem IsAugmentingPath.nodup {f : N.Flow} {p : List V} (hp : f.IsAugmentingPath p) :
    p.Nodup :=
  let ⟨h, _, _, _⟩ := hp; h

theorem IsAugmentingPath.head? {f : N.Flow} {p : List V} (hp : f.IsAugmentingPath p) :
    p.head? = some N.s :=
  let ⟨_, h, _, _⟩ := hp; h

theorem IsAugmentingPath.getLast? {f : N.Flow} {p : List V} (hp : f.IsAugmentingPath p) :
    p.getLast? = some N.t :=
  let ⟨_, _, h, _⟩ := hp; h

theorem IsAugmentingPath.pos_resCap {f : N.Flow} {p : List V} (hp : f.IsAugmentingPath p)
    {e : V × V} (he : e ∈ p.consecutivePairs) : 0 < f.resCap e.1 e.2 :=
  let ⟨_, _, _, h⟩ := hp; h e he

instance instDecidableIsAugmentingPath [DecidableEq V] (f : N.Flow) (p : List V) :
    Decidable (f.IsAugmentingPath p) := by
  unfold IsAugmentingPath
  infer_instance

/-- Bottleneck residual capacity along vertex list `p` (`0` when `p.consecutivePairs` is empty). -/
def bottleneck (f : N.Flow) (p : List V) : ℕ :=
  match p.consecutivePairs with
  | [] => 0
  | e :: es => es.foldl (fun acc b => min acc (f.resCap b.1 b.2)) (f.resCap e.1 e.2)

private theorem bottleneck_eq_min (f : N.Flow) {p : List V} (hp : p.consecutivePairs ≠ []) :
    f.bottleneck p = (p.consecutivePairs.map fun e => f.resCap e.1 e.2).min
      (fun h => hp (List.map_eq_nil_iff.mp h)) := by
  unfold bottleneck
  revert hp
  cases p.consecutivePairs with
  | nil => exact fun hp => (hp rfl).elim
  | cons e es =>
    intro _
    exact (List.foldl_map (f := fun b : V × V => f.resCap b.1 b.2) (g := min)).symm

theorem bottleneck_le_resCap (f : N.Flow) {p : List V} {e : V × V} (he : e ∈ p.consecutivePairs) :
    f.bottleneck p ≤ f.resCap e.1 e.2 := by
  rw [bottleneck_eq_min f (List.ne_nil_of_mem he)]
  exact List.min_le_of_mem (List.mem_map_of_mem he)

theorem exists_mem_pathArcs_resCap_eq_bottleneck (f : N.Flow) {p : List V}
    (hp : p.consecutivePairs ≠ []) :
    ∃ e ∈ p.consecutivePairs, f.resCap e.1 e.2 = f.bottleneck p := by
  rw [bottleneck_eq_min f hp]
  exact List.mem_map.mp (List.min_mem _)

theorem bottleneck_pos (f : N.Flow) (hst : N.s ≠ N.t) {p : List V} (hp : f.IsAugmentingPath p) :
    0 < f.bottleneck p := by
  obtain ⟨_, hs, ht, hpos⟩ := hp
  have hne := List.consecutivePairs_ne_nil_of_head?_ne_getLast? hst hs ht
  obtain ⟨e, he, heq⟩ := f.exists_mem_pathArcs_resCap_eq_bottleneck hne
  rw [← heq]
  exact hpos e he

/-- Pointwise arc-flow update pushing `δ` units along simple path `p` (cancelling reverse flow
first before adding forward flow). -/
def augmentFun [DecidableEq V] (f : N.Flow) (p : List V) (δ : ℕ) (u v : V) : ℕ :=
  if (u, v) ∈ p.consecutivePairs then
    f u v + (δ - min δ (f v u))
  else if (v, u) ∈ p.consecutivePairs then
    f u v - min δ (f u v)
  else
    f u v

private theorem augmentFun_sub_eq [DecidableEq V] (f : N.Flow) {p : List V} (hp : p.Nodup)
    (δ : ℕ) (u v : V) :
    (f.augmentFun p δ u v : ℤ) - (f.augmentFun p δ v u : ℤ) =
      ((f u v : ℤ) - (f v u : ℤ)) +
        (δ : ℤ) * ((if (u, v) ∈ p.consecutivePairs then 1 else 0) -
          (if (v, u) ∈ p.consecutivePairs then 1 else 0)) := by
  unfold augmentFun
  by_cases huv : (u, v) ∈ p.consecutivePairs
  · have hvu : (v, u) ∉ p.consecutivePairs := List.not_swap_mem_consecutivePairs hp huv
    simp only [huv, hvu, ↓reduceIte]
    omega
  · by_cases hvu : (v, u) ∈ p.consecutivePairs
    · simp only [huv, hvu, ↓reduceIte]
      omega
    · simp [huv, hvu]

/-- Push `δ` units of flow along a simple `s`-`t` path `p` when `δ ≤ f.resCap e.1 e.2` on every
arc of `p`. -/
def augment [DecidableEq V] (f : N.Flow) (p : List V) (hp : p.Nodup)
    (hs : p.head? = some N.s) (ht : p.getLast? = some N.t) (δ : ℕ)
    (hδ : ∀ e ∈ p.consecutivePairs, δ ≤ f.resCap e.1 e.2) : N.Flow where
  toFun := f.augmentFun p δ
  le_cap u v := by
    unfold augmentFun
    split_ifs with huv hvu
    · have hres : δ ≤ f.resCap u v := hδ (u, v) huv
      unfold resCap at hres
      have hcap := f.le_cap u v
      omega
    · exact le_trans (Nat.sub_le _ _) (f.le_cap u v)
    · exact f.le_cap u v
  conserve v hvs hvt := by
    have hsum : (∑ w : V, ((f.augmentFun p δ v w : ℤ) - (f.augmentFun p δ w v : ℤ))) = 0 := by
      simp only [f.augmentFun_sub_eq hp δ v]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pathArcs_sign hp hs ht v,
        ← f.netOut_eq_sum_sub v, f.netOut_eq_zero hvs hvt]
      have hsv : N.s ≠ v := hvs.symm
      have htv : N.t ≠ v := hvt.symm
      simp [hsv, htv]
    rw [Finset.sum_sub_distrib] at hsum
    have heq : ((∑ u : V, f.augmentFun p δ u v : ℕ) : ℤ) =
        ((∑ w : V, f.augmentFun p δ v w : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Nat.cast_sum]
      omega
    exact Int.ofNat.inj heq

theorem value_augment [DecidableEq V] (f : N.Flow) (hst : N.s ≠ N.t) {p : List V}
    (hp : p.Nodup) (hs : p.head? = some N.s) (ht : p.getLast? = some N.t) (δ : ℕ)
    (hδ : ∀ e ∈ p.consecutivePairs, δ ≤ f.resCap e.1 e.2) :
    (f.augment p hp hs ht δ hδ).value = f.value + (δ : ℤ) := by
  have hts : N.t ≠ N.s := hst.symm
  rw [value, netOut_eq_sum_sub]
  change ∑ v : V, ((f.augmentFun p δ N.s v : ℤ) - (f.augmentFun p δ v N.s : ℤ)) =
    f.value + (δ : ℤ)
  simp only [f.augmentFun_sub_eq hp δ N.s]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pathArcs_sign hp hs ht N.s]
  have hbase : (∑ x : V, ((f N.s x : ℤ) - (f x N.s : ℤ))) = f.value :=
    (f.netOut_eq_sum_sub N.s).symm
  rw [hbase]
  simp [hts]

theorem resCap_augment [DecidableEq V] (f : N.Flow) {p : List V}
    (hp : p.Nodup) (hs : p.head? = some N.s) (ht : p.getLast? = some N.t) (δ : ℕ)
    (hδ : ∀ e ∈ p.consecutivePairs, δ ≤ f.resCap e.1 e.2) (u v : V) :
    (f.augment p hp hs ht δ hδ).resCap u v =
      if (u, v) ∈ p.consecutivePairs then f.resCap u v - δ
      else if (v, u) ∈ p.consecutivePairs then f.resCap u v + δ
      else f.resCap u v := by
  have hcoe₁ := (f.augment p hp hs ht δ hδ).resCap_coe u v
  have hcoe₂ := f.resCap_coe u v
  have hdiff := f.augmentFun_sub_eq hp δ u v
  change ((f.augment p hp hs ht δ hδ).resCap u v : ℤ) =
    (N.cap u v : ℤ) - ((f.augmentFun p δ u v : ℤ) - (f.augmentFun p δ v u : ℤ)) at hcoe₁
  by_cases huv : (u, v) ∈ p.consecutivePairs
  · have hvu : (v, u) ∉ p.consecutivePairs := List.not_swap_mem_consecutivePairs hp huv
    have hle := hδ (u, v) huv
    simp only [huv, hvu, ↓reduceIte] at hdiff ⊢
    omega
  · by_cases hvu : (v, u) ∈ p.consecutivePairs <;>
      simp only [huv, hvu, ↓reduceIte] at hdiff ⊢ <;> omega

/-- Bottleneck augmentation along an augmenting path `p`. -/
def augmentByBottleneck [DecidableEq V] (f : N.Flow) (p : List V)
    (hp : f.IsAugmentingPath p) : N.Flow :=
  f.augment p hp.nodup hp.head? hp.getLast? (f.bottleneck p) (fun _ he => f.bottleneck_le_resCap he)

theorem value_augmentByBottleneck [DecidableEq V] (f : N.Flow) (hst : N.s ≠ N.t) {p : List V}
    (hp : f.IsAugmentingPath p) :
    (f.augmentByBottleneck p hp).value = f.value + (f.bottleneck p : ℤ) :=
  f.value_augment hst hp.nodup hp.head? hp.getLast? (f.bottleneck p)
    (fun _ he => f.bottleneck_le_resCap he)

theorem lt_value_augmentByBottleneck [DecidableEq V] (f : N.Flow) (hst : N.s ≠ N.t) {p : List V}
    (hp : f.IsAugmentingPath p) :
    f.value < (f.augmentByBottleneck p hp).value := by
  rw [f.value_augmentByBottleneck hst hp]
  have hpos := f.bottleneck_pos hst hp
  omega

/-- Residual reachability: `v` is reachable from `u` via positive-residual-capacity arcs. -/
def ResReachable (f : N.Flow) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => 0 < f.resCap x y) u v

theorem exists_augmentingPath_iff_resReachable (f : N.Flow) :
    (∃ p, f.IsAugmentingPath p) ↔ f.ResReachable N.s N.t := by
  constructor
  · rintro ⟨p, _, hs, ht, harcs⟩
    exact reflTransGen_of_pathArcs hs ht harcs
  · intro hreach
    obtain ⟨p, hnd, hs, ht, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
    exact ⟨p, hnd, hs, ht, harcs⟩

/-- Residual-reachability cut associated with a flow `f`: all vertices reachable from `N.s` along
positive-residual-capacity arcs. -/
noncomputable def reachableCut (f : N.Flow) : Finset V :=
  open scoped Classical in
  Finset.univ.filter fun v => f.ResReachable N.s v

theorem mem_reachableCut_iff (f : N.Flow) (v : V) :
    v ∈ f.reachableCut ↔ f.ResReachable N.s v := by
  classical
  simp [reachableCut]

theorem reachableCut_isCut (f : N.Flow) (hno : ¬ ∃ p, f.IsAugmentingPath p) :
    N.IsCut f.reachableCut := by
  refine ⟨(f.mem_reachableCut_iff N.s).mpr .refl, ?_⟩
  rw [f.mem_reachableCut_iff, ← f.exists_augmentingPath_iff_resReachable]
  exact hno

/-- A flow with no residual capacity from a cut `S` to its complement saturates every arc leaving
`S` and carries nothing into `S`, so its value is `N.cutCapacity S`. -/
theorem value_eq_cutCapacity_of_resCap_eq_zero [DecidableEq V] (f : N.Flow) {S : Finset V}
    (hS : N.IsCut S) (h0 : ∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f.resCap u v = 0) :
    f.value = (N.cutCapacity S : ℤ) := by
  rw [f.value_eq_netFlow_across_cut hS]
  have hsat : ∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f u v = N.cap u v ∧ f v u = 0 := by
    intro u hu v hv
    have hz := h0 u hu v hv
    unfold resCap at hz
    have hle := f.le_cap u v
    omega
  have hfwd : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f u v : ℤ)) =
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (N.cap u v : ℤ) :=
    Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
      rw [(hsat u hu v hv).1]
  have hbwd : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f v u : ℤ)) = 0 :=
    Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
      simp [(hsat u hu v hv).2]
  rw [hfwd, hbwd, sub_zero]
  simp only [cutCapacity, Nat.cast_sum]

theorem value_eq_cutCapacity_reachableCut [DecidableEq V] (f : N.Flow)
    (hno : ¬ ∃ p, f.IsAugmentingPath p) :
    f.value = (N.cutCapacity f.reachableCut : ℤ) := by
  refine f.value_eq_cutCapacity_of_resCap_eq_zero (f.reachableCut_isCut hno) fun u hu v hv => ?_
  rw [Finset.mem_sdiff, f.mem_reachableCut_iff] at hv
  by_contra hpos
  exact hv.2 (((f.mem_reachableCut_iff u).mp hu).tail (Nat.pos_of_ne_zero hpos))

/-- **Ford–Fulkerson augmenting-path characterization** ([FordFulkerson1956], Theorem 1,
pp. 400–402; [CLRS2009], Theorem 26.6, p. 723, `(1) ↔ (2)`): when `N.s ≠ N.t`, a feasible flow `f`
is a maximum flow if and only if it admits no residual `s`-`t` augmenting path. -/
theorem isMaxFlow_iff_not_exists_augmentingPath (f : N.Flow) (hst : N.s ≠ N.t) :
    f.IsMaxFlow ↔ ¬ ∃ p, f.IsAugmentingPath p := by
  classical
  constructor
  · rintro hf ⟨p, hp⟩
    have hlt := f.lt_value_augmentByBottleneck hst hp
    have hle := hf (f.augmentByBottleneck p hp)
    omega
  · intro hno g
    rw [f.value_eq_cutCapacity_reachableCut hno]
    exact g.value_le_cutCapacity (f.reachableCut_isCut hno)

/-- **Ford–Fulkerson strong-duality characterization** ([FordFulkerson1956], Theorem 1,
pp. 400–402; [CLRS2009], Theorem 26.6, p. 723, `(1) ↔ (3)`): when `N.s ≠ N.t`, a feasible flow `f`
is a maximum flow if and only if `f.value` equals the capacity of some `s`-`t` cut `S` (which is
then automatically a minimum `s`-`t` cut). -/
theorem isMaxFlow_iff_exists_cut_value_eq [DecidableEq V] (f : N.Flow) (hst : N.s ≠ N.t) :
    f.IsMaxFlow ↔ ∃ S, N.IsCut S ∧ f.value = (N.cutCapacity S : ℤ) := by
  constructor
  · intro hf
    have hno := (f.isMaxFlow_iff_not_exists_augmentingPath hst).mp hf
    exact ⟨f.reachableCut, f.reachableCut_isCut hno, f.value_eq_cutCapacity_reachableCut hno⟩
  · rintro ⟨S, hS, hval⟩ g
    rw [hval]
    exact g.value_le_cutCapacity hS

theorem isMinCut_of_value_eq_cutCapacity [DecidableEq V] (f : N.Flow) {S : Finset V}
    (hS : N.IsCut S) (hval : f.value = (N.cutCapacity S : ℤ)) : N.IsMinCut S := by
  refine ⟨hS, fun T hT => ?_⟩
  have hle := f.value_le_cutCapacity hT
  omega

end Flow

/-- **Existence of an integral maximum flow and minimum `s`-`t` cut** ([FordFulkerson1956],
Theorem 1, pp. 400–402; [FordFulkerson1962], Chapter I, Theorem 5.1 & Integrity Theorem 8.1):
every finite integral network `N` with `N.s ≠ N.t` admits an integral feasible flow `f` and an
`s`-`t` cut `S` such that `f` is a maximum flow, `S` is a minimum `s`-`t` cut, and
`f.value = N.cutCapacity S`. -/
theorem exists_maxFlow_eq_minCut [DecidableEq V] (hst : N.s ≠ N.t) :
    ∃ (f : N.Flow) (S : Finset V),
      f.IsMaxFlow ∧ N.IsMinCut S ∧ f.value = (N.cutCapacity S : ℤ) := by
  have hstep : ∀ k : ℕ, ∀ f : N.Flow,
      ((N.cutCapacity {N.s} : ℤ) - f.value).toNat ≤ k →
      ∃ g : N.Flow, ¬ ∃ p, g.IsAugmentingPath p := by
    intro k
    induction k with
    | zero =>
      intro f hk
      by_cases haug : ∃ p, f.IsAugmentingPath p
      · obtain ⟨p, hp⟩ := haug
        have hlt := f.lt_value_augmentByBottleneck hst hp
        have hcap := (f.augmentByBottleneck p hp).value_le_source_outCap
        omega
      · exact ⟨f, haug⟩
    | succ k ih =>
      intro f hk
      by_cases haug : ∃ p, f.IsAugmentingPath p
      · obtain ⟨p, hp⟩ := haug
        let f' := f.augmentByBottleneck p hp
        have hlt : f.value < f'.value := f.lt_value_augmentByBottleneck hst hp
        have hcap : f'.value ≤ (N.cutCapacity {N.s} : ℤ) := f'.value_le_source_outCap
        exact ih f' (by omega)
      · exact ⟨f, haug⟩
  obtain ⟨f, hno⟩ := hstep (N.cutCapacity {N.s}) (Flow.zero N) (by simp)
  have hcut := f.reachableCut_isCut hno
  have hval := f.value_eq_cutCapacity_reachableCut hno
  exact ⟨f, f.reachableCut, (f.isMaxFlow_iff_not_exists_augmentingPath hst).mpr hno,
    f.isMinCut_of_value_eq_cutCapacity hcut hval, hval⟩

end CutsAndFlows

/-! ### Equivalence transport of networks, flows, and cuts -/

section Reindex

variable {V W : Type*}

/-- Transport a directed flow network `N : Network V` across a vertex equivalence `e : V ≃ W`. -/
def reindex (e : V ≃ W) (N : Network V) : Network W where
  cap x y := N.cap (e.symm x) (e.symm y)
  s := e N.s
  t := e N.t

/-- Push a feasible flow `f : N.Flow` forward along `e : V ≃ W`. -/
def Flow.reindex [Fintype V] [Fintype W] (e : V ≃ W) {N : Network V}
    (f : N.Flow) : (N.reindex e).Flow where
  toFun x y := f (e.symm x) (e.symm y)
  le_cap x y := f.le_cap (e.symm x) (e.symm y)
  conserve x hxs hxt := by
    have hxs' : e.symm x ≠ N.s := fun h => hxs (by simpa [Network.reindex] using congrArg e h)
    have hxt' : e.symm x ≠ N.t := fun h => hxt (by simpa [Network.reindex] using congrArg e h)
    rw [e.symm.sum_comp (fun v => f (e.symm x) v), e.symm.sum_comp (fun u => f u (e.symm x))]
    exact f.conserve (e.symm x) hxs' hxt'

/-- Pull a feasible flow `g : (N.reindex e).Flow` back to `N.Flow`. -/
def Flow.ofReindex [Fintype V] [Fintype W] (e : V ≃ W) {N : Network V}
    (g : (N.reindex e).Flow) : N.Flow where
  toFun u v := g (e u) (e v)
  le_cap u v := by simpa [Network.reindex] using g.le_cap (e u) (e v)
  conserve u hus hut := by
    have hus' : e u ≠ (N.reindex e).s := fun h => hus (e.injective h)
    have hut' : e u ≠ (N.reindex e).t := fun h => hut (e.injective h)
    rw [e.sum_comp (fun y => g (e u) y), e.sum_comp (fun x => g x (e u))]
    exact g.conserve (e u) hus' hut'

@[simp]
theorem Flow.value_reindex [Fintype V] [Fintype W] (e : V ≃ W) {N : Network V}
    (f : N.Flow) : (f.reindex e).value = f.value := by
  simp only [Flow.value, Flow.netOut, Network.reindex, Flow.reindex, Equiv.symm_apply_apply]
  change (∑ y : W, (f N.s (e.symm y) : ℤ)) - (∑ y : W, (f (e.symm y) N.s : ℤ)) = _
  rw [e.symm.sum_comp (fun v => (f N.s v : ℤ)), e.symm.sum_comp (fun u => (f u N.s : ℤ))]

@[simp]
theorem Flow.value_ofReindex [Fintype V] [Fintype W] (e : V ≃ W) {N : Network V}
    (g : (N.reindex e).Flow) : (g.ofReindex e).value = g.value := by
  simp only [Flow.value, Flow.netOut, Network.reindex, Flow.ofReindex]
  change (∑ v : V, (g (e N.s) (e v) : ℤ)) - (∑ v : V, (g (e v) (e N.s) : ℤ)) = _
  rw [e.sum_comp (fun y => (g (e N.s) y : ℤ)), e.sum_comp (fun x => (g x (e N.s) : ℤ))]

theorem Flow.isMaxFlow_ofReindex [Fintype V] [Fintype W] (e : V ≃ W) {N : Network V}
    {g : (N.reindex e).Flow} (hg : g.IsMaxFlow) : (g.ofReindex e).IsMaxFlow := by
  intro f
  rw [Flow.value_ofReindex, ← f.value_reindex e]
  exact hg (f.reindex e)

/-- Pull an `s`-`t` cut `S : Finset W` of `N.reindex e` back to `Finset V`. -/
def cutOfReindex [Fintype V] [DecidableEq W] (e : V ≃ W)
    (S : Finset W) : Finset V :=
  Finset.univ.filter fun u => e u ∈ S

theorem isCut_cutOfReindex [Fintype V] [DecidableEq W] (e : V ≃ W) {N : Network V}
    {S : Finset W} (hS : (N.reindex e).IsCut S) : N.IsCut (cutOfReindex e S) := by
  simpa [IsCut, cutOfReindex, reindex] using hS

theorem cutCapacity_cutOfReindex [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (N : Network V) (S : Finset W) :
    N.cutCapacity (cutOfReindex e S) = (N.reindex e).cutCapacity S := by
  have hcut : cutOfReindex e S = S.map e.symm.toEmbedding := by
    ext u
    simp [cutOfReindex, Finset.mem_map_equiv]
  have hsdiff : Finset.univ \ cutOfReindex e S = (Finset.univ \ S).map e.symm.toEmbedding := by
    ext v
    simp [cutOfReindex, Finset.mem_map_equiv]
  rw [cutCapacity, hsdiff, hcut]
  simp [cutCapacity, reindex, Finset.sum_map]

theorem isMinCut_cutOfReindex [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) {N : Network V} {S : Finset W} (hS : (N.reindex e).IsMinCut S) :
    N.IsMinCut (cutOfReindex e S) := by
  refine ⟨isCut_cutOfReindex e hS.1, fun T hT => ?_⟩
  have hT' : (N.reindex e).IsCut (T.map e.toEmbedding) := by
    simpa [IsCut, reindex, Finset.mem_map_equiv] using hT
  have hround : cutOfReindex e (T.map e.toEmbedding) = T := by
    ext x
    simp [cutOfReindex]
  simpa only [← cutCapacity_cutOfReindex e N, hround] using hS.2 _ hT'

end Reindex

end Network

end Cslib.Algorithms.Lean.MaxFlow

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Path Decomposition of Integral Flows

Decomposes a feasible integral `s`-`t` flow on a `Cslib.Algorithms.Lean.MaxFlow.Network` into
simple `s`-`t` paths along positive-flow arcs: a flow of value `k` contains `k`
simple `s`-`t` paths such that each arc `(u, v)` lies on at most `f u v` of them. The remaining
flow is a circulation and is not recorded; this is the path half of the classical flow
decomposition. Also provides cancellation of antiparallel flow, which keeps the value and leaves
positive flow on at most one arc of each antiparallel pair. These are the ingredients for deriving
Menger's theorem from the integral max-flow/min-cut theorem
(`CslibFrontier.Algorithms.Lean.MaxFlow.Menger`).

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.IsFlowPath`: a simple `s`-`t` path along
  positive-flow arcs.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.cancel`: cancellation of antiparallel flow.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.exists_isFlowPath`: a flow of positive value has a
  flow path.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.exists_flowPaths`: flow decomposition into paths.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value_cancel`,
  `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.cancel_eq_zero_or`: cancellation keeps the value and
  removes antiparallel flow.
-/


namespace Cslib.Algorithms.Lean.MaxFlow

namespace Network

variable {V : Type*} [Fintype V] {N : Network V}

namespace Flow

/-- `p` is a simple `s`-`t` path of `N` along arcs carrying positive flow `f`. -/
def IsFlowPath (f : N.Flow) (p : List V) : Prop :=
  p.Nodup ∧ p.head? = some N.s ∧ p.getLast? = some N.t ∧ ∀ e ∈ p.consecutivePairs, 0 < f e.1 e.2

/-- Net outflow at `v` after subtracting one unit along a simple `s`–`t` flow path `p`. -/
private theorem netOut_subPath_sum [DecidableEq V] (f : N.Flow) {p : List V} (hp : f.IsFlowPath p)
    (v : V) :
    (∑ w : V, (((if (v, w) ∈ p.consecutivePairs then f v w - 1 else f v w : ℕ) : ℤ) -
        ((if (w, v) ∈ p.consecutivePairs then f w v - 1 else f w v : ℕ) : ℤ))) =
      f.netOut v - ((if N.s = v then 1 else 0) - (if N.t = v then 1 else 0)) := by
  obtain ⟨hnd, hs, ht, hpos⟩ := hp
  have hsub : ∀ u w : V,
      ((if (u, w) ∈ p.consecutivePairs then f u w - 1 else f u w : ℕ) : ℤ) =
        (f u w : ℤ) - (if (u, w) ∈ p.consecutivePairs then 1 else 0) := fun u w => by
    split_ifs with h
    · have : 0 < f u w := hpos (u, w) h
      omega
    · simp
  simp only [hsub]
  have hsplit : ∀ w : V,
      ((f v w : ℤ) - (if (v, w) ∈ p.consecutivePairs then 1 else 0)) -
          ((f w v : ℤ) - (if (w, v) ∈ p.consecutivePairs then 1 else 0)) =
        ((f v w : ℤ) - (f w v : ℤ)) -
          ((if (v, w) ∈ p.consecutivePairs then (1 : ℤ) else 0) -
            (if (w, v) ∈ p.consecutivePairs then (1 : ℤ) else 0)) := fun _ => by omega
  rw [Finset.sum_congr rfl fun w _ => hsplit w, Finset.sum_sub_distrib,
    sum_pathArcs_sign hnd hs ht v, ← f.netOut_eq_sum_sub v]

/-- Remove one unit of flow along a simple `s`-`t` path of positive-flow arcs. -/
private def subPath [DecidableEq V] (f : N.Flow) (p : List V) (hp : f.IsFlowPath p) : N.Flow where
  toFun u v := if (u, v) ∈ p.consecutivePairs then f u v - 1 else f u v
  le_cap u v := by
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (f.le_cap u v)
    · exact f.le_cap u v
  conserve v hvs hvt := by
    have hsum := f.netOut_subPath_sum hp v
    rw [f.netOut_eq_zero hvs hvt, ite_eq_right hvs.symm, ite_eq_right hvt.symm,
      Finset.sum_sub_distrib] at hsum
    have heq : ((∑ u : V, (if (u, v) ∈ p.consecutivePairs then f u v - 1 else f u v) : ℕ) : ℤ) =
        ((∑ w : V, (if (v, w) ∈ p.consecutivePairs then f v w - 1 else f v w) : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Nat.cast_sum]; omega
    exact Int.ofNat.inj heq

private theorem value_subPath [DecidableEq V] (f : N.Flow) (hst : N.s ≠ N.t) (p : List V)
    (hp : f.IsFlowPath p) : (f.subPath p hp).value = f.value - 1 := by
  rw [value, netOut_eq_sum_sub]
  change (∑ w : V, (((if (N.s, w) ∈ p.consecutivePairs then f N.s w - 1 else f N.s w : ℕ) : ℤ) -
      ((if (w, N.s) ∈ p.consecutivePairs then f w N.s - 1 else f w N.s : ℕ) : ℤ))) = _
  rw [f.netOut_subPath_sum hp N.s, ite_eq_left rfl, ite_eq_right hst.symm, sub_zero, value]

/-- **A flow of positive value has a flow path.** If `f.value > 0`, some simple `s`-`t` path
uses only arcs with positive flow. -/
theorem exists_isFlowPath (f : N.Flow) (hpos : 0 < f.value) : ∃ p, f.IsFlowPath p := by
  classical
  by_cases hreach : Relation.ReflTransGen (fun x y => 0 < f x y) N.s N.t
  · obtain ⟨p, hnd, hs, ht, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
    exact ⟨p, hnd, hs, ht, harcs⟩
  · exfalso
    let R : Finset V :=
      Finset.univ.filter fun v => Relation.ReflTransGen (fun x y => 0 < f x y) N.s v
    have hR : N.IsCut R := ⟨by simp [R, Relation.ReflTransGen.refl], by simpa [R] using hreach⟩
    have hval := f.value_eq_netFlow_across_cut hR
    have hzero : ∀ u ∈ R, ∀ v ∈ Finset.univ \ R, f u v = 0 := fun u hu v hv => by
      by_contra h
      exact (Finset.mem_sdiff.mp hv).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hu).2.tail (by omega)⟩)
    have hout : (∑ u ∈ R, ∑ v ∈ Finset.univ \ R, (f u v : ℤ)) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by simp [hzero u hu v hv]
    have hin : 0 ≤ ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, (f v u : ℤ) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by omega
    omega

/-- **Flow decomposition into paths** (path part of the classical flow decomposition):
a feasible integral flow `f` of value `k` contains `k` simple `s`-`t` paths along positive-flow
arcs such that every arc `(u, v)` lies on at most `f u v` of them. (The remaining flow consists of
circulations, which are not recorded. If `N.s = N.t`, then `k = 0`.) -/
theorem exists_flowPaths [DecidableEq V] (f : N.Flow) :
    ∃ P : Fin f.value.toNat → List V, (∀ i, f.IsFlowPath (P i)) ∧
      ∀ u v, (Finset.univ.filter fun i => (u, v) ∈ List.consecutivePairs (P i)).card ≤ f u v := by
  suffices h : ∀ k : ℕ, ∀ f : N.Flow, f.value.toNat = k →
      ∃ P : Fin k → List V, (∀ i, f.IsFlowPath (P i)) ∧
        ∀ u v, (Finset.univ.filter fun i => (u, v) ∈ List.consecutivePairs (P i)).card ≤ f u v from
    h _ f rfl
  intro k
  induction k with
  | zero =>
    intro f _
    exact ⟨Fin.elim0, fun i => i.elim0, fun u v => by simp⟩
  | succ k ih =>
    intro f hk
    have hpos : 0 < f.value := by omega
    have hst : N.s ≠ N.t := fun h => by
      rw [f.value_eq_zero_of_s_eq_t h] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨p, hp⟩ := f.exists_isFlowPath hpos
    let g := f.subPath p hp
    have hg : g.value.toNat = k := by
      have := f.value_subPath hst p hp
      change (f.subPath p hp).value.toNat = k
      omega
    obtain ⟨P, hP, hcount⟩ := ih g hg
    have hle : ∀ u v, g u v ≤ f u v := fun u v => by
      dsimp only [g, subPath]
      split_ifs <;> omega
    refine ⟨Fin.cons p P, fun i => ?_, fun u v => ?_⟩
    · refine Fin.cases hp (fun j => ?_) i
      obtain ⟨hnd, hs, ht, harcs⟩ := hP j
      refine ⟨hnd, hs, ht, fun e he => lt_of_lt_of_le (harcs e he) (hle e.1 e.2)⟩
    · have hsplit : (Finset.univ.filter fun i : Fin (k + 1) =>
          (u, v) ∈ List.consecutivePairs ((Fin.cons p P : Fin (k + 1) → List V) i)).card =
          (if (u, v) ∈ p.consecutivePairs then 1 else 0) +
            (Finset.univ.filter fun j : Fin k => (u, v) ∈ List.consecutivePairs (P j)).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hsplit]
      have hc := hcount u v
      dsimp only [g, subPath] at hc
      split_ifs at hc ⊢ with huv
      · have := hp.2.2.2 (u, v) huv
        simp only at this
        omega
      · omega

/-- Cancel antiparallel flow: subtract `min (f u v) (f v u)` from both `f u v` and `f v u`. -/
def cancel (f : N.Flow) : N.Flow where
  toFun u v := f u v - min (f u v) (f v u)
  le_cap u v := le_trans (Nat.sub_le _ _) (f.le_cap u v)
  conserve v hvs hvt := by
    have hc : ∑ u, f u v = ∑ w, f v w := f.conserve v hvs hvt
    have h1 : ∑ u, (f u v - min (f u v) (f v u)) =
        ∑ u, f u v - ∑ u, min (f u v) (f v u) :=
      Finset.sum_tsub_distrib _ fun u _ => min_le_left _ _
    have h2 : ∑ w, (f v w - min (f v w) (f w v)) =
        ∑ w, f v w - ∑ w, min (f v w) (f w v) :=
      Finset.sum_tsub_distrib _ fun w _ => min_le_left _ _
    have h3 : ∑ u, min (f u v) (f v u) = ∑ w, min (f v w) (f w v) :=
      Finset.sum_congr rfl fun u _ => min_comm _ _
    change ∑ u, (f u v - min (f u v) (f v u)) = ∑ w, (f v w - min (f v w) (f w v))
    rw [h1, h2, h3, hc]

theorem cancel_apply (f : N.Flow) (u v : V) : f.cancel u v = f u v - min (f u v) (f v u) := by
  rfl

theorem cancel_le (f : N.Flow) (u v : V) : f.cancel u v ≤ f u v := Nat.sub_le _ _

theorem cancel_eq_zero_or (f : N.Flow) (u v : V) : f.cancel u v = 0 ∨ f.cancel v u = 0 := by
  rw [cancel_apply, cancel_apply]
  omega

@[simp]
theorem value_cancel (f : N.Flow) : f.cancel.value = f.value := by
  have hcast : ∀ u v : V, ((f.cancel u v : ℕ) : ℤ) = (f u v : ℤ) - (min (f u v) (f v u) : ℕ) :=
    fun u v => by rw [cancel_apply]; omega
  have hsym : ∑ w, ((min (f N.s w) (f w N.s) : ℕ) : ℤ) =
      ∑ w, ((min (f w N.s) (f N.s w) : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun w _ => by rw [min_comm]
  simp only [value, netOut, hcast, Finset.sum_sub_distrib]
  omega

end Flow

end Network

end Cslib.Algorithms.Lean.MaxFlow

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/Digraph/Connectivity.lean`)



namespace Digraph
variable {V : Type*}
/-- `p` is a simple directed `s`–`t` path in `G`: a duplicate-free vertex list starting at `s` and
ending at `t` whose consecutive pairs are arcs of `G`. -/
def IsDipath (G : Digraph V) (s t : V) (p : List V) : Prop :=
  p.Nodup ∧ p.head? = some s ∧ p.getLast? = some t ∧ p.IsChain G.Adj


/-- The vertex lists `P i` are pairwise internally disjoint with respect to `s` and `t`: two
distinct lists share no vertex other than `s` and `t`. -/
def InternallyDisjoint {ι : Type*} (s t : V) (P : ι → List V) : Prop :=
  Pairwise fun i j => ∀ v ∈ P i, v ∈ P j → v = s ∨ v = t

/-- `C` is an `s`–`t` arc cut of `G`: every simple directed `s`–`t` path of `G` uses an arc in
`C`. -/
def IsArcCut (G : Digraph V) (s t : V) (C : Finset (V × V)) : Prop :=
  ∀ p, G.IsDipath s t p → ∃ e ∈ p.zip p.tail, e ∈ C


/-- `T` is an `s`–`t` vertex cut of `G`: it avoids `s` and `t`, and every simple directed `s`–`t`
path of `G` visits a vertex of `T`. -/
def IsVertexCut (G : Digraph V) (s t : V) (T : Finset V) : Prop :=
  s ∉ T ∧ t ∉ T ∧ ∀ p, G.IsDipath s t p → ∃ v ∈ p, v ∈ T


end Digraph

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate



namespace Cslib.Algorithms.Lean.MaxFlow
section PathLemmas

variable {V : Type*}

/-- If every list in a family avoids `v` as its head and every arc `(u, v)` lies on at most
`c u v` of the lists, then at most `∑ u, c u v` of the lists visit `v`. -/
private theorem card_filter_mem_le_sum [Fintype V] [DecidableEq V] {k : ℕ} (P : Fin k → List V)
    (v : V) (hhead : ∀ i, (P i).head? ≠ some v) (c : V → V → ℕ)
    (hc : ∀ u, (Finset.univ.filter fun i => (u, v) ∈ (P i).consecutivePairs).card ≤ c u v) :
    (Finset.univ.filter fun i => v ∈ P i).card ≤ ∑ u, c u v :=
  Finset.card_le_sum_of_forall_exists
    (fun u => Finset.univ.filter fun i => (u, v) ∈ (P i).consecutivePairs)
    (fun i hi =>
      (List.exists_mem_consecutivePairs_snd_eq (Finset.mem_filter.mp hi).2 (hhead i)).imp
        fun _ hu => ⟨Finset.mem_univ _, by simp [hu]⟩)
    fun u _ => hc u

end PathLemmas

variable {V : Type*}

/-- The unit-capacity network of `G` with source `s` and sink `t`. -/
private def unitNetwork (G : Digraph V) [DecidableRel G.Adj] (s t : V) : Network V where
  cap u v := if G.Adj u v then 1 else 0
  s := s
  t := t

/-- Vertex splitting of `G`: arcs `(u, true) → (v, false)` of capacity `2` for the arcs of `G`, and
splitting arcs `(v, false) → (v, true)` of capacity `1` for `v ≠ s, t`. -/
private def splitNetwork [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (s t : V) : Network (V × Bool) where
  cap x y :=
    if x.2 = true ∧ y.2 = false ∧ G.Adj x.1 y.1 then 2
    else if x.2 = false ∧ y.2 = true ∧ x.1 = y.1 ∧ x.1 ≠ s ∧ x.1 ≠ t then 1
    else 0
  s := (s, true)
  t := (t, false)

section Split

variable [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {s t : V}

private theorem splitNetwork_cap_tf (u v : V) :
    (splitNetwork G s t).cap (u, true) (v, false) = if G.Adj u v then 2 else 0 := by
  simp [splitNetwork]

private theorem splitNetwork_cap_ft (u v : V) :
    (splitNetwork G s t).cap (u, false) (v, true) =
      if u = v ∧ u ≠ s ∧ u ≠ t then 1 else 0 := by
  simp [splitNetwork]

variable [Fintype V]

private theorem split_flow_eq_zero (f : (splitNetwork G s t).Flow) {x y : V × Bool}
    (h : (splitNetwork G s t).cap x y = 0) : f x y = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ f.le_cap x y)

private theorem split_flow_same (f : (splitNetwork G s t).Flow) (u v : V) (b : Bool) :
    f (u, b) (v, b) = 0 :=
  split_flow_eq_zero f (by cases b <;> simp [splitNetwork])

private theorem split_flow_ft_le (f : (splitNetwork G s t).Flow) (v : V) :
    f (v, false) (v, true) ≤ 1 := by
  have := (splitNetwork_cap_ft (G := G) (s := s) (t := t) v v) ▸ f.le_cap (v, false) (v, true)
  split_ifs at this <;> omega

private theorem split_flow_ft_ne (f : (splitNetwork G s t).Flow) {u v : V}
    (h : ¬ (u = v ∧ u ≠ s ∧ u ≠ t)) :
    f (u, false) (v, true) = 0 :=
  split_flow_eq_zero f (by simp [splitNetwork_cap_ft, h])

private theorem split_flow_tf_zero (f : (splitNetwork G s t).Flow) {u v : V} (h : ¬ G.Adj u v) :
    f (u, true) (v, false) = 0 :=
  split_flow_eq_zero f (by simp [splitNetwork_cap_tf, h])

omit [DecidableEq V] in
private theorem sum_split {M : Type*} [AddCommMonoid M] (g : V × Bool → M) :
    ∑ x, g x = ∑ w, g (w, true) + ∑ w, g (w, false) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_bool _

private theorem split_conserve (f : (splitNetwork G s t).Flow) (v : V) (b : Bool)
    (hs : (v, b) ≠ (s, true)) (ht : (v, b) ≠ (t, false)) :
    ∑ w, f (w, !b) (v, b) = ∑ w, f (v, b) (w, !b) := by
  have hc := f.conserve (v, b) hs ht
  change ∑ x, f x (v, b) = ∑ y, f (v, b) y at hc
  cases b <;> simp only [sum_split, Bool.not_false, Bool.not_true, split_flow_same,
    Finset.sum_const_zero, add_zero, zero_add] at hc ⊢ <;> exact hc

/-- Flow entering the tail copy `(v, false)` all comes from head copies and leaves through the
splitting arc. -/
private theorem split_inflow (f : (splitNetwork G s t).Flow) {v : V} (hvt : v ≠ t) :
    ∑ u, f (u, true) (v, false) = f (v, false) (v, true) := by
  rw [show ∑ u, f (u, true) (v, false) = ∑ w, f (v, false) (w, true) by
    simpa using split_conserve f v false (by simp) (by simp [hvt])]
  exact Finset.sum_eq_single v (fun w _ hw => split_flow_ft_ne f fun h => hw h.1.symm) (by simp)

/-- Flow leaving the head copy `(u, true)` all goes to tail copies and enters through the
splitting arc. -/
private theorem split_outflow (f : (splitNetwork G s t).Flow) {u : V} (hus : u ≠ s) :
    ∑ v, f (u, true) (v, false) = f (u, false) (u, true) := by
  rw [show ∑ v, f (u, true) (v, false) = ∑ w, f (w, false) (u, true) by
    simpa using (split_conserve f u true (by simp [hus]) (by simp)).symm]
  exact Finset.sum_eq_single u (fun w _ hw => split_flow_ft_ne f fun h => hw h.1) (by simp)

/-- Each arc of `G` carries at most one unit, except possibly a direct arc `s → t`. -/
private theorem split_thru (f : (splitNetwork G s t).Flow) (hadj : ¬ G.Adj s t) (u v : V) :
    f (u, true) (v, false) ≤ 1 := by
  by_cases hvt : v = t
  · by_cases hus : u = s
    · rw [hvt, hus, split_flow_tf_zero f hadj]; exact Nat.zero_le 1
    · exact (Finset.single_le_sum (f := fun w => f (u, true) (w, false))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
        ((split_outflow f hus).le.trans (split_flow_ft_le f u))
  · exact (Finset.single_le_sum (f := fun w => f (w, true) (v, false))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans
      ((split_inflow f hvt).le.trans (split_flow_ft_le f v))

end Split

/-- **Menger's theorem, directed vertex form, with a matching cut** ([Menger1927];
[Schrijver2017], §4.1, Corollary 4.1a): for distinct `s`, `t` with `¬ G.Adj s t`, there are `m`
pairwise internally disjoint directed `s`–`t` paths and an `s`–`t` vertex cut with `m`
vertices. -/
theorem exists_internallyDisjoint_and_cut_le [Finite V] (G : Digraph V) {s t : V}
    (hst : s ≠ t) (hadj : ¬ G.Adj s t) :
    ∃ (m : ℕ) (P : Fin m → List V), (∀ i, G.IsDipath s t (P i)) ∧
      Digraph.InternallyDisjoint s t P ∧ ∃ T : Finset V, G.IsVertexCut s t T ∧ T.card ≤ m := by
  classical
  have := Fintype.ofFinite V
  have hst' : (splitNetwork G s t).s ≠ (splitNetwork G s t).t := by simp [splitNetwork]
  obtain ⟨f, -, hf, -, -⟩ := Network.exists_maxFlow_eq_minCut (splitNetwork G s t) hst'
  have hno := (f.isMaxFlow_iff_not_exists_augmentingPath hst').mp hf
  obtain ⟨hsR, htR⟩ : (s, true) ∈ f.reachableCut ∧ (t, false) ∉ f.reachableCut :=
    f.reachableCut_isCut hno
  have hval := f.value_eq_cutCapacity_reachableCut hno
  have hprop : ∀ u v, G.Adj u v → (u, true) ∈ f.reachableCut → (v, false) ∈ f.reachableCut := by
    intro u v huv hu
    rw [Network.Flow.mem_reachableCut_iff] at hu ⊢
    refine hu.tail ?_
    have h1 := split_thru f hadj u v
    change 0 < ((splitNetwork G s t).cap (u, true) (v, false) - f (u, true) (v, false)) +
      f (v, false) (u, true)
    simp only [splitNetwork_cap_tf, huv, ↓reduceIte]; omega
  let T : Finset V := Finset.univ.filter fun v =>
    (v, false) ∈ f.reachableCut ∧ (v, true) ∉ f.reachableCut
  have hT (v : V) : v ∈ T ↔ (v, false) ∈ f.reachableCut ∧ (v, true) ∉ f.reachableCut := by
    simp [T]
  have hsT : s ∉ T := fun h => ((hT s).mp h).2 hsR
  have htT : t ∉ T := fun h => htR ((hT t).mp h).1
  have hTcut : G.IsVertexCut s t T := by
    refine ⟨hsT, htT, fun p ⟨_, hps, hpt, hchain⟩ => ?_⟩
    rw [List.isChain_iff_forall_mem_consecutivePairs] at hchain
    obtain ⟨e, he, hSe, hSe'⟩ := List.exists_mem_consecutivePairs_boundary
      (fun v => (v, false) ∈ f.reachableCut ∨ v = s) hps hpt (Or.inr rfl)
      (by rintro (h | h); exacts [htR h, hst h.symm])
    have hna : (e.1, true) ∉ f.reachableCut := fun h => hSe' (Or.inl (hprop _ _ (hchain e he) h))
    exact ⟨e.1, List.fst_mem_of_mem_consecutivePairs he,
      (hT _).mpr ⟨hSe.elim id fun h => absurd (h ▸ hsR) hna, hna⟩⟩
  have hTcap : T.card ≤ (splitNetwork G s t).cutCapacity f.reachableCut := by
    have hsub : T.image (fun v => ((v, false), (v, true))) ⊆
        f.reachableCut ×ˢ (Finset.univ \ f.reachableCut) := fun x hx => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx; simpa using (hT v).mp hv
    have hone : ∀ v ∈ T, (splitNetwork G s t).cap (v, false) (v, true) = 1 := fun v hv => by
      simp [splitNetwork_cap_ft, ne_of_mem_of_not_mem hv hsT, ne_of_mem_of_not_mem hv htT]
    calc T.card = ∑ v ∈ T, (splitNetwork G s t).cap (v, false) (v, true) := by
          rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ x ∈ T.image (fun v => ((v, false), (v, true))), (splitNetwork G s t).cap x.1 x.2 := by
          rw [Finset.sum_image]; intro _ _ _ _ h; simpa using h
      _ ≤ (splitNetwork G s t).cutCapacity f.reachableCut := by
          rw [Network.cutCapacity, ← Finset.sum_product']; exact Finset.sum_le_sum_of_subset hsub
  let g : (unitNetwork G s t).Flow :=
    { toFun := fun u v => f (u, true) (v, false)
      le_cap := fun u v => by
        change f (u, true) (v, false) ≤ if G.Adj u v then 1 else 0
        split_ifs with huv
        · exact split_thru f hadj u v
        · exact (split_flow_tf_zero f huv).le
      conserve := fun v hvs hvt => by
        show ∑ u, f (u, true) (v, false) = ∑ w, f (v, true) (w, false)
        rw [split_inflow f hvt, split_outflow f hvs] }
  have hgval : g.value = f.value := by
    have hin := split_inflow f hst; rw [split_flow_ft_ne f (fun h => h.2.1 rfl)] at hin
    change (∑ w, (f (s, true) (w, false) : ℤ)) - ∑ u, (f (u, true) (s, false) : ℤ) =
      (∑ y, (f (s, true) y : ℤ)) - ∑ x, (f x (s, true) : ℤ)
    rw [sum_split (fun y => (f (s, true) y : ℤ)), sum_split (fun x => (f x (s, true) : ℤ))]
    simp [split_flow_same, split_flow_ft_ne f (fun h => h.2.1 h.1), ← Nat.cast_sum, hin]
  obtain ⟨P, hP, hcount⟩ := g.exists_flowPaths
  have hPdi : ∀ i, G.IsDipath s t (P i) := fun i =>
    ⟨(hP i).1, (hP i).2.1, (hP i).2.2.1,
      List.isChain_iff_forall_mem_consecutivePairs.mpr fun e he =>
      by_contra fun hne => ((hP i).2.2.2 e he).ne'
        (split_flow_tf_zero f hne)⟩
  have hPdisj : Digraph.InternallyDisjoint s t P := by
    intro i j hij v hvi hvj; by_contra hv; rw [not_or] at hv
    have hle := card_filter_mem_le_sum P v
      (fun l h => hv.1 (Option.some.inj (h.symm.trans (hP l).2.1))) (fun u w => g u w)
      (fun u => hcount u v)
    have h1 : ∑ u, g u v = f (v, false) (v, true) := split_inflow f hv.2
    have h2 := split_flow_ft_le f v
    have h3 : 1 < (Finset.univ.filter fun l => v ∈ P l).card :=
      Finset.one_lt_card.mpr ⟨i, by simpa using hvi, j, by simpa using hvj, hij⟩
    omega
  exact ⟨g.value.toNat, P, hPdi, hPdisj, T, hTcut, by omega⟩

end Cslib.Algorithms.Lean.MaxFlow

namespace MengerDualityDag.AugmentingPathOrSeparatorWitness

open Cslib.Algorithms.Lean.MaxFlow

private theorem vertexCut_cuts_walk {n : ℕ} {G : Digraph (Fin n)} {s t : Fin n}
    {T : Finset (Fin n)} (hT : G.IsVertexCut s t T) (L : ℕ) (p : Fin (L + 1) → Fin n)
    (hs : p 0 = s) (ht : p (Fin.last L) = t)
    (hstep : ∀ j : Fin L, G.Adj (p j.castSucc) (p j.succ)) :
    ∃ i, p i ∈ T := by
  classical
  let walk := List.ofFn p
  have hhead : walk.head? = some s := by
    simp [walk, List.head?_eq_getElem?, hs]
  have hlast : walk.getLast? = some t := by
    change (List.ofFn p).getLast? = some t
    rw [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn,
      dif_pos (Nat.lt_succ_self L)]
    exact congrArg some ht
  have hchain : walk.IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro i hi
    exact hstep ⟨i, by omega⟩
  let q := loopErase walk
  have hqHead : q.head? = some s := (head?_loopErase _).trans hhead
  have hq : G.IsDipath s t q := by
    refine ⟨nodup_loopErase _, hqHead, (getLast?_loopErase _).trans hlast, ?_⟩
    exact List.isChain_iff_forall_mem_consecutivePairs.mpr fun e he =>
      List.isChain_iff_forall_mem_consecutivePairs.mp hchain e (mem_pathArcs_loopErase he)
  obtain ⟨v, hv, hvT⟩ := hT.2.2 q hq
  have hne : q.head? ≠ some v := by
    rw [hqHead]
    exact fun e => hT.1 (Option.some.inj e ▸ hvT)
  obtain ⟨u, hu⟩ := List.exists_mem_consecutivePairs_snd_eq hv hne
  have hvWalk : v ∈ walk := List.snd_mem_of_mem_consecutivePairs (mem_pathArcs_loopErase hu)
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hvWalk
  exact ⟨i, hi ▸ hvT⟩

private theorem indexedPaths_of_listPaths {n k : ℕ} {G : Digraph (Fin n)}
    (arc : Fin n → Fin n → Bool) (hA : ∀ u v, G.Adj u v ↔ arc u v = true)
    {s t : Fin n} (hst : s ≠ t) (P : Fin k → List (Fin n))
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.InternallyDisjoint s t P) :
    Specs.HasDisjointPaths n arc s t k := by
  have hlong (i : Fin k) : 2 ≤ (P i).length := by
    have hhs := (hP i).2.1
    have hht := (hP i).2.2.1
    cases he : P i with
    | nil => simp [he] at hhs
    | cons v xs =>
      cases xs with
      | nil =>
        simp [he] at hhs hht
        exact (hst (hhs.symm.trans hht)).elim
      | cons w ys => simp
  let len (i : Fin k) := (P i).length - 2
  have hl (i) : len i + 2 = (P i).length := Nat.sub_add_cancel (hlong i)
  let p (i : Fin k) (j : Fin (len i + 2)) : Fin n := (P i)[j.val]'(hl i ▸ j.isLt)
  have hp0 (i) : p i 0 = s := by
    have h := (hP i).2.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by have := hlong i; omega)] at h
    exact Option.some.inj h
  have hpLast (i) : p i (Fin.last (len i + 1)) = t := by
    have h := (hP i).2.2.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by have := hlong i; omega)] at h
    have he : len i + 1 = (P i).length - 1 := by have := hl i; omega
    exact (show p i (Fin.last (len i + 1)) = (P i)[(P i).length - 1]'(by have := hlong i; omega) by
      simp [p, Fin.last, he]).trans (Option.some.inj h)
  have hmem (i) (j : Fin (len i + 2)) : p i j ∈ P i :=
    List.mem_iff_getElem.mpr ⟨j.val, hl i ▸ j.isLt, rfl⟩
  have hinj (i) : Function.Injective (p i) := by
    intro j l h
    apply Fin.ext
    exact ((hP i).1.getElem_inj_iff).mp h
  refine ⟨len, p, fun i => ⟨hp0 i, hpLast i⟩, ?_, ?_⟩
  · intro i j
    apply (hA _ _).mp
    exact List.isChain_iff_getElem.mp (hP i).2.2.2 j.val (by
      have hj := j.isLt
      have hli := hl i
      omega)
  · intro i j hij a b h
    have hv := hdisj hij (p i a.succ.castSucc) (hmem i _) (h ▸ hmem j _)
    rcases hv with hs | ht
    · have he := congrArg Fin.val (hinj i (hs.trans (hp0 i).symm))
      simp at he
    · have he := congrArg Fin.val (hinj i (ht.trans (hpLast i).symm))
      have ha := a.isLt
      change a.val + 1 = len i + 1 at he
      omega

theorem augmenting_path_separator_ok : Specs.AugmentingPathOrSeparatorWitnessSpec := by
  classical
  intro n arc s t k hst hno _ hsep
  let G : Digraph (Fin n) := ⟨fun u v => arc u v = true⟩
  have hA (u v) : G.Adj u v ↔ arc u v = true := Iff.rfl
  have hnot : ¬ G.Adj s t := by simp [hA, hno]
  obtain ⟨m, P, hP, hd, T, hT, hTle⟩ := exists_internallyDisjoint_and_cut_le G hst hnot
  have hkle : k + 1 ≤ m := hTle.trans' (le_of_not_gt fun hlt => hsep
    ⟨T, hT.1, hT.2.1, hlt, fun L p hs ht hp => vertexCut_cuts_walk hT L p hs ht
      (fun j => (hA _ _).mpr (hp j))⟩)
  exact indexedPaths_of_listPaths arc hA hst (fun i => P (Fin.castLE hkle i))
    (fun i => hP _) (fun _ _ h => hd ((Fin.castLE_injective hkle).ne h))

end MengerDualityDag.AugmentingPathOrSeparatorWitness

#print axioms MengerDualityDag.AugmentingPathOrSeparatorWitness.augmenting_path_separator_ok
