/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-alon-boppana-spectral-floor`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-alon-boppana-spectral-floor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-
Adapted from Juan Pablo Traverso Gianini, expander-spectral,
commit f96a99893d4d31495af5f8d9e6181f7b4c91e0ba (Apache-2.0).
Changes: standalone imports, a disconnected-case extension, and a finite-cardinality
adapter for the asymptotic Rayleigh bound.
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
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Auxiliary results for the expander mixing lemma

Symmetry of the adjacency form and the polarization bound: a bound `|z · A z| ≤ μ ‖z‖²` on the
vectors orthogonal to `𝟙` implies `|x · A y| ≤ μ ‖x‖ ‖y‖` there.
-/


open SimpleGraph Matrix

namespace Expanders

variable {V : Type*} [Fintype V]

theorem dotProduct_self_nonneg_real (x : V → ℝ) : 0 ≤ dotProduct x x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem adjMatrix_dotProduct_comm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) :
    dotProduct x (G.adjMatrix ℝ *ᵥ y) = dotProduct y (G.adjMatrix ℝ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_adjMatrix G).eq, dotProduct_comm]

end Expanders

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Nilli's test vector on a ball

Auxiliary results for the Alon–Boppana bound: distance lemmas, the expression of the quadratic
form of the adjacency matrix as a sum over neighbours, and Nilli's estimate for the test vector
`v ↦ (√(d-1))^{-h v}` supported on a "layered" vertex set `B`.
-/


open SimpleGraph Matrix Finset

namespace Expanders

section Dist

variable {V : Type*} {G : SimpleGraph V}

theorem dist_adj_le {u v w : V} (huv : G.Reachable u v) (hvw : G.Adj v w) :
    G.dist u w ≤ G.dist u v + 1 := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  have := dist_le (p.concat hvw)
  simpa [Walk.length_concat, hp] using this

theorem dist_triangle_of_reachable {u v w : V} (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hvw.exists_walk_length_eq_dist
  have := dist_le (p.append q)
  simpa [Walk.length_append, hp, hq] using this

theorem exists_adj_dist_lt {u v : V} (huv : G.Reachable u v) (h0 : G.dist u v ≠ 0) :
    ∃ w, G.Adj v w ∧ G.Reachable u w ∧ G.dist u w + 1 ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  have hl : p.reverse.length = G.dist u v := by simp [hp]
  generalize p.reverse = q at hl
  cases q with
  | nil => simp at h0
  | cons hadj q =>
    refine ⟨_, hadj, ⟨q.reverse⟩, ?_⟩
    have := dist_le q.reverse
    simp at hl this; omega

end Dist

variable {V : Type*} [Fintype V]

open Classical in
/-- Nilli's test vector: `(s⁻¹) ^ h v` on `B`, and `0` outside `B`. -/
noncomputable def nilliVec (s : ℝ) (B : Finset V) (h : V → ℕ) : V → ℝ :=
  fun v => if v ∈ B then s⁻¹ ^ h v else 0

theorem dotProduct_adjMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) :
    dotProduct x (G.adjMatrix ℝ *ᵥ y) = ∑ v, x v * ∑ w ∈ G.neighborFinset v, y w := by
  simp [dotProduct, adjMatrix_mulVec_apply]

theorem sum_neighbor_swap (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → V → ℝ) :
    ∑ v, ∑ w ∈ G.neighborFinset v, F v w = ∑ v, ∑ w ∈ G.neighborFinset v, F w v := by
  have key : ∀ (H : V → V → ℝ) v, ∑ w ∈ G.neighborFinset v, H v w =
      ∑ w, if G.Adj v w then H v w else 0 := by
    intro H v
    rw [← Finset.sum_filter]; congr 1; ext w; simp
  rw [Finset.sum_congr rfl (fun v _ => key F v),
    Finset.sum_congr rfl (fun v _ => key (fun a b => F b a) v), Finset.sum_comm]
  simp_rw [G.adj_comm]

/-- Rewriting the quadratic form of a `d`-regular graph as `d ‖f‖²` minus a sum of oriented edge
contributions, given any splitting `c` of the edge terms `(f v - f w)²`. -/
theorem quadForm_eq_of_split (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (f : V → ℝ) (c : V → V → ℝ)
    (hc : ∀ v, ∀ w ∈ G.neighborFinset v, (f v - f w) ^ 2 = c v w + c w v) :
    dotProduct f (G.adjMatrix ℝ *ᵥ f) =
      d * ∑ v, f v ^ 2 - ∑ v, ∑ w ∈ G.neighborFinset v, c v w := by
  rw [dotProduct_adjMatrix_mulVec, Finset.mul_sum]
  have e1 : ∀ v, f v * ∑ w ∈ G.neighborFinset v, f w =
      ∑ w ∈ G.neighborFinset v, ((f v ^ 2 + f w ^ 2) - (c v w + c w v)) / 2 := by
    intro v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [← hc v w hw]; ring
  simp_rw [e1]
  have hP : ∀ v, ∑ w ∈ G.neighborFinset v, f v ^ 2 = d * f v ^ 2 := by
    intro v
    rw [Finset.sum_const, card_neighborFinset_eq_degree, hd v, nsmul_eq_mul]
  have hQ := sum_neighbor_swap G (fun v w => f v ^ 2)
  have hC := sum_neighbor_swap G (fun v w => c v w)
  have split : ∀ v, ∑ w ∈ G.neighborFinset v, ((f v ^ 2 + f w ^ 2) - (c v w + c w v)) / 2 =
      (∑ w ∈ G.neighborFinset v, f v ^ 2 + ∑ w ∈ G.neighborFinset v, f w ^ 2
        - ∑ w ∈ G.neighborFinset v, c v w - ∑ w ∈ G.neighborFinset v, c w v) / 2 := by
    intro v
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl (fun w _ => ?_); ring
  simp_rw [split, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← hQ, ← hC]
  simp only [hP]
  ring

section Ball

variable (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ} (B : Finset V) (h : V → ℕ)

/-- Layer growth: the number of vertices of `B` on level `i + 1` is at most `d - 1` times the
number on level `i`. -/
theorem card_level_succ_le (hd : G.IsRegularOfDegree d)
    (hstep : ∀ v ∈ B, ∀ w ∈ B, G.Adj v w → h w ≤ h v + 1)
    (hpar : ∀ v ∈ B, ∃ w ∈ B, G.Adj v w ∧ h w ≤ h v - 1) (i : ℕ) :
    (B.filter (fun v => h v = i + 1)).card ≤ (B.filter (fun v => h v = i)).card * (d - 1) := by
  classical
  have := Finset.card_mul_le_card_mul (fun a b => G.Adj a b)
    (s := B.filter (fun v => h v = i + 1)) (t := B.filter (fun v => h v = i)) (m := 1)
    (n := d - 1) ?_ ?_
  · simpa using this
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨w, hwB, haw, hw⟩ := hpar a ha.1
    have h1 := hstep w hwB a ha.1 haw.symm
    apply Finset.card_pos.mpr
    refine ⟨w, ?_⟩
    rw [Finset.mem_bipartiteAbove, Finset.mem_filter]
    exact ⟨⟨hwB, by omega⟩, haw⟩
  · intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨w0, hw0B, hbw0, hw0⟩ := hpar b hb.1
    have hsub : Finset.bipartiteBelow (fun a b => G.Adj a b) (B.filter (fun v => h v = i + 1)) b
        ⊆ (G.neighborFinset b).erase w0 := by
      intro a ha
      rw [Finset.mem_bipartiteBelow, Finset.mem_filter] at ha
      rw [Finset.mem_erase, mem_neighborFinset]
      refine ⟨?_, ha.2.symm⟩
      rintro rfl
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_erase_of_mem (by simpa using hbw0), card_neighborFinset_eq_degree, hd b]

/-- The top layer carries at most a `1/(k+1)` fraction of the mass `∑_{v ∈ B} q ^ h v`, when
`q (d - 1) = 1`. -/
theorem top_level_mass_le (hd1 : 1 ≤ d) (hd : G.IsRegularOfDegree d)
    (hB : ∀ v ∈ B, h v ≤ k)
    (hstep : ∀ v ∈ B, ∀ w ∈ B, G.Adj v w → h w ≤ h v + 1)
    (hpar : ∀ v ∈ B, ∃ w ∈ B, G.Adj v w ∧ h w ≤ h v - 1) {q : ℝ} (hq : 0 ≤ q)
    (hqd : q * ((d : ℝ) - 1) = 1) :
    ((k : ℝ) + 1) * ∑ v ∈ B.filter (fun v => h v = k), q ^ h v ≤ ∑ v ∈ B, q ^ h v := by
  classical
  set n : ℕ → ℝ := fun i => ((B.filter (fun v => h v = i)).card : ℝ) with hn
  have hlev : ∀ i, ∑ v ∈ B.filter (fun v => h v = i), q ^ h v = n i * q ^ i := by
    intro i
    rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
      Finset.sum_const, nsmul_eq_mul]
  have htot : ∑ v ∈ B, q ^ h v = ∑ i ∈ Finset.range (k + 1), n i * q ^ i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := h) (t := Finset.range (k + 1))
      (fun v hv => Finset.mem_range.mpr (Nat.lt_succ_of_le (hB v hv)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hlev i]
  have hstep1 : ∀ i, n (i + 1) * q ^ (i + 1) ≤ n i * q ^ i := by
    intro i
    have hc := card_level_succ_le G B h hd hstep hpar i
    have hc' : n (i + 1) ≤ n i * ((d : ℝ) - 1) := by
      simp only [hn]
      have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by push_cast [Nat.cast_sub hd1]; ring
      rw [← this]; exact_mod_cast hc
    calc n (i + 1) * q ^ (i + 1) ≤ n i * ((d : ℝ) - 1) * q ^ (i + 1) :=
          mul_le_mul_of_nonneg_right hc' (pow_nonneg hq _)
      _ = n i * q ^ i * (q * ((d : ℝ) - 1)) := by ring
      _ = n i * q ^ i := by rw [hqd, mul_one]
  have hmono : ∀ j i, n (i + j) * q ^ (i + j) ≤ n i * q ^ i := by
    intro j
    induction j with
    | zero => intro i; simp
    | succ j ih => intro i; exact (hstep1 (i + j)).trans (ih i)
  rw [hlev, htot]
  calc ((k : ℝ) + 1) * (n k * q ^ k) = ∑ i ∈ Finset.range (k + 1), n k * q ^ k := by
        simp
    _ ≤ ∑ i ∈ Finset.range (k + 1), n i * q ^ i := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hik : i + (k - i) = k := by
          have := Finset.mem_range.mp hi; omega
        have := hmono (k - i) i
        rwa [hik] at this

/-- **Nilli's estimate on a layered ball.** If `B` is layered by `h` (levels `≤ k`, edges change
the level by at most one, edges leave `B` only from level `k`, and every vertex of `B` has a
neighbour in `B` on a lower level, or on level `0` if it is itself on level `0`), then the test
vector `nilliVec (√(d-1)) B h` has Rayleigh quotient at least `2√(d-1) - (2√(d-1)-1)/(k+1)`. -/
theorem nilli_ball (hd2 : 2 ≤ d) (hd : G.IsRegularOfDegree d)
    (hB : ∀ v ∈ B, h v ≤ k)
    (hout : ∀ v ∈ B, ∀ w, G.Adj v w → w ∉ B → h v = k)
    (hstep : ∀ v ∈ B, ∀ w ∈ B, G.Adj v w → h w ≤ h v + 1)
    (hpar : ∀ v ∈ B, ∃ w ∈ B, G.Adj v w ∧ h w ≤ h v - 1) :
    (2 * Real.sqrt (d - 1) - (2 * Real.sqrt (d - 1) - 1) / (k + 1)) *
        dotProduct (nilliVec (Real.sqrt (d - 1)) B h) (nilliVec (Real.sqrt (d - 1)) B h) ≤
      dotProduct (nilliVec (Real.sqrt (d - 1)) B h)
        (G.adjMatrix ℝ *ᵥ nilliVec (Real.sqrt (d - 1)) B h) := by
  classical
  set s := Real.sqrt ((d : ℝ) - 1) with hs
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hd1
  have hs0 : 0 < s := by linarith
  have hss : s ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  set r := s⁻¹ with hr
  have hr0 : 0 ≤ r := inv_nonneg.mpr hs0.le
  set f := nilliVec s B h with hf
  have hfB : ∀ v ∈ B, f v = r ^ h v := fun v hv => by simp [hf, nilliVec, hv, hr]
  have hfn : ∀ v, v ∉ B → f v = 0 := fun v hv => by simp [hf, nilliVec, hv]
  -- oriented edge contributions
  set c : V → V → ℝ := fun v w =>
    if v ∈ B ∧ (w ∉ B ∨ h w = h v + 1) then (f v - f w) ^ 2 else 0 with hc
  have hsplit : ∀ v, ∀ w ∈ G.neighborFinset v, (f v - f w) ^ 2 = c v w + c w v := by
    intro v w hw
    rw [mem_neighborFinset] at hw
    by_cases hv : v ∈ B <;> by_cases hw' : w ∈ B
    · have h1 := hstep v hv w hw' hw
      have h2 := hstep w hw' v hv hw.symm
      rcases (show h w = h v + 1 ∨ h v = h w + 1 ∨ h v = h w by omega) with e | e | e
      · have hc1 : c v w = (f v - f w) ^ 2 := by simp [hc, hv, e]
        have hc2 : c w v = 0 := by simp [hc, hv, show h v ≠ h w + 1 by omega]
        rw [hc1, hc2, add_zero]
      · have hc1 : c v w = 0 := by simp [hc, hw', show h w ≠ h v + 1 by omega]
        have hc2 : c w v = (f w - f v) ^ 2 := by simp [hc, hw', e]
        rw [hc1, hc2, zero_add]; ring
      · simp [hc, hv, hw', e, hfB v hv, hfB w hw']
    · simp [hc, hv, hw']
    · simp [hc, hv, hw']; ring
    · simp [hc, hv, hw', hfn v hv, hfn w hw']
  rw [quadForm_eq_of_split G hd f c hsplit]
  have hdot : dotProduct f f = ∑ v, f v ^ 2 := by simp [dotProduct, sq]
  rw [hdot]
  -- the top-layer mass
  set M : ℝ := ∑ v, if v ∈ B ∧ h v = k then f v ^ 2 else 0 with hM
  -- per-vertex estimate
  have hvert : ∀ v, ∑ w ∈ G.neighborFinset v, c v w ≤
      (d : ℝ) * f v ^ 2 - 2 * s * f v ^ 2 +
        (2 * s - 1) * (if v ∈ B ∧ h v = k then f v ^ 2 else 0) := by
    intro v
    by_cases hv : v ∈ B
    swap
    · simp [hc, hv, hfn v hv]
    obtain ⟨w0, hw0B, hvw0, hw0⟩ := hpar v hv
    set C := (G.neighborFinset v).filter (fun w => w ∉ B ∨ h w = h v + 1) with hC
    have hsumC : ∑ w ∈ G.neighborFinset v, c v w = ∑ w ∈ C, (f v - f w) ^ 2 := by
      rw [hC, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      simp [hc, hv]
    have hcardC : (C.card : ℝ) ≤ (d : ℝ) - 1 := by
      have hsub : C ⊆ (G.neighborFinset v).erase w0 := by
        intro w hw
        rw [hC, Finset.mem_filter] at hw
        rw [Finset.mem_erase]
        refine ⟨?_, hw.1⟩
        rintro rfl
        rcases hw.2 with h' | h'
        · exact h' hw0B
        · omega
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simpa using hvw0), card_neighborFinset_eq_degree,
        hd v] at h1
      have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; ring
      rw [← h2]; exact_mod_cast h1
    have hfv : 0 ≤ f v ^ 2 := sq_nonneg _
    rw [hsumC]
    by_cases hk : h v = k
    · have hterm : ∀ w ∈ C, (f v - f w) ^ 2 ≤ f v ^ 2 := by
        intro w hw
        rw [hC, Finset.mem_filter] at hw
        have hwB : w ∉ B := by
          rcases hw.2 with h' | h'
          · exact h'
          · intro hwB; have := hB w hwB; omega
        rw [hfn w hwB, sub_zero]
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul, ite_eq_left ⟨hv, hk⟩]
      nlinarith
    · have hterm : ∀ w ∈ C, (f v - f w) ^ 2 ≤ f v ^ 2 * (1 - r) ^ 2 := by
        intro w hw
        rw [hC, Finset.mem_filter] at hw
        have hwB : w ∈ B := by
          by_contra hwB
          exact hk (hout v hv w (by simpa using hw.1) hwB)
        have hlev : h w = h v + 1 := by
          rcases hw.2 with h' | h'
          · exact absurd hwB h'
          · exact h'
        rw [hfB w hwB, hfB v hv, hlev]
        apply le_of_eq; ring
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul, ite_eq_right (fun h' => hk h'.2)]
      have hkey : ((d : ℝ) - 1) * (1 - r) ^ 2 = d - 2 * s := by
        rw [← hss, hr]
        field_simp
        linear_combination hss
      have hnn : 0 ≤ f v ^ 2 * (1 - r) ^ 2 := by positivity
      calc (C.card : ℝ) * (f v ^ 2 * (1 - r) ^ 2) ≤ ((d : ℝ) - 1) * (f v ^ 2 * (1 - r) ^ 2) :=
            mul_le_mul_of_nonneg_right hcardC hnn
        _ = (d : ℝ) * f v ^ 2 - 2 * s * f v ^ 2 + (2 * s - 1) * 0 := by
            rw [show ((d : ℝ) - 1) * (f v ^ 2 * (1 - r) ^ 2) =
              (((d : ℝ) - 1) * (1 - r) ^ 2) * f v ^ 2 by ring, hkey]; ring
  have hsum : ∑ v, ∑ w ∈ G.neighborFinset v, c v w ≤
      (d : ℝ) * ∑ v, f v ^ 2 - 2 * s * ∑ v, f v ^ 2 + (2 * s - 1) * M := by
    refine (Finset.sum_le_sum (fun v _ => hvert v)).trans (le_of_eq ?_)
    rw [hM, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  -- the top layer bound
  have hq : r ^ 2 * ((d : ℝ) - 1) = 1 := by
    rw [← hss, hr]; field_simp
  have hmass := top_level_mass_le G B h (by omega) hd hB hstep hpar (sq_nonneg r) hq
  have hpow : ∀ v ∈ B, (r ^ 2) ^ h v = f v ^ 2 := by
    intro v hv; rw [hfB v hv, ← pow_mul, ← pow_mul, mul_comm]
  have hMeq : M = ∑ v ∈ B.filter (fun v => h v = k), (r ^ 2) ^ h v := by
    rw [hM, ← Finset.sum_filter, Finset.filter_and]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr ?_ (fun v hv => (hpow v ?_).symm)
    · ext v; simp
    · simp only [Finset.mem_filter] at hv; exact hv.1
  have hFeq : ∑ v, f v ^ 2 = ∑ v ∈ B, (r ^ 2) ^ h v := by
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun v _ hv => by rw [hfn v hv]; ring)]
    exact Finset.sum_congr rfl (fun v hv => (hpow v hv).symm)
  rw [← hMeq, ← hFeq] at hmass
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hMle : M ≤ (∑ v, f v ^ 2) / (k + 1) := by
    rw [le_div_iff₀ hk1]; linarith
  have h2s : 0 ≤ 2 * s - 1 := by linarith
  have := mul_le_mul_of_nonneg_left hMle h2s
  rw [sub_mul, div_mul_eq_mul_div]
  rw [mul_div_assoc'] at this
  linarith

end Ball

/-- Cross terms of the quadratic form vanish for vectors supported on non-adjacent sets. -/
theorem dotProduct_adjMatrix_mulVec_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V → ℝ) (B₁ B₂ : Finset V) (hx : ∀ v, v ∉ B₁ → x v = 0) (hy : ∀ v, v ∉ B₂ → y v = 0)
    (hno : ∀ a ∈ B₁, ∀ b ∈ B₂, ¬ G.Adj a b) :
    dotProduct x (G.adjMatrix ℝ *ᵥ y) = 0 := by
  rw [dotProduct_adjMatrix_mulVec]
  refine Finset.sum_eq_zero (fun v _ => ?_)
  by_cases hv : v ∈ B₁
  · rw [Finset.sum_eq_zero, mul_zero]
    intro w hw
    rw [mem_neighborFinset] at hw
    exact hy w (fun hw2 => hno v hv w hw2 hw)
  · rw [hx v hv, zero_mul]

open Classical in
/-- The ball of radius `k + 1` around `u` (within the connected component of `u`). -/
noncomputable def vertexBall (G : SimpleGraph V) (u : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.Reachable u v ∧ G.dist u v ≤ k + 1)

theorem mem_vertexBall {G : SimpleGraph V} {u v : V} {k : ℕ} :
    v ∈ vertexBall G u k ↔ G.Reachable u v ∧ G.dist u v ≤ k + 1 := by
  simp [vertexBall]

section VertexBall

variable {G : SimpleGraph V} {u : V} {k : ℕ}

theorem vertexBall_level_le : ∀ v ∈ vertexBall G u k, G.dist u v - 1 ≤ k := by
  intro v hv
  have := (mem_vertexBall.mp hv).2
  omega

theorem vertexBall_out : ∀ v ∈ vertexBall G u k, ∀ w, G.Adj v w → w ∉ vertexBall G u k →
    G.dist u v - 1 = k := by
  intro v hv w hvw hw
  rw [mem_vertexBall] at hv hw
  have h1 := dist_adj_le hv.1 hvw
  have h2 : ¬ G.dist u w ≤ k + 1 := fun h' => hw ⟨hv.1.trans hvw.reachable, h'⟩
  omega

theorem vertexBall_step : ∀ v ∈ vertexBall G u k, ∀ w ∈ vertexBall G u k, G.Adj v w →
    G.dist u w - 1 ≤ G.dist u v - 1 + 1 := by
  intro v hv w _ hvw
  have h1 := dist_adj_le (mem_vertexBall.mp hv).1 hvw
  omega

theorem vertexBall_parent [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) :
    ∀ v ∈ vertexBall G u k, ∃ w ∈ vertexBall G u k, G.Adj v w ∧
      G.dist u w - 1 ≤ G.dist u v - 1 - 1 := by
  intro v hv
  rw [mem_vertexBall] at hv
  by_cases h0 : G.dist u v = 0
  · have hvu : u = v := (hv.1.dist_eq_zero_iff).mp h0
    subst hvu
    have hne : (G.neighborFinset u).Nonempty := by
      rw [← Finset.card_pos, card_neighborFinset_eq_degree, hd u]; omega
    obtain ⟨w, hw⟩ := hne
    rw [mem_neighborFinset] at hw
    have h1 := dist_adj_le (Reachable.refl u) hw
    simp only [SimpleGraph.dist_self] at h1
    exact ⟨w, mem_vertexBall.mpr ⟨hw.reachable, by omega⟩, hw, by omega⟩
  · obtain ⟨w, hvw, huw, hlt⟩ := exists_adj_dist_lt hv.1 h0
    exact ⟨w, mem_vertexBall.mpr ⟨huw, by omega⟩, hvw, by omega⟩

/-- Nilli's estimate for the test vector on the ball of radius `k + 1` around a vertex. -/
theorem nilli_vertexBall [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d) (hd : G.IsRegularOfDegree d)
    (u : V) (k : ℕ) :
    (2 * Real.sqrt (d - 1) - (2 * Real.sqrt (d - 1) - 1) / (k + 1)) *
        dotProduct (nilliVec (Real.sqrt (d - 1)) (vertexBall G u k) (fun v => G.dist u v - 1))
          (nilliVec (Real.sqrt (d - 1)) (vertexBall G u k) (fun v => G.dist u v - 1)) ≤
      dotProduct (nilliVec (Real.sqrt (d - 1)) (vertexBall G u k) (fun v => G.dist u v - 1))
        (G.adjMatrix ℝ *ᵥ
          nilliVec (Real.sqrt (d - 1)) (vertexBall G u k) (fun v => G.dist u v - 1)) :=
  nilli_ball G _ _ hd2 hd vertexBall_level_le vertexBall_out vertexBall_step
    (vertexBall_parent hd (by omega))

end VertexBall

end Expanders

open SimpleGraph Matrix

namespace Expanders

variable {V : Type*} [Fintype V]

theorem alon_boppana_of_separation (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hd : G.IsRegularOfDegree d) {k : ℕ} {u w : V} (huw : ¬ G.Reachable u w ∨ 2 * k + 4 ≤ G.dist u w) :
    ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧
      (2 * Real.sqrt (d - 1) - (2 * Real.sqrt (d - 1) - 1) / (k + 1)) * dotProduct x x ≤
        dotProduct x (G.adjMatrix ℝ *ᵥ x) := by
  classical
  set s := Real.sqrt ((d : ℝ) - 1) with hs
  set β := 2 * s - (2 * s - 1) / (k + 1) with hβ
  set A := G.adjMatrix ℝ
  set Bu := vertexBall G u k
  set Bw := vertexBall G w k
  set f := nilliVec s Bu (fun v => G.dist u v - 1) with hf
  set g := nilliVec s Bw (fun v => G.dist w v - 1) with hg
  have hfn : ∀ v, v ∉ Bu → f v = 0 := fun v hv => by simp [hf, nilliVec, hv]
  have hgn : ∀ v, v ∉ Bw → g v = 0 := fun v hv => by simp [hg, nilliVec, hv]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hfnn : ∀ v, 0 ≤ f v := fun v => by
    simp only [hf, nilliVec]; split_ifs <;> positivity
  have hgnn : ∀ v, 0 ≤ g v := fun v => by
    simp only [hg, nilliVec]; split_ifs <;> positivity
  have huBu : u ∈ Bu := mem_vertexBall.mpr ⟨Reachable.refl u, by simp⟩
  have hwBw : w ∈ Bw := mem_vertexBall.mpr ⟨Reachable.refl w, by simp⟩
  have hfu : f u = 1 := by simp [hf, nilliVec, huBu]
  have hgw : g w = 1 := by simp [hg, nilliVec, hwBw]
  -- the balls are disjoint and non-adjacent
  have hdisj : ∀ v, v ∈ Bu → v ∉ Bw := by
    intro v hvu hvw
    rw [mem_vertexBall] at hvu hvw
    rcases huw with hn | hd
    · exact hn (hvu.1.trans hvw.1.symm)
    have := dist_triangle_of_reachable hvu.1 hvw.1.symm
    rw [SimpleGraph.dist_comm (u := v)] at this
    omega
  have hnoadj : ∀ a ∈ Bu, ∀ b ∈ Bw, ¬ G.Adj a b := by
    intro a ha b hb hab
    rw [mem_vertexBall] at ha hb
    rcases huw with hn | hd
    · exact hn (ha.1.trans (hab.reachable.trans hb.1.symm))
    have h1 := dist_adj_le ha.1 hab
    have h2 := dist_triangle_of_reachable (ha.1.trans hab.reachable) hb.1.symm
    rw [SimpleGraph.dist_comm (u := b)] at h2
    omega
  have hfAg : dotProduct f (A *ᵥ g) = 0 :=
    dotProduct_adjMatrix_mulVec_eq_zero G f g Bu Bw hfn hgn hnoadj
  have hgAf : dotProduct g (A *ᵥ f) = 0 := by
    rw [adjMatrix_dotProduct_comm]; exact hfAg
  have hfg : dotProduct f g = 0 := by
    refine Finset.sum_eq_zero (fun v _ => ?_)
    by_cases hv : v ∈ Bu
    · rw [hgn v (hdisj v hv), mul_zero]
    · rw [hfn v hv, zero_mul]
  have hgf : dotProduct g f = 0 := by rw [dotProduct_comm]; exact hfg
  -- the ball estimates
  have hF : β * dotProduct f f ≤ dotProduct f (A *ᵥ f) := nilli_vertexBall hd2 hd u k
  have hG : β * dotProduct g g ≤ dotProduct g (A *ᵥ g) := nilli_vertexBall hd2 hd w k
  -- combine
  have hgpos : 0 < ∑ v, g v := by
    have := Finset.single_le_sum (fun v _ => hgnn v) (Finset.mem_univ w)
    rw [hgw] at this; linarith
  set c := (∑ v, f v) / ∑ v, g v with hc
  refine ⟨f - c • g, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 u
    simp [hfu, hgn u (hdisj u huBu)] at this
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hc]
    field_simp; ring
  · simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hfAg, hgAf, hfg, hgf]
    nlinarith [sq_nonneg c, mul_le_mul_of_nonneg_left hG (sq_nonneg c)]

end Expanders

open SimpleGraph Matrix

namespace CrowdSharpSpectral

variable {V : Type*} [Fintype V] [DecidableEq V]

private def neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  G.neighborFinset u

private def expanded (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ → Finset V
  | 0 => {u}
  | r+1 => expanded G u r ∪ (expanded G u r).biUnion (neighbors G)

private theorem root_mem (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (r : ℕ) :
    u ∈ expanded G u r := by
  induction r with
  | zero => simp [expanded]
  | succ r ih => exact Finset.mem_union_left _ ih

private theorem mem_expanded_of_dist (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (r : ℕ) (v : V) (hr : G.Reachable u v) (hd : G.dist u v ≤ r) : v ∈ expanded G u r := by
  induction r generalizing v with
  | zero =>
    have e : u = v := hr.dist_eq_zero_iff.mp (Nat.le_zero.mp hd)
    simp [e,expanded]
  | succ r ih =>
    by_cases hz : G.dist u v = 0
    · rw [← hr.dist_eq_zero_iff.mp hz]
      exact root_mem G u _
    · obtain ⟨w,hw,hreach,hless⟩ := Expanders.exists_adj_dist_lt hr hz
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨w,ih w hreach (by omega),(G.mem_neighborFinset w v).mpr hw.symm⟩)

set_option maxHeartbeats 400000 in
private theorem card_expanded (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (u : V) (r : ℕ) :
    (expanded G u r).card ≤ (d+1)^r := by
  induction r with
  | zero => simp [expanded]
  | succ r ih =>
    let S := expanded G u r
    have hnei : (S.biUnion (neighbors G)).card ≤ S.card * d :=
      Finset.card_biUnion_le_card_mul S (neighbors G) d (fun w _ => by
        change (G.neighborFinset w).card ≤ d
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact (hd w).le)
    calc
      (expanded G u (r+1)).card ≤ S.card + (S.biUnion (neighbors G)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card * d := Nat.add_le_add_left hnei _
      _ = S.card * (d+1) := by ring
      _ ≤ (d+1)^(r+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

theorem separated_vertices (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    {d : ℕ} (hd : G.IsRegularOfDegree d) {k : ℕ}
    (hs : (d+1)^(2*k+3) < Fintype.card V) :
    ∃ u w : V, ¬ G.Reachable u w ∨ 2*k+4 ≤ G.dist u w := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  have hv : ∃ w : V, w ∉ expanded G u (2*k+3) := by
    by_contra! h
    have hu : Finset.univ ⊆ expanded G u (2*k+3) := fun v _ => h v
    have hc := Finset.card_le_card hu
    rw [Finset.card_univ] at hc
    exact (not_le_of_gt hs) (hc.trans (card_expanded G hd u (2*k+3)))
  obtain ⟨w,hw⟩ := hv
  refine ⟨u,w,?_⟩
  by_cases hr : G.Reachable u w
  · right
    by_contra! hdist
    exact hw (mem_expanded_of_dist G u _ w hr (by omega))
  · exact Or.inl hr

end CrowdSharpSpectral

namespace SharpBounds

/-- Grand Problem Specification — Alon–Boppana Second-Eigenvalue Theorem (`summit-alon-boppana-spectral-floor`):
    For every degree `d ≥ 2` and `ε > 0`, there exists `N₀` such that every `d`-regular simple graph on `n ≥ N₀`
    vertices admits a nonzero mean-zero test vector `x ⊥ 1` with Rayleigh quotient `xᵀ A x / ‖x‖² ≥ 2√(d - 1) - ε`.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-alon-boppana-spectral-floor/`. -/
def target_conjecture : Prop :=
  ∀ (d : ℕ) (ε : ℝ),
    2 ≤ d → 0 < ε →
    ∃ N₀ : ℕ, ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      N₀ ≤ n →
      (∀ u : Fin n, adj u u = false) →
      (∀ u v : Fin n, adj u v = adj v u) →
      (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
      ∃ x : Fin n → ℝ,
        (∑ u : Fin n, x u = 0) ∧
        (∃ u : Fin n, x u ≠ 0) ∧
        (2 * Real.sqrt ((d : ℝ) - 1) - ε) * (∑ u : Fin n, (x u) ^ 2) ≤
          ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then x u * x v else 0)

theorem target_theorem : target_conjecture := by
  classical
  intro d ε hd hε
  let s := Real.sqrt ((d : ℝ)-1)
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*s-1)/ε)
  have happrox : (2*s-1)/((k : ℝ)+1) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    have h := (div_lt_iff₀ hε).1 hk
    nlinarith only [h,hε]
  refine ⟨(d+1)^(2*k+3)+1, ?_⟩
  intro n adj hn hloop hsym hreg
  let G : SimpleGraph (Fin n) := {
    Adj := fun u v => adj u v = true
    symm := ⟨fun u v h => (hsym u v).symm.trans h⟩
    loopless := ⟨fun u h => Bool.noConfusion ((hloop u).symm.trans h)⟩
  }
  let _ : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (adj u v = true))
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hR : G.IsRegularOfDegree d := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have he : G.neighborFinset u = Finset.univ.filter (fun v => adj u v = true) := by
      ext v
      simp [G]
    rw [he]
    exact hreg u
  obtain ⟨u,w,hsep⟩ := CrowdSharpSpectral.separated_vertices G hR
    (by simpa only [Fintype.card_fin] using (Nat.lt_of_succ_le hn))
  obtain ⟨x,hxn,hxs,hx⟩ := Expanders.alon_boppana_of_separation G hd hR hsep
  refine ⟨x,hxs,?_,?_⟩
  · by_contra! hall
    exact hxn (funext fun u => hall u)
  · have hbound : (2*s-ε) * dotProduct x x ≤ dotProduct x (G.adjMatrix ℝ *ᵥ x) :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left happrox _) (Expanders.dotProduct_self_nonneg_real x)).trans hx
    have hself : dotProduct x x = ∑ u : Fin n, (x u)^2 := by simp [dotProduct, pow_two]
    rw [hself, Expanders.dotProduct_adjMatrix_mulVec] at hbound
    have hquad : (∑ u, x u * ∑ v ∈ G.neighborFinset u, x v) =
        ∑ u : Fin n, ∑ v : Fin n, if adj u v = true then x u * x v else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext v
      simp [G]
    rw [hquad] at hbound
    exact hbound

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
