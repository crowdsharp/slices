import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/- Adapted from Xiang's QseriesFormalization at e8c905a0f6b3e7ddcb32fefeea79f7bf51ef3b10.
Original: https://github.com/xiangyazi24/invitation-to-qseries-lean
This standalone adaptation selects and inlines upstream declarations for Lean v4.36.0.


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

namespace Multiset

end Multiset

/- QseriesFormalization.Basic -/
section
namespace QseriesFormalization

 

 
def IsPartition (l : List Nat) : Prop :=
  l.Pairwise (fun a b => b ≤ a)

 
def partitionWeight : List Nat → Nat
  | [] => 0
  | n :: l => n + partitionWeight l

@[simp] theorem partitionWeight_nil : partitionWeight [] = 0 := rfl

@[simp] theorem partitionWeight_cons (n : Nat) (l : List Nat) :
    partitionWeight (n :: l) = n + partitionWeight l := rfl

def triangular (n : Nat) : Nat :=
  n * (n + 1) / 2

@[simp] theorem triangular_zero : triangular 0 = 0 := rfl

@[simp] theorem triangular_one : triangular 1 = 1 := by
  simp [triangular]

 
theorem two_mul_triangular (n : Nat) :
    2 * triangular n = n * (n + 1) := by
  have hchoose : Nat.choose (n + 1) 2 = triangular n := by
    rw [Nat.choose_two_right]
    simp [triangular, Nat.mul_comm]
  have hmul := Nat.add_one_mul_choose_eq n 1
  simp [Nat.choose_one_right] at hmul
  rw [hchoose] at hmul
  simpa [Nat.mul_comm] using hmul.symm

 
def pentagonalNumber (k : Nat) : Nat :=
  k * (3 * k - 1) / 2

@[simp] theorem pentagonalNumber_zero : pentagonalNumber 0 = 0 := rfl

@[simp] theorem pentagonalNumber_one : pentagonalNumber 1 = 1 := by
  simp [pentagonalNumber]

 
section CommRing

variable {R : Type*} [CommRing R]

 
def qPochhammer (q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPochhammer q n * (1 - q ^ (Nat.succ n))

 
def qPoch (a q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPoch a q n * (1 - a * q ^ n)

@[simp] theorem qPochhammer_zero (q : R) : qPochhammer q 0 = 1 := rfl

@[simp] theorem qPochhammer_succ (q : R) (n : Nat) :
    qPochhammer q (Nat.succ n) = qPochhammer q n * (1 - q ^ (Nat.succ n)) := rfl

@[simp] theorem qPoch_zero (a q : R) : qPoch a q 0 = 1 := rfl

@[simp] theorem qPoch_succ (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = qPoch a q n * (1 - a * q ^ n) := rfl

@[simp] theorem qPoch_q_eq_qPochhammer (q : R) (n : Nat) : qPoch q q n = qPochhammer q n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [qPoch_succ, qPochhammer_succ, ih, pow_succ]
      ring

@[simp] theorem qPochhammer_one_succ (n : Nat) :
    qPochhammer (R := R) 1 (Nat.succ n) = 0 := by
  simp [qPochhammer]

end CommRing

 

section CommSemiring

variable {R : Type*} [CommSemiring R]

 
def natSum (f : Nat → R) : Nat → R
  | 0 => f 0
  | Nat.succ n => natSum f n + f (Nat.succ n)

@[simp] theorem natSum_zero (f : Nat → R) : natSum f 0 = f 0 := rfl

@[simp] theorem natSum_succ (f : Nat → R) (n : Nat) :
    natSum f (Nat.succ n) = natSum f n + f (Nat.succ n) := rfl

 

def bilateralSum (f : Int → R) : Nat → R
  | 0 => f 0
  | Nat.succ n => bilateralSum f n + (f (n + 1 : Int) + f (-(n + 1 : Int)))

@[simp] theorem bilateralSum_zero (f : Int → R) : bilateralSum f 0 = f 0 := rfl

@[simp] theorem bilateralSum_succ (f : Int → R) (n : Nat) :
    bilateralSum f (Nat.succ n) =
      bilateralSum f n + (f (n + 1 : Int) + f (-(n + 1 : Int))) := rfl

def gaussianBinom (q : R) : Nat → Nat → R
  | 0, 0 => 1
  | 0, Nat.succ _ => 0
  | Nat.succ _, 0 => 1
  | Nat.succ n, Nat.succ k =>
      gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k

@[simp] theorem gaussianBinom_zero_right (q : R) (n : Nat) : gaussianBinom q n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem gaussianBinom_zero_left_succ (q : R) (k : Nat) :
    gaussianBinom q 0 (Nat.succ k) = 0 := rfl

end CommSemiring

end QseriesFormalization
end

/- QseriesFormalization.Chapter01 -/
section
namespace QseriesFormalization
namespace Ch01

 
def partitionCount (n : Nat) : Nat := Fintype.card (Nat.Partition n)

 
theorem partitionCount_zero : partitionCount 0 = 1 := by
  simp [partitionCount]

 
section CommRing

variable {R : Type*} [CommRing R]

 
end CommRing

end Ch01
end QseriesFormalization
end

/- QseriesFormalization.Chapter04_FranklinPentagonal -/
section
namespace QseriesFormalization
namespace PartI
namespace Ch04Franklin

 




structure AdmissibleState where
   
  added : Finset Nat
   

  removed : Finset Nat

 
@[ext] theorem AdmissibleState.ext {S T : AdmissibleState}
    (h_added : S.added = T.added) (h_removed : S.removed = T.removed) :
    S = T := by
  cases S; cases T; simp_all

 
def vacuum : AdmissibleState := ⟨∅, ∅⟩

 
def charge (S : AdmissibleState) : Int :=
  (S.added.card : Int) - S.removed.card

def energy (S : AdmissibleState) : Nat :=
  S.added.sum (· + 1) + S.removed.sum (· + 1)

 

def HasDistinctParts (lam : List Nat) : Prop :=
  lam.Nodup

 

def PositiveParts (lam : List Nat) : Prop :=
  ∀ n ∈ lam, 0 < n

 

def IsStrictPartition (lam : List Nat) : Prop :=
  IsPartition lam ∧ PositiveParts lam ∧ HasDistinctParts lam

 
theorem IsStrictPartition.tail {n : Nat} {lam : List Nat}
    (h : IsStrictPartition (n :: lam)) :
    IsStrictPartition lam := by
  rcases h with ⟨hpart, hpos, hnodup⟩
  exact ⟨hpart.tail, (fun m hm => hpos m (by simp [hm])),
    List.Nodup.of_cons hnodup⟩

 

def removeFirstPart : List Nat → List Nat
  | [] => []
  | _ :: tail => tail

 

def firstPart : List Nat → Nat
  | [] => 0
  | head :: _ => head

@[simp] theorem removeFirstPart_nil :
    removeFirstPart [] = [] := rfl

@[simp] theorem removeFirstPart_cons (n : Nat) (lam : List Nat) :
    removeFirstPart (n :: lam) = lam := rfl

@[simp] theorem firstPart_nil :
    firstPart [] = 0 := rfl

@[simp] theorem firstPart_cons (n : Nat) (lam : List Nat) :
    firstPart (n :: lam) = n := rfl

 

def prependPart (n : Nat) (lam : List Nat) : List Nat := n :: lam

@[simp] theorem prependPart_eq_cons (n : Nat) (lam : List Nat) :
    prependPart n lam = n :: lam := rfl

@[simp] theorem firstPart_prependPart (n : Nat) (lam : List Nat) :
    firstPart (prependPart n lam) = n := rfl

@[simp] theorem removeFirstPart_prependPart (n : Nat) (lam : List Nat) :
    removeFirstPart (prependPart n lam) = lam := rfl

@[simp] theorem prependPart_removeFirstPart_cons (n : Nat) (lam : List Nat) :
    prependPart n (removeFirstPart (n :: lam)) = n :: lam := rfl

 

@[simp] theorem prependPart_firstPart_removeFirstPart_cons (n : Nat) (lam : List Nat) :
    prependPart (firstPart (n :: lam)) (removeFirstPart (n :: lam)) = n :: lam := rfl

 

def staircasePartition : Nat → List Nat
  | 0 => []
  | Nat.succ n => Nat.succ n :: staircasePartition n

@[simp] theorem staircasePartition_zero :
    staircasePartition 0 = [] := rfl

@[simp] theorem staircasePartition_succ (n : Nat) :
    staircasePartition (Nat.succ n) = Nat.succ n :: staircasePartition n := rfl

@[simp] theorem charge_vacuum : charge vacuum = 0 := by simp [charge, vacuum]
@[simp] theorem energy_vacuum : energy vacuum = 0 := by simp [energy, vacuum]

 
end Ch04Franklin
end PartI
end QseriesFormalization
end

/- QseriesFormalization.Chapter05_Franklin -/
section
open QseriesFormalization PartI Ch04Franklin

namespace QseriesFormalization.PartI.Ch04Franklin

 
def StrictPartitionSet (n : Nat) : Finset (Finset Nat) :=
  ((Finset.range (n + 1)).powerset).filter fun S =>
    (∀ x ∈ S, 0 < x) ∧ S.sum id = n

 
def signedStrictPartitionCount (n : Nat) : Int :=
  ∑ S ∈ StrictPartitionSet n, (-1 : Int) ^ S.card

 

def pentagonalSign (n : Nat) : Int :=
  match (List.range (n + 1)).find? (fun k => n = k * (3 * k - 1) / 2) with
  | some k => (-1 : Int) ^ k
  | none =>
    match (List.range (n + 1)).find? (fun k => 0 < k ∧ n = k * (3 * k + 1) / 2) with
    | some k => (-1 : Int) ^ k
    | none => 0



def topStaircase (S : Finset Nat) : Nat :=
  if h : S.Nonempty then
    let m := S.max' h
    (List.range (m + 1)).takeWhile (fun i => m - i ∈ S) |>.length
  else 0

 
def franklinInv (S : Finset Nat) : Finset Nat :=
  if hne : S.Nonempty then
    let σ := S.min' hne
    let m := S.max' hne
    let t := topStaircase S
    
    let topParts := (Finset.range t).image (m - ·)
    
    let botParts := S \ topParts
    if σ ≤ t then
      if σ = t ∧ (m - t + 1 = σ ∨ σ ∈ topParts) then S 
      else
        
        let topσ := (Finset.range σ).image (m - ·)  
        let shifted := topσ.image (· + 1)            
        let rest := S \ topσ                          
        (rest.erase σ) ∪ shifted                      
    else
      
      
      if m - t = t ∨ t ∈ (S \ topParts) then S       
      else
        let shifted := topParts.image (· - 1)         
        let rest := S \ topParts
        rest ∪ shifted ∪ {t}
  else S


section Helpers

open Finset

private theorem sum_image_succ_qs3 (T : Finset Nat) :
    (T.image (· + 1)).sum id = T.sum id + T.card := by
  have hinj : Set.InjOn (· + 1 : Nat → Nat) ↑T := fun a _ b _ h => Nat.succ_injective h
  rw [Finset.sum_image hinj]
  simp only [id, Finset.sum_add_distrib, Finset.sum_const, Nat.smul_one_eq_cast, Nat.cast_id]

private theorem sum_image_pred_qs3 (T : Finset Nat) (hpos : ∀ x ∈ T, 0 < x) :
    (T.image (· - 1)).sum id + T.card = T.sum id := by
  have hinj : Set.InjOn (· - 1 : Nat → Nat) ↑T :=
    fun a ha b hb (h : a - 1 = b - 1) => by
      have : 1 ≤ a := hpos a (Finset.mem_coe.mp ha)
      have : 1 ≤ b := hpos b (Finset.mem_coe.mp hb); omega
  rw [Finset.sum_image hinj]; simp only [id]
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.cons_eq_insert, Finset.sum_insert has, Finset.sum_insert has,
        Finset.card_insert_of_notMem has]
    have ha := hpos a (Finset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Finset.mem_cons.mpr (Or.inr hx))
    have ih2 : ∑ x ∈ s, (x - 1) + s.card = ∑ x ∈ s, x := by
      have := ih hs (fun x (hx : x ∈ (s : Set Nat)) y (hy : y ∈ (s : Set Nat))
        (heq : x - 1 = y - 1) => by
        have := hs x (Finset.mem_coe.mp hx)
        have := hs y (Finset.mem_coe.mp hy); omega)
      linarith
    omega

 

private theorem takeWhile_length_le'_qs3 {α : Type*} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := (List.takeWhile_prefix p).length_le

private theorem pred_false_at_takeWhile_length'_qs3 {α : Type*} (p : α → Bool) (l : List α)
    (h : (l.takeWhile p).length < l.length) :
    p (l[(l.takeWhile p).length]) = false := by
  have hcat : l.takeWhile p ++ l.dropWhile p = l := List.takeWhile_append_dropWhile
  have hlen : (l.takeWhile p).length + (l.dropWhile p).length = l.length := by
    calc _ = (l.takeWhile p ++ l.dropWhile p).length := (List.length_append ..).symm
      _ = _ := by rw [hcat]
  have hdw_pos : 0 < (l.dropWhile p).length := by omega
  have hget := List.dropWhile_get_zero_not p l hdw_pos
  suffices heq : (l.dropWhile p).get ⟨0, hdw_pos⟩ = l[(l.takeWhile p).length] by
    rw [heq] at hget; exact Bool.eq_false_iff.mpr hget
  have h2 : (l.takeWhile p).length < (l.takeWhile p ++ l.dropWhile p).length := by
    rw [List.length_append]; omega
  calc (l.dropWhile p).get ⟨0, hdw_pos⟩
      = (l.takeWhile p ++ l.dropWhile p)[(l.takeWhile p).length]'h2 := by
        rw [List.getElem_append_right (by omega)]; simp
    _ = l[(l.takeWhile p).length] := by congr 1

 

private theorem topStaircase_pos_qs3 {S : Finset Nat} (hne : S.Nonempty) :
    0 < topStaircase S := by
  unfold topStaircase; simp only [hne, ↓reduceDIte]
  set m := S.max' hne; set p := (fun j => decide (m - j ∈ S)); set l := List.range (m + 1)
  by_contra h_neg; push_neg at h_neg
  have hlen0 : (l.takeWhile p).length = 0 := Nat.le_zero.mp h_neg
  have hl_len : l.length = m + 1 := List.length_range
  have hlt : (l.takeWhile p).length < l.length := by omega
  have hfalse := pred_false_at_takeWhile_length'_qs3 p l hlt
  simp only [l, List.getElem_range, hlen0, p, decide_eq_false_iff_not] at hfalse
  exact hfalse (Finset.max'_mem S hne)

private theorem topStaircase_mem_qs3 {S : Finset Nat} (hne : S.Nonempty) (i : Nat)
    (hi : i < topStaircase S) : S.max' hne - i ∈ S := by
  unfold topStaircase at hi; simp only [hne, ↓reduceDIte] at hi
  set m := S.max' hne; set p := (fun j => decide (m - j ∈ S)); set l := List.range (m + 1)
  have h_pfx := List.takeWhile_prefix p (l := l)
  have h_i_l : i < l.length := Nat.lt_of_lt_of_le hi h_pfx.length_le
  have h_sat := List.mem_takeWhile_imp (List.getElem_mem (l := l.takeWhile p) hi)
  rw [h_pfx.getElem hi] at h_sat
  simp only [l, List.getElem_range] at h_sat
  simpa [p] using h_sat

private theorem topStaircase_stop_qs3 {S : Finset Nat} (hne : S.Nonempty)
    (ht : topStaircase S < S.max' hne + 1) :
    S.max' hne - topStaircase S ∉ S := by
  unfold topStaircase at ht ⊢; simp only [hne, ↓reduceDIte] at ht ⊢
  set m := S.max' hne; set p := (fun j => decide (m - j ∈ S)); set l := List.range (m + 1)
  have h_lt : (l.takeWhile p).length < l.length := by
    rw [show l.length = m + 1 from List.length_range]; exact ht
  have hfalse := pred_false_at_takeWhile_length'_qs3 p l h_lt
  simp only [l, List.getElem_range] at hfalse; simpa [p] using hfalse

private theorem topStaircase_eq_of_qs3 {S : Finset Nat} (hne : S.Nonempty) (n : Nat)
    (hn_le : n ≤ S.max' hne + 1) (hmem : ∀ i, i < n → S.max' hne - i ∈ S)
    (hgap : n < S.max' hne + 1 → S.max' hne - n ∉ S) :
    topStaircase S = n := by
  apply Nat.le_antisymm
  · by_contra h; push_neg at h
    have h_mem_n := topStaircase_mem_qs3 hne n h
    by_cases hn_strict : n < S.max' hne + 1
    · exact hgap hn_strict h_mem_n
    · have h_ts_le : topStaircase S ≤ S.max' hne + 1 := by
        unfold topStaircase; simp only [hne, ↓reduceDIte]
        exact Nat.le_trans (takeWhile_length_le'_qs3 _ _) (by simp [List.length_range])
      omega
  · by_contra h; push_neg at h
    exact topStaircase_stop_qs3 hne (by omega) (hmem (topStaircase S) h)

 

private theorem topParts_subset_qs3 {S : Finset Nat} (hne : S.Nonempty) (k : Nat)
    (hk : k ≤ topStaircase S) :
    (Finset.range k).image (S.max' hne - ·) ⊆ S := by
  intro x hx
  simp only [Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact topStaircase_mem_qs3 hne j (Nat.lt_of_lt_of_le hj hk)

private theorem card_range_image_sub_qs3 (m k : Nat) (hk : k ≤ m + 1) :
    ((Finset.range k).image (m - ·)).card = k := by
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range k
  · intro a ha b hb (hab : m - a = m - b)
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    omega

 

private theorem franklinInv_fixed_le_qs3 {S : Finset Nat} (hne : S.Nonempty)
    (h_le : S.min' hne ≤ topStaircase S)
    (h_fixed : S.min' hne = topStaircase S ∧
      (S.max' hne - topStaircase S + 1 = S.min' hne ∨
       S.min' hne ∈ (Finset.range (topStaircase S)).image (S.max' hne - ·))) :
    franklinInv S = S := by
  unfold franklinInv; split
  · rename_i hne'
    simp only [show S.min' hne' = S.min' hne from rfl,
               show S.max' hne' = S.max' hne from rfl,
               h_fixed.1, le_refl, ite_true, true_and]
    have h2 : S.max' hne - topStaircase S + 1 = topStaircase S ∨
        topStaircase S ∈ image (fun x => S.max' hne - x) (range (topStaircase S)) := by
      rcases h_fixed.2 with h | h
      · left; linarith [h_fixed.1]
      · right; rwa [h_fixed.1] at h
    simp only [h2, ite_true]
  · exact absurd hne (by assumption)

private theorem franklinInv_fixed_gt_qs3 {S : Finset Nat} (hne : S.Nonempty)
    (h_gt : ¬(S.min' hne ≤ topStaircase S))
    (h_fixed : S.max' hne - topStaircase S = topStaircase S ∨
      topStaircase S ∈ S \ (Finset.range (topStaircase S)).image (S.max' hne - ·)) :
    franklinInv S = S := by
  unfold franklinInv; split
  · rename_i hne'
    simp only [show S.min' hne' = S.min' hne from rfl,
               show S.max' hne' = S.max' hne from rfl,
               h_gt, ite_false, h_fixed, ite_true]
  · exact absurd hne (by assumption)

private theorem franklinInv_empty_qs3 : franklinInv ∅ = ∅ := by
  simp [franklinInv]

 

private theorem franklinInv_eq_up_qs3 {S : Finset Nat} (hne : S.Nonempty)
    (h_le : S.min' hne ≤ topStaircase S)
    (h_not_fixed : ¬(S.min' hne = topStaircase S ∧
      (S.max' hne - topStaircase S + 1 = S.min' hne ∨
       S.min' hne ∈ (Finset.range (topStaircase S)).image (S.max' hne - ·)))) :
    franklinInv S =
      (S \ (Finset.range (S.min' hne)).image (S.max' hne - ·)).erase (S.min' hne) ∪
      ((Finset.range (S.min' hne)).image (S.max' hne - ·)).image (· + 1) := by
  unfold franklinInv; split
  · rename_i hne'
    simp only [show S.min' hne' = S.min' hne from rfl,
               show S.max' hne' = S.max' hne from rfl,
               h_le, ite_true, h_not_fixed, ite_false]
  · exact absurd hne (by assumption)

private theorem franklinInv_eq_down_qs3 {S : Finset Nat} (hne : S.Nonempty)
    (h_gt : ¬(S.min' hne ≤ topStaircase S))
    (h_not_fixed : ¬(S.max' hne - topStaircase S = topStaircase S ∨
      topStaircase S ∈ S \ (Finset.range (topStaircase S)).image (S.max' hne - ·))) :
    franklinInv S =
      (S \ (Finset.range (topStaircase S)).image (S.max' hne - ·)) ∪
      ((Finset.range (topStaircase S)).image (S.max' hne - ·)).image (· - 1) ∪
      {topStaircase S} := by
  unfold franklinInv; split
  · rename_i hne'
    simp only [show S.min' hne' = S.min' hne from rfl,
               show S.max' hne' = S.max' hne from rfl,
               h_gt, ite_false, h_not_fixed, ite_false]
  · exact absurd hne (by assumption)

private theorem card_image_succ'_qs3 (T : Finset Nat) : (T.image (· + 1)).card = T.card :=
  Finset.card_image_of_injective T (fun _ _ h => by omega)

private theorem card_image_pred'_qs3 (T : Finset Nat) (hpos : ∀ x ∈ T, 0 < x) :
    (T.image (· - 1)).card = T.card :=
  Finset.card_image_of_injOn (fun a ha b hb (h : a - 1 = b - 1) => by
    have := hpos a (Finset.mem_coe.mp ha); have := hpos b (Finset.mem_coe.mp hb); omega)

end Helpers

 

open Finset in
 
theorem franklinInv_sum (S : Finset Nat) (hpos : ∀ x ∈ S, 0 < x) :
    (franklinInv S).sum id = S.sum id := by
  unfold franklinInv; split
  · rename_i hne
    simp only []
    set σ := S.min' hne; set m := S.max' hne; set t := topStaircase S
    split
    · rename_i h_le; split
      · rfl
      · rename_i h_nf
        set T := (range σ).image (m - ·) with hT_def
        have hT_sub : T ⊆ S := topParts_subset_qs3 hne σ h_le
        have hσ_S : σ ∈ S := Finset.min'_mem S hne
        have hσ_le_m : σ ≤ m := Finset.min'_le S m (Finset.max'_mem S hne)
        have hT_card : T.card = σ := card_range_image_sub_qs3 m σ (by omega)
        have hσ_not_T : σ ∉ T := by
          simp only [T, Finset.mem_image, Finset.mem_range]
          rintro ⟨j, hj, heq⟩
          by_cases hσt : σ < t
          · have h_mσ : m - σ ∈ S := topStaircase_mem_qs3 hne σ hσt
            have : σ ≤ m - σ := Finset.min'_le S (m - σ) h_mσ; omega
          · have hσ_eq_t : σ = t := Nat.le_antisymm h_le (Nat.not_lt.mp hσt)
            have hm_eq : m - j = σ := ‹_›
            exact h_nf ⟨hσ_eq_t, Or.inr (by
              rw [hσ_eq_t]; simp [Finset.mem_image, Finset.mem_range]
              exact ⟨j, hσ_eq_t ▸ hj, hσ_eq_t ▸ hm_eq⟩)⟩
        have hσ_sdiff : σ ∈ S \ T := Finset.mem_sdiff.mpr ⟨hσ_S, hσ_not_T⟩
        have hdisj : Disjoint ((S \ T).erase σ) (T.image (· + 1)) := by
          rw [Finset.disjoint_left]; intro x hx_l hx_r
          have hx_erase := Finset.mem_erase.mp hx_l
          have hx_S := (Finset.mem_sdiff.mp hx_erase.2).1
          have hx_notT := (Finset.mem_sdiff.mp hx_erase.2).2
          have hx_le : x ≤ m := Finset.le_max' S x hx_S
          rw [Finset.mem_image] at hx_r; obtain ⟨y, hy, rfl⟩ := hx_r
          simp only [T, Finset.mem_image, Finset.mem_range] at hy
          obtain ⟨j, hj, rfl⟩ := hy
          have hj_pos : 1 ≤ j := by omega
          have hmem : m - (j - 1) ∈ T := by
            simp [T, Finset.mem_image, Finset.mem_range]; exact ⟨j - 1, by omega, by omega⟩
          have : m - j + 1 = m - (j - 1) := by omega
          rw [this] at hx_notT; exact hx_notT hmem
        calc ((S \ T).erase σ ∪ T.image (· + 1)).sum id
            = ((S \ T).erase σ).sum id + (T.image (· + 1)).sum id := Finset.sum_union hdisj
          _ = ((S \ T).erase σ).sum id + (T.sum id + σ) := by rw [sum_image_succ_qs3, hT_card]
          _ = (S \ T).sum id + T.sum id := by
              have := Finset.sum_erase_add (S \ T) id hσ_sdiff; simp only [id] at this ⊢; omega
          _ = S.sum id := Finset.sum_sdiff hT_sub
    · rename_i h_gt; split
      · rfl
      · rename_i h_nf
        have h_gt' : t < σ := Nat.lt_of_not_le h_gt
        set T := (range t).image (m - ·) with hT_def
        have hT_sub : T ⊆ S := topParts_subset_qs3 hne t le_rfl
        have ht_pos : 0 < t := topStaircase_pos_qs3 hne
        have hT_card : T.card = t := card_range_image_sub_qs3 m t (by
          have := Finset.min'_le S m (Finset.max'_mem S hne); omega)
        have hT_pos : ∀ x ∈ T, 0 < x := fun x hx => hpos x (hT_sub hx)
        have ht_not_S : t ∉ S := by intro h; have := Finset.min'_le S t h; omega
        have hm_gt_2t : m > 2 * t := by
          have h_mt1 : m - (t - 1) ∈ S := topStaircase_mem_qs3 hne (t - 1) (by omega)
          have : σ ≤ m - (t - 1) := Finset.min'_le S _ h_mt1; omega
        have hdisj_rs : Disjoint (S \ T) (T.image (· - 1)) := by
          rw [Finset.disjoint_left]; intro x hx_r hx_s
          have hx_notT := (Finset.mem_sdiff.mp hx_r).2
          rw [Finset.mem_image] at hx_s; obtain ⟨y, hy, rfl⟩ := hx_s
          simp only [T, Finset.mem_image, Finset.mem_range] at hy
          obtain ⟨j, hj, rfl⟩ := hy
          by_cases hjt : j + 1 < t
          · have hmem : m - (j + 1) ∈ T := by
              simp [T, Finset.mem_image, Finset.mem_range]; exact ⟨j + 1, hjt, rfl⟩
            have heq : m - j - 1 = m - (j + 1) := by omega
            rw [heq] at hx_notT; exact hx_notT hmem
          · have hjeq : j = t - 1 := by omega
            have heq : m - j - 1 = m - t := by omega
            rw [heq] at hx_r
            exact topStaircase_stop_qs3 hne (by omega) (Finset.mem_sdiff.mp hx_r).1
        have ht_not_union : t ∉ (S \ T) ∪ T.image (· - 1) := by
          simp only [Finset.mem_union, not_or]
          refine ⟨fun h => ht_not_S (Finset.mem_sdiff.mp h).1, ?_⟩
          intro h; rw [Finset.mem_image] at h; obtain ⟨y, hy, hyt⟩ := h
          simp [T, Finset.mem_image, Finset.mem_range] at hy
          obtain ⟨j, hj, rfl⟩ := hy; omega
        have hdisj_all : Disjoint ((S \ T) ∪ T.image (· - 1)) {t} := by
          rw [Finset.disjoint_right]; intro x hx
          simp only [Finset.mem_singleton] at hx; subst hx; exact ht_not_union
        calc ((S \ T) ∪ T.image (· - 1) ∪ {t}).sum id
            = ((S \ T) ∪ T.image (· - 1)).sum id + ({t} : Finset Nat).sum id :=
              Finset.sum_union hdisj_all
          _ = ((S \ T).sum id + (T.image (· - 1)).sum id) + t := by
              rw [Finset.sum_union hdisj_rs, Finset.sum_singleton]; simp [id]
          _ = (S \ T).sum id + T.sum id := by
              have h_pred := sum_image_pred_qs3 T hT_pos; rw [hT_card] at h_pred; omega
          _ = S.sum id := Finset.sum_sdiff hT_sub
  · rfl

open Finset in
 
theorem franklinInv_pos (S : Finset Nat) (hpos : ∀ x ∈ S, 0 < x) :
    ∀ x ∈ franklinInv S, 0 < x := by
  unfold franklinInv; split
  · rename_i hne; simp only []; split
    · rename_i h_le; split
      · exact hpos
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_image] at hx
        rcases hx with ⟨_, hxS, _⟩ | ⟨y, _, rfl⟩
        · exact hpos x hxS
        · omega
    · rename_i h_gt; split
      · exact hpos
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
                    Finset.mem_singleton] at hx
        rcases hx with (⟨hxS, _⟩ | ⟨y, hy, rfl⟩) | rfl
        · exact hpos x hxS
        · have hyT : y ∈ (range (topStaircase S)).image (S.max' hne - ·) :=
            Finset.mem_image.mpr hy
          have hyS := topParts_subset_qs3 hne (topStaircase S) le_rfl hyT
          have := hpos y hyS
          have hm_gt_2t : S.max' hne > 2 * topStaircase S := by
            have h_mt1 := topStaircase_mem_qs3 hne (topStaircase S - 1) (by
              exact Nat.sub_lt (topStaircase_pos_qs3 hne) Nat.one_pos)
            have := Finset.min'_le S _ h_mt1
            have := Nat.lt_of_not_le h_gt; omega
          obtain ⟨j, hj, rfl⟩ := hy
          simp only [Finset.mem_range] at hj; omega
        · exact topStaircase_pos_qs3 hne
  · exact hpos

 
theorem franklinInv_mem_StrictPartitionSet {n : Nat} {S : Finset Nat}
    (hS : S ∈ StrictPartitionSet n) :
    franklinInv S ∈ StrictPartitionSet n := by
  simp only [StrictPartitionSet, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  obtain ⟨hS_sub, hS_pos, hS_sum⟩ := hS
  refine ⟨?_, franklinInv_pos S hS_pos, ?_⟩
  · intro x hx; simp only [Finset.mem_range]
    have hx_pos := franklinInv_pos S hS_pos x hx
    have hx_le : x ≤ (franklinInv S).sum id := by
      calc x = id x := rfl
        _ ≤ (franklinInv S).sum id :=
          Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    rw [franklinInv_sum S hS_pos, hS_sum] at hx_le; omega
  · rw [franklinInv_sum S hS_pos, hS_sum]

section InvolutiveHelpers

open Finset

private theorem cancel_up_down_qs3 (S T : Finset Nat) (σ : Nat)
    (hT_sub : T ⊆ S) (hσ_mem : σ ∈ S) (hσ_not_T : σ ∉ T) :
    (S \ T).erase σ ∪ T ∪ {σ} = S := by
  ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ((⟨_, hxS, _⟩ | hxT) | rfl) <;> [exact hxS; exact hT_sub hxT; exact hσ_mem]
  · intro hxS
    by_cases hxT : x ∈ T
    · exact Or.inl (Or.inr hxT)
    · by_cases hxσ : x = σ
      · exact Or.inr hxσ
      · exact Or.inl (Or.inl ⟨hxσ, hxS, hxT⟩)

private theorem all_gt_sigma_qs3 (S : Finset Nat) (hne : S.Nonempty) (hpos : ∀ x ∈ S, 0 < x)
    (h_le : S.min' hne ≤ topStaircase S) :
    ∀ x ∈ (S \ (range (S.min' hne)).image (S.max' hne - ·)).erase (S.min' hne) ∪
           ((range (S.min' hne)).image (S.max' hne - ·)).image (· + 1),
    S.min' hne < x := by
  set σ := S.min' hne; set m := S.max' hne; set T := (range σ).image (m - ·)
  intro x hx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_image,
              Finset.mem_range] at hx
  rcases hx with ⟨hne', hxS, _⟩ | ⟨y, hy, rfl⟩
  · have := Finset.min'_le S x hxS; omega
  · simp only [T, Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    have hT_sub : T ⊆ S := topParts_subset_qs3 hne σ h_le
    have := Finset.min'_le S (m - i) (hT_sub (by
      simp [T, Finset.mem_image, Finset.mem_range]; exact ⟨i, hi, rfl⟩))
    omega

end InvolutiveHelpers

open Finset in
 
theorem franklinInv_involutive (S : Finset Nat) (hpos : ∀ x ∈ S, 0 < x) :
    franklinInv (franklinInv S) = S := by
  by_cases hne : S.Nonempty
  · by_cases hfixed : franklinInv S = S
    · conv_lhs => rw [hfixed]; exact hfixed
    · by_cases h_le : S.min' hne ≤ topStaircase S
      · 
        have h_nf : ¬(S.min' hne = topStaircase S ∧
            (S.max' hne - topStaircase S + 1 = S.min' hne ∨
             S.min' hne ∈ (range (topStaircase S)).image (S.max' hne - ·))) :=
          fun h => hfixed (franklinInv_fixed_le_qs3 hne h_le h)
        set σ := S.min' hne; set m := S.max' hne
        set T := (range σ).image (m - ·)
        set S' := (S \ T).erase σ ∪ T.image (· + 1) with hS'_def
        have hT_sub : T ⊆ S := topParts_subset_qs3 hne σ h_le
        have hσ_pos : 0 < σ := hpos σ (Finset.min'_mem S hne)
        have hσ_le_m : σ ≤ m := Finset.min'_le S m (Finset.max'_mem S hne)
        have hσ_mem : σ ∈ S := Finset.min'_mem S hne
        have hσ_not_T : σ ∉ T := by
          simp only [T, Finset.mem_image, Finset.mem_range]; rintro ⟨j, hj, heq⟩
          by_cases hσt : σ < topStaircase S
          · have := Finset.min'_le S (m - σ) (topStaircase_mem_qs3 hne σ hσt); omega
          · exact h_nf ⟨Nat.le_antisymm h_le (Nat.not_lt.mp hσt),
              Or.inr (by rw [Nat.le_antisymm h_le (Nat.not_lt.mp hσt)]
                         simp [Finset.mem_image, Finset.mem_range]
                         exact ⟨j, Nat.le_antisymm h_le (Nat.not_lt.mp hσt) ▸ hj,
                                Nat.le_antisymm h_le (Nat.not_lt.mp hσt) ▸ heq⟩)⟩
        have h_fS : franklinInv S = S' := franklinInv_eq_up_qs3 hne h_le h_nf
        have hm1_mem : m + 1 ∈ S' := Finset.mem_union.mpr (Or.inr (by
          simp [T, Finset.mem_image, Finset.mem_range]; exact ⟨0, hσ_pos, by omega⟩))
        have hS'_ne : S'.Nonempty := ⟨m + 1, hm1_mem⟩
        have hmax_S' : S'.max' hS'_ne = m + 1 := by
          apply Nat.le_antisymm
          · apply Finset.max'_le; intro x hx
            simp only [S', Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff,
                        Finset.mem_image, Finset.mem_range] at hx
            rcases hx with ⟨_, hxS, _⟩ | ⟨y, hy, rfl⟩
            · exact Nat.le_succ_of_le (Finset.le_max' S x hxS)
            · simp [T, Finset.mem_image, Finset.mem_range] at hy
              obtain ⟨i, hi, rfl⟩ := hy; omega
          · exact Finset.le_max' S' _ hm1_mem
        have h_ts_S' : topStaircase S' = σ := by
          apply topStaircase_eq_of_qs3 hS'_ne σ (by rw [hmax_S']; omega)
          · intro i hi; rw [hmax_S']
            apply Finset.mem_union.mpr; right
            simp [T, Finset.mem_image, Finset.mem_range]; exact ⟨i, hi, by omega⟩
          · intro _; rw [hmax_S']
            simp only [S', Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff,
                        Finset.mem_image, Finset.mem_range, not_or]
            refine ⟨?_, ?_⟩
            · rintro ⟨_, _, hnotT⟩
              exact hnotT (by simp [T, Finset.mem_image, Finset.mem_range]
                              exact ⟨σ - 1, by omega, by omega⟩)
            · rintro ⟨y, hy, heq⟩
              simp [T, Finset.mem_image, Finset.mem_range] at hy
              obtain ⟨i, hi, rfl⟩ := hy; omega
        have h_all_gt := all_gt_sigma_qs3 S hne hpos h_le
        have hmin_S'_gt : ¬(S'.min' hS'_ne ≤ topStaircase S') := by
          rw [h_ts_S']; intro hle
          have := h_all_gt (S'.min' hS'_ne) (Finset.min'_mem S' hS'_ne); omega
        have h_nf_S' : ¬(S'.max' hS'_ne - topStaircase S' = topStaircase S' ∨
            topStaircase S' ∈ S' \ (range (topStaircase S')).image (S'.max' hS'_ne - ·)) := by
          rw [hmax_S', h_ts_S']; push_neg; refine ⟨?_, ?_⟩
          · intro heq
            by_cases hσt : σ < topStaircase S
            · have := Finset.min'_le S (m - σ) (topStaircase_mem_qs3 hne σ hσt); omega
            · exact h_nf ⟨Nat.le_antisymm h_le (Nat.not_lt.mp hσt), Or.inl (by omega)⟩
          · intro hmem; have := h_all_gt σ (Finset.mem_sdiff.mp hmem).1; omega
        have h_inv_S' : franklinInv S' =
            (S' \ (range σ).image ((m + 1) - ·)) ∪
            ((range σ).image ((m + 1) - ·)).image (· - 1) ∪ {σ} := by
          have := franklinInv_eq_down_qs3 hS'_ne hmin_S'_gt h_nf_S'
          rwa [hmax_S', h_ts_S'] at this
        have hT'_eq : (range σ).image ((m + 1) - ·) = T.image (· + 1) := by
          ext x; simp only [Finset.mem_image, Finset.mem_range, T]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨m - j, ⟨j, hj, rfl⟩, by omega⟩
          · rintro ⟨y, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, by omega⟩
        have hS'_diff : S' \ T.image (· + 1) = (S \ T).erase σ := by
          ext x; simp only [S', Finset.mem_sdiff, Finset.mem_union]; constructor
          · rintro ⟨hx | hx, hn⟩
            · exact hx
            · exact absurd hx hn
          · intro hx
            refine ⟨Or.inl hx, ?_⟩
            intro hx_img
            have hx_not_T := (Finset.mem_erase.mp hx).2 |> Finset.mem_sdiff.mp |>.2
            rw [Finset.mem_image] at hx_img; obtain ⟨y, hy, rfl⟩ := hx_img
            simp [T, Finset.mem_image, Finset.mem_range] at hy
            obtain ⟨j, hj, rfl⟩ := hy
            have hxS := (Finset.mem_erase.mp hx).2 |> Finset.mem_sdiff.mp |>.1
            have hx_le := Finset.le_max' S (m - j + 1) hxS
            have : j ≥ 1 := by omega
            exact hx_not_T (by simp [T, Finset.mem_image, Finset.mem_range]
                               exact ⟨j - 1, by omega, by omega⟩)
        have hT_roundtrip : (T.image (· + 1)).image (· - 1) = T := by
          ext x; simp only [Finset.mem_image, T, Finset.mem_range]; constructor
          · rintro ⟨y, ⟨z, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩; exact ⟨j, hj, by omega⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨m - j + 1, ⟨m - j, ⟨j, hj, rfl⟩, rfl⟩, by omega⟩
        calc franklinInv (franklinInv S)
            = franklinInv S' := by rw [h_fS]
          _ = (S' \ (range σ).image ((m + 1) - ·)) ∪
              ((range σ).image ((m + 1) - ·)).image (· - 1) ∪ {σ} := h_inv_S'
          _ = (S' \ T.image (· + 1)) ∪ (T.image (· + 1)).image (· - 1) ∪ {σ} := by
              rw [hT'_eq]
          _ = (S \ T).erase σ ∪ T ∪ {σ} := by rw [hS'_diff, hT_roundtrip]
          _ = S := cancel_up_down_qs3 S T σ hT_sub hσ_mem hσ_not_T
      · 
        have h_nf : ¬(S.max' hne - topStaircase S = topStaircase S ∨
            topStaircase S ∈ S \ (range (topStaircase S)).image (S.max' hne - ·)) :=
          fun h => hfixed (franklinInv_fixed_gt_qs3 hne h_le h)
        set σ := S.min' hne; set m := S.max' hne; set t := topStaircase S
        set T := (range t).image (m - ·)
        set Td := T.image (· - 1)
        set S' := (S \ T) ∪ Td ∪ {t} with hS'_def
        have hT_sub : T ⊆ S := topParts_subset_qs3 hne t le_rfl
        have ht_pos : 0 < t := topStaircase_pos_qs3 hne
        have hσ_gt_t : t < σ := Nat.lt_of_not_le h_le
        have hσ_le_m : σ ≤ m := Finset.min'_le S m (Finset.max'_mem S hne)
        have ht_not_S : t ∉ S := by intro h; have := Finset.min'_le S t h; omega
        have hm_gt_2t : m > 2 * t := by
          have h_mt1 := topStaircase_mem_qs3 hne (t - 1) (by omega)
          have := Finset.min'_le S _ h_mt1; omega
        have hmt_not_S : m - t ∉ S := topStaircase_stop_qs3 hne (by omega)
        have h_fS : franklinInv S = S' := franklinInv_eq_down_qs3 hne h_le h_nf
        have ht_mem : t ∈ S' := Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
        have hS'_ne : S'.Nonempty := ⟨t, ht_mem⟩
        have hmin_S' : S'.min' hS'_ne = t := by
          apply Nat.le_antisymm (Finset.min'_le S' t ht_mem)
          apply Finset.le_min'; intro x hx
          rcases Finset.mem_union.mp hx with hx_left | hx_t
          · rcases Finset.mem_union.mp hx_left with hx_ST | hx_Td
            · have := Finset.min'_le S x (Finset.mem_sdiff.mp hx_ST).1; omega
            · rw [Finset.mem_image] at hx_Td; obtain ⟨y, hy, rfl⟩ := hx_Td
              simp [T, Finset.mem_image, Finset.mem_range] at hy
              obtain ⟨j, hj, rfl⟩ := hy; omega
          · rw [Finset.mem_singleton] at hx_t; omega
        have hm1_mem : m - 1 ∈ S' := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (by
          simp only [Td, T, Finset.mem_image, Finset.mem_range]
          exact ⟨m, ⟨0, ht_pos, rfl⟩, by omega⟩))))
        have hmax_S' : S'.max' hS'_ne = m - 1 := by
          apply Nat.le_antisymm
          · apply Finset.max'_le; intro x hx
            simp only [S', Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range,
                        Finset.mem_singleton] at hx
            rcases hx with (⟨hxS, hx_notT⟩ | hx_Td) | rfl
            · have hx_le := Finset.le_max' S x hxS
              by_contra h; push_neg at h; have : x ≥ m - t + 1 := by omega
              exact hx_notT (by simp [T, Finset.mem_image, Finset.mem_range]
                                exact ⟨m - x, by omega, by omega⟩)
            · simp only [Td, T, Finset.mem_image, Finset.mem_range] at hx_Td
              obtain ⟨y, ⟨j, hj, rfl⟩, rfl⟩ := hx_Td; omega
            · omega
          · exact Finset.le_max' S' _ hm1_mem
        have hTd_eq : Td = (range t).image ((m - 1) - ·) := by
          ext x; simp only [Td, T, Finset.mem_image, Finset.mem_range]; constructor
          · rintro ⟨y, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, by omega⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨m - j, ⟨j, hj, rfl⟩, by omega⟩
        have h_ts_ge : t ≤ topStaircase S' := by
          by_contra h; push_neg at h
          have h_ts_lt : topStaircase S' < S'.max' hS'_ne + 1 := by rw [hmax_S']; omega
          have hstop := topStaircase_stop_qs3 hS'_ne h_ts_lt
          rw [hmax_S'] at hstop
          have : m - 1 - topStaircase S' ∈ Td := by
            simp only [Td, T, Finset.mem_image, Finset.mem_range]
            exact ⟨m - (topStaircase S'), ⟨topStaircase S', h, rfl⟩, by omega⟩
          exact hstop (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr this))))
        have h_le_S' : S'.min' hS'_ne ≤ topStaircase S' := by rw [hmin_S']; exact h_ts_ge
        have h_nf_S' : ¬(S'.min' hS'_ne = topStaircase S' ∧
            (S'.max' hS'_ne - topStaircase S' + 1 = S'.min' hS'_ne ∨
             S'.min' hS'_ne ∈ (range (topStaircase S')).image (S'.max' hS'_ne - ·))) := by
          rw [hmin_S', hmax_S']; intro ⟨h_eq, h_or⟩
          rcases h_or with h1 | h2
          · push_neg at h_nf; rw [← h_eq] at h1; omega
          · rw [← h_eq] at h2
            simp only [Finset.mem_image, Finset.mem_range] at h2
            obtain ⟨j, hj, heq⟩ := h2; omega
        have h_inv_S' : franklinInv S' =
            (S' \ (range t).image ((m - 1) - ·)).erase t ∪
            ((range t).image ((m - 1) - ·)).image (· + 1) := by
          have := franklinInv_eq_up_qs3 hS'_ne h_le_S' h_nf_S'
          rwa [hmin_S', hmax_S'] at this
        have hS'_diff_Td : S' \ Td = (S \ T) ∪ {t} := by
          ext x; simp only [S', Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨(hST | hTd) | ht, hnotTd⟩
            · exact Or.inl hST
            · exact absurd hTd hnotTd
            · exact Or.inr ht
          · rintro (hST | rfl)
            · refine ⟨Or.inl (Or.inl hST), ?_⟩
              intro hxTd
              simp only [Td, T, Finset.mem_image, Finset.mem_range] at hxTd
              obtain ⟨y, ⟨j, hj, rfl⟩, rfl⟩ := hxTd
              have hxS := hST.1
              have hx_notT := hST.2
              by_cases hjt : j = t - 1
              · have heq : m - j - 1 = m - t := by omega
                rw [heq] at hxS; exact hmt_not_S hxS
              · exact hx_notT (by simp [T, Finset.mem_image, Finset.mem_range]
                                  exact ⟨j + 1, by omega, by omega⟩)
            · refine ⟨Or.inr rfl, ?_⟩
              intro htTd
              simp only [Td, T, Finset.mem_image, Finset.mem_range] at htTd
              obtain ⟨y, ⟨j, hj, hjeq⟩, hyeq⟩ := htTd; omega
        have h_erase_t : ((S \ T) ∪ {t}).erase t = S \ T := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨hne', hST | rfl⟩
            · exact hST
            · exact absurd rfl hne'
          · intro hST; exact ⟨by intro h; exact ht_not_S (h ▸ hST.1), Or.inl hST⟩
        have hTd_up : Td.image (· + 1) = T := by
          ext x; simp only [Td, T, Finset.mem_image, Finset.mem_range]; constructor
          · rintro ⟨y, ⟨z, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩; exact ⟨j, hj, by omega⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨m - j - 1, ⟨m - j, ⟨j, hj, rfl⟩, rfl⟩, by omega⟩
        calc franklinInv (franklinInv S)
            = franklinInv S' := by rw [h_fS]
          _ = (S' \ (range t).image ((m - 1) - ·)).erase t ∪
              ((range t).image ((m - 1) - ·)).image (· + 1) := h_inv_S'
          _ = (S' \ Td).erase t ∪ Td.image (· + 1) := by rw [hTd_eq]
          _ = ((S \ T) ∪ {t}).erase t ∪ T := by rw [hS'_diff_Td, hTd_up]
          _ = (S \ T) ∪ T := by rw [h_erase_t]
          _ = S := Finset.sdiff_union_of_subset hT_sub
  · have := Finset.not_nonempty_iff_eq_empty.mp hne; subst this; simp [franklinInv]


open Finset in
 
theorem franklinInv_card (S : Finset Nat) (hpos : ∀ x ∈ S, 0 < x)
    (hne_inv : franklinInv S ≠ S) :
    (franklinInv S).card + 1 = S.card ∨ S.card + 1 = (franklinInv S).card := by
  have hne : S.Nonempty := by
    by_contra h
    have h_empty := Finset.not_nonempty_iff_eq_empty.mp h; subst h_empty
    exact hne_inv franklinInv_empty_qs3
  by_cases h_le : S.min' hne ≤ topStaircase S
  · by_cases h_fixed : S.min' hne = topStaircase S ∧
        (S.max' hne - topStaircase S + 1 = S.min' hne ∨
         S.min' hne ∈ (range (topStaircase S)).image (S.max' hne - ·))
    · exfalso; exact hne_inv (franklinInv_fixed_le_qs3 hne h_le h_fixed)
    · left
      rw [franklinInv_eq_up_qs3 hne h_le h_fixed]
      set σ := S.min' hne; set m := S.max' hne; set T := (range σ).image (m - ·)
      have hT_sub : T ⊆ S := topParts_subset_qs3 hne σ h_le
      have hσ_S : σ ∈ S := Finset.min'_mem S hne
      have hσ_le_m : σ ≤ m := Finset.min'_le S m (Finset.max'_mem S hne)
      have hT_card : T.card = σ := card_range_image_sub_qs3 m σ (by omega)
      have hσ_not_T : σ ∉ T := by
        simp only [T, Finset.mem_image, Finset.mem_range]
        rintro ⟨j, hj, heq⟩
        by_cases hσt : σ < topStaircase S
        · have := Finset.min'_le S (m - σ) (topStaircase_mem_qs3 hne σ hσt); omega
        · exact h_fixed ⟨Nat.le_antisymm h_le (Nat.not_lt.mp hσt),
            Or.inr (by rw [Nat.le_antisymm h_le (Nat.not_lt.mp hσt)]
                       simp [Finset.mem_image, Finset.mem_range]
                       exact ⟨j, Nat.le_antisymm h_le (Nat.not_lt.mp hσt) ▸ hj,
                              Nat.le_antisymm h_le (Nat.not_lt.mp hσt) ▸ heq⟩)⟩
      have hσ_sdiff : σ ∈ S \ T := Finset.mem_sdiff.mpr ⟨hσ_S, hσ_not_T⟩
      have hdisj : Disjoint ((S \ T).erase σ) (T.image (· + 1)) := by
        rw [Finset.disjoint_left]; intro x hx_l hx_r
        have hx_S := ((Finset.mem_erase.mp hx_l).2 |> Finset.mem_sdiff.mp).1
        have hx_le : x ≤ m := Finset.le_max' S x hx_S
        rw [Finset.mem_image] at hx_r; obtain ⟨y, hy, rfl⟩ := hx_r
        simp only [T, Finset.mem_image, Finset.mem_range] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        have : 1 ≤ j := by omega
        have hmem : m - (j - 1) ∈ T := by
          simp [T, Finset.mem_image, Finset.mem_range]; exact ⟨j - 1, by omega, by omega⟩
        have : m - j + 1 = m - (j - 1) := by omega
        have hx_notT := ((Finset.mem_erase.mp hx_l).2 |> Finset.mem_sdiff.mp).2
        rw [this] at hx_notT; exact hx_notT hmem
      have hT_le_S : T.card ≤ S.card := Finset.card_le_card hT_sub
      have hσ_lt_S : σ < S.card := by
        have := Finset.card_pos.mpr ⟨σ, hσ_sdiff⟩
        have := Finset.card_sdiff_of_subset hT_sub; omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hσ_sdiff,
          card_image_succ'_qs3, hT_card, Finset.card_sdiff_of_subset hT_sub]; omega
  · by_cases h_fixed : S.max' hne - topStaircase S = topStaircase S ∨
        topStaircase S ∈ S \ (range (topStaircase S)).image (S.max' hne - ·)
    · exfalso; exact hne_inv (franklinInv_fixed_gt_qs3 hne h_le h_fixed)
    · right
      rw [franklinInv_eq_down_qs3 hne h_le h_fixed]
      set m := S.max' hne; set t := topStaircase S; set T := (range t).image (m - ·)
      have hT_sub : T ⊆ S := topParts_subset_qs3 hne t le_rfl
      have hT_pos : ∀ x ∈ T, 0 < x := fun x hx => hpos x (hT_sub hx)
      have h_gt : t < S.min' hne := Nat.lt_of_not_le h_le
      have hT_card : T.card = t := card_range_image_sub_qs3 m t (by
        have := Finset.min'_le S m (Finset.max'_mem S hne); omega)
      have ht_not_S : t ∉ S := by intro h; have := Finset.min'_le S t h; omega
      have ht_pos : 0 < t := topStaircase_pos_qs3 hne
      have hm_gt_2t : m > 2 * t := by
        have h_mt1 := topStaircase_mem_qs3 hne (t - 1) (by omega)
        have := Finset.min'_le S _ h_mt1; omega
      have hdisj_rs : Disjoint (S \ T) (T.image (· - 1)) := by
        rw [Finset.disjoint_left]; intro x hx_r hx_s
        have hx_notT := (Finset.mem_sdiff.mp hx_r).2
        rw [Finset.mem_image] at hx_s; obtain ⟨y, hy, rfl⟩ := hx_s
        simp only [T, Finset.mem_image, Finset.mem_range] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        by_cases hjt : j + 1 < t
        · have : m - j - 1 = m - (j + 1) := by omega
          rw [this] at hx_notT
          exact hx_notT (by simp [T, Finset.mem_image, Finset.mem_range]; exact ⟨j+1, hjt, rfl⟩)
        · have : m - j - 1 = m - t := by omega
          rw [this] at hx_r
          exact topStaircase_stop_qs3 hne (by omega) (Finset.mem_sdiff.mp hx_r).1
      have ht_not_union : t ∉ (S \ T) ∪ T.image (· - 1) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨fun h => ht_not_S (Finset.mem_sdiff.mp h).1,
               fun h => by rw [Finset.mem_image] at h; obtain ⟨y, hy, hyt⟩ := h;
                           simp [T, Finset.mem_image, Finset.mem_range] at hy;
                           obtain ⟨j, hj, rfl⟩ := hy; omega⟩
      have hdisj_all : Disjoint ((S \ T) ∪ T.image (· - 1)) {t} := by
        rw [Finset.disjoint_right]; intro x hx
        simp only [Finset.mem_singleton] at hx; subst hx; exact ht_not_union
      have hT_le_S : T.card ≤ S.card := Finset.card_le_card hT_sub
      rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hdisj_rs,
          Finset.card_singleton, card_image_pred'_qs3 T hT_pos, hT_card,
          Finset.card_sdiff_of_subset hT_sub]; omega

 

section FixedPointCharacterization

open Finset


private theorem fixed_implies_pentagonal_qs3 {S : Finset Nat} (hne : S.Nonempty)
    (hpos : ∀ x ∈ S, 0 < x) (hfixed : franklinInv S = S) :
    (∃ k, k ≥ 1 ∧ (S = Finset.Icc k (2 * k - 1) ∨ S = Finset.Icc (k + 1) (2 * k))) := by
  have hσ_pos : 0 < S.min' hne := hpos _ (Finset.min'_mem S hne)
  have ht_pos : 0 < topStaircase S := topStaircase_pos_qs3 hne
  have hσ_le_m : S.min' hne ≤ S.max' hne := Finset.min'_le S _ (Finset.max'_mem S hne)
  by_cases h_le : S.min' hne ≤ topStaircase S
  · 
    by_contra h_no_pent; push_neg at h_no_pent
    have h_fc : S.min' hne = topStaircase S ∧ (S.max' hne - topStaircase S + 1 = S.min' hne ∨
        S.min' hne ∈ (range (topStaircase S)).image (S.max' hne - ·)) := by
      by_contra h_nfc
      have h_eq := franklinInv_eq_up_qs3 hne h_le h_nfc; rw [hfixed] at h_eq
      have hm1 : S.max' hne + 1 ∈ (S \ (range (S.min' hne)).image (S.max' hne - ·)).erase (S.min' hne) ∪
          ((range (S.min' hne)).image (S.max' hne - ·)).image (· + 1) :=
        Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨S.max' hne, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hσ_pos, by omega⟩, by omega⟩))
      rw [← h_eq] at hm1
      exact absurd (Finset.le_max' S _ hm1) (by omega)
    have hσ_eq_t := h_fc.1
    have hm_bound : S.max' hne = 2 * S.min' hne - 1 := by
      rcases h_fc.2 with h | h
      · have : S.min' hne ≤ S.max' hne - topStaircase S + 1 := by omega
        omega
      · simp [Finset.mem_image, Finset.mem_range] at h
        obtain ⟨j, hj, heq⟩ := h
        have hj_lt : j < S.min' hne := hσ_eq_t ▸ hj
        have := Finset.min'_le S (S.max' hne - (S.min' hne - 1)) (by
          have : S.min' hne - 1 < topStaircase S := by omega
          exact topStaircase_mem_qs3 hne _ this)
        omega
    have hT_sub := topParts_subset_qs3 hne (S.min' hne) h_le
    have hS_eq : S = Icc (S.min' hne) (2 * S.min' hne - 1) := by
      apply Finset.Subset.antisymm
      · intro x hx; exact Finset.mem_Icc.mpr
          ⟨Finset.min'_le S x hx, by have := Finset.le_max' S x hx; omega⟩
      · intro x hx
        have hx_ge := (Finset.mem_Icc.mp hx).1
        have hx_le := (Finset.mem_Icc.mp hx).2
        have hx_le_m : x ≤ S.max' hne := by omega
        have h_idx : S.max' hne - x < S.min' hne := by omega
        have h_val : S.max' hne - (S.max' hne - x) = x := by omega
        exact hT_sub (Finset.mem_image.mpr ⟨S.max' hne - x, Finset.mem_range.mpr h_idx, h_val⟩)
    exact absurd hS_eq (h_no_pent (S.min' hne) hσ_pos).1
  · 
    by_contra h_no_pent; push_neg at h_no_pent
    have h_fc : S.max' hne - topStaircase S = topStaircase S ∨
        topStaircase S ∈ S \ (range (topStaircase S)).image (S.max' hne - ·) := by
      by_contra h_nfc
      have h_eq := franklinInv_eq_down_qs3 hne h_le h_nfc; rw [hfixed] at h_eq
      have : topStaircase S ∉ S := by
        intro h; have := Finset.min'_le S _ h; exact absurd h_le (by omega)
      have ht_mem : topStaircase S ∈ (S \ (range (topStaircase S)).image (S.max' hne - ·)) ∪
          ((range (topStaircase S)).image (S.max' hne - ·)).image (· - 1) ∪ {topStaircase S} :=
        Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
      rw [← h_eq] at ht_mem; exact this ht_mem
    rcases h_fc with h | h
    · have hT_sub := topParts_subset_qs3 hne (topStaircase S) le_rfl
      have hS_eq : S = Icc (topStaircase S + 1) (2 * topStaircase S) := by
        apply Finset.Subset.antisymm
        · intro x hx; exact Finset.mem_Icc.mpr
            ⟨by have := Finset.min'_le S x hx; omega,
             by have := Finset.le_max' S x hx; omega⟩
        · intro x hx
          have hx_ge := (Finset.mem_Icc.mp hx).1
          have hx_le := (Finset.mem_Icc.mp hx).2
          have hx_le_m : x ≤ S.max' hne := by omega
          exact hT_sub (by simp [Finset.mem_image, Finset.mem_range]
                           exact ⟨S.max' hne - x, by omega, by omega⟩)
      exact absurd hS_eq (h_no_pent (topStaircase S) ht_pos).2
    · 
      have : topStaircase S ∉ S := by
        intro hm; have := Finset.min'_le S _ hm; exact absurd h_le (by omega)
      exact this (Finset.mem_sdiff.mp h).1


private theorem icc_min'_qs3 (a b : Nat) (h : a ≤ b) :
    (Icc a b).min' ⟨a, Finset.mem_Icc.mpr ⟨le_refl _, h⟩⟩ = a := by
  apply le_antisymm
  · apply Finset.min'_le; exact Finset.mem_Icc.mpr ⟨le_refl _, h⟩
  · apply Finset.le_min'; intro x hx; exact (Finset.mem_Icc.mp hx).1

private theorem icc_max'_qs3 (a b : Nat) (h : a ≤ b) :
    (Icc a b).max' ⟨b, Finset.mem_Icc.mpr ⟨h, le_refl _⟩⟩ = b := by
  apply le_antisymm
  · apply Finset.max'_le; intro x hx; exact (Finset.mem_Icc.mp hx).2
  · apply Finset.le_max'; exact Finset.mem_Icc.mpr ⟨h, le_refl _⟩

private theorem icc_ts_A_qs3 (k : Nat) (hk : 1 ≤ k) : topStaircase (Icc k (2 * k - 1)) = k := by
  have hne : (Icc k (2 * k - 1)).Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
  apply topStaircase_eq_of_qs3 hne k (by rw [icc_max'_qs3 k (2*k-1) (by omega)]; omega)
  · intro i hi; rw [icc_max'_qs3 k (2*k-1) (by omega)]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _; rw [icc_max'_qs3 k (2*k-1) (by omega)]
    simp only [Finset.mem_Icc, not_and_or, not_le]; left; omega

private theorem icc_ts_B_qs3 (k : Nat) (hk : 1 ≤ k) : topStaircase (Icc (k + 1) (2 * k)) = k := by
  have hne : (Icc (k+1) (2*k)).Nonempty := ⟨k+1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
  apply topStaircase_eq_of_qs3 hne k (by rw [icc_max'_qs3 (k+1) (2*k) (by omega)]; omega)
  · intro i hi; rw [icc_max'_qs3 (k+1) (2*k) (by omega)]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _; rw [icc_max'_qs3 (k+1) (2*k) (by omega)]
    simp only [Finset.mem_Icc, not_and_or, not_le]; left; omega

private theorem pentagonal_implies_fixed_qs3 {S : Finset Nat} (_hne : S.Nonempty)
    (_hpos : ∀ x ∈ S, 0 < x)
    (h : ∃ k, k ≥ 1 ∧ (S = Finset.Icc k (2 * k - 1) ∨ S = Finset.Icc (k + 1) (2 * k))) :
    franklinInv S = S := by
  obtain ⟨k, hk, hS | hS⟩ := h
  · rw [hS]
    have hne := (⟨k, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩ : (Icc k (2*k-1)).Nonempty)
    apply franklinInv_fixed_le_qs3 hne
    · rw [icc_min'_qs3 k (2*k-1) (by omega), icc_ts_A_qs3 k hk]
    · rw [icc_min'_qs3 k (2*k-1) (by omega), icc_max'_qs3 k (2*k-1) (by omega), icc_ts_A_qs3 k hk]
      exact ⟨rfl, Or.inl (by omega)⟩
  · rw [hS]
    have hne := (⟨k+1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩ : (Icc (k+1) (2*k)).Nonempty)
    apply franklinInv_fixed_gt_qs3 hne
    · rw [icc_min'_qs3 (k+1) (2*k) (by omega), icc_ts_B_qs3 k hk]; omega
    · left; rw [icc_max'_qs3 (k+1) (2*k) (by omega), icc_ts_B_qs3 k hk]; omega

private theorem franklinInv_fixed_iff_pentagonal_qs3 {S : Finset Nat} (hne : S.Nonempty)
    (hpos : ∀ x ∈ S, 0 < x) :
    franklinInv S = S ↔
      (∃ k, k ≥ 1 ∧ (S = Finset.Icc k (2 * k - 1) ∨ S = Finset.Icc (k + 1) (2 * k))) :=
  ⟨fixed_implies_pentagonal_qs3 hne hpos, pentagonal_implies_fixed_qs3 hne hpos⟩

end FixedPointCharacterization

 

section PentagonalArithmetic

open Finset

private theorem even_pent_qs3 (a : Nat) : 2 ∣ (a + 1) * (3 * a + 2) := by
  induction a with
  | zero => exact ⟨1, by decide⟩
  | succ n ih => obtain ⟨m, hm⟩ := ih; exact ⟨m + 3 * n + 4, by nlinarith⟩

private theorem pent_A_inj_qs3 {a b : Nat} (h : a * (3 * a - 1) / 2 = b * (3 * b - 1) / 2) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exfalso; simp only [Nat.zero_mul, Nat.zero_div] at h
    obtain ⟨m, hm⟩ := even_pent_qs3 b
    rw [show 3*(b+1)-1 = 3*b+2 from by omega] at h
    rw [hm, Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at h
    have : m ≥ 1 := by nlinarith
    omega
  · exfalso; simp only [Nat.zero_mul, Nat.zero_div] at h
    obtain ⟨m, hm⟩ := even_pent_qs3 a
    rw [show 3*(a+1)-1 = 3*a+2 from by omega] at h
    rw [hm, Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at h
    have : m ≥ 1 := by nlinarith
    omega
  · rw [show 3*(a+1)-1 = 3*a+2 from by omega, show 3*(b+1)-1 = 3*b+2 from by omega] at h
    obtain ⟨ma, hma⟩ := even_pent_qs3 a; obtain ⟨mb, hmb⟩ := even_pent_qs3 b
    rw [hma, hmb, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
        Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at h
    have h2 : (a+1)*(3*a+2) = (b+1)*(3*b+2) := by nlinarith
    have h3 : ((a:Int)-b) * (3*(↑a+↑b)+5) = 0 := by push_cast at h2 ⊢; nlinarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · omega
    · exfalso; linarith [Int.natCast_nonneg a, Int.natCast_nonneg b]

private theorem even_pent_B_qs3 (a : Nat) (ha : 0 < a) : 2 ∣ a * (3 * a + 1) := by
  rcases a with _ | n; · omega
  induction n with
  | zero => exact ⟨2, by decide⟩
  | succ k ih => obtain ⟨m, hm⟩ := ih (by omega); exact ⟨m + 3 * k + 5, by nlinarith⟩

private theorem pent_B_inj_qs3 {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : a * (3 * a + 1) / 2 = b * (3 * b + 1) / 2) : a = b := by
  obtain ⟨ma, hma⟩ := even_pent_B_qs3 a ha; obtain ⟨mb, hmb⟩ := even_pent_B_qs3 b hb
  rw [hma, hmb, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
      Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at h
  have h2 : a * (3 * a + 1) = b * (3 * b + 1) := by nlinarith
  have h3 : ((a : Int) - b) * (3 * (↑a + ↑b) + 1) = 0 := by push_cast at h2 ⊢; nlinarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact_mod_cast show (a : Int) = b by linarith
  · exfalso; linarith [Int.natCast_nonneg a, Int.natCast_nonneg b]

private theorem pent_B_not_A_qs3 {k j : Nat} (hk : 0 < k)
    (h : k * (3 * k + 1) / 2 = j * (3 * j - 1) / 2) : False := by
  rcases j with _ | j
  · simp only [Nat.zero_mul, Nat.zero_div] at h
    obtain ⟨m, hm⟩ := even_pent_B_qs3 k hk
    rw [hm, Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at h
    have : m ≥ 1 := by nlinarith
    omega
  · rw [show 3*(j+1)-1 = 3*j+2 from by omega] at h
    obtain ⟨mk, hmk⟩ := even_pent_B_qs3 k hk; obtain ⟨mj, hmj⟩ := even_pent_qs3 j
    rw [hmk, hmj, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
        Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at h
    have h2 : k * (3*k+1) = (j+1) * (3*j+2) := by nlinarith
    by_cases hkj : k ≤ j
    · nlinarith [Nat.mul_le_mul_right (3*k+1) (show k ≤ j from hkj)]
    · push_neg at hkj; by_cases hkj2 : k = j + 1
      · subst hkj2; nlinarith
      · nlinarith [Nat.mul_le_mul_right (3*(j+2)+1) (show j + 2 ≤ k from by omega)]

private lemma weight_int_qs3 (D B A k : Int)
    (h_sdiff : D + B = A) (h2k : A * 2 = 2 * k * (2 * k - 1))
    (hk2 : B * 2 = k * (k - 1)) :
    2 * D = k * (3 * k - 1) := by nlinarith

private lemma weight_B_int_qs3 (D B A k : Int)
    (h_sdiff : D + B = A) (h2k : A * 2 = (2 * k + 1) * (2 * k))
    (hk2 : B * 2 = (k + 1) * k) :
    2 * D = k * (3 * k + 1) := by nlinarith

private theorem type_A_weight_qs3 (k : Nat) (hk : 1 ≤ k) :
    (Finset.Icc k (2*k-1)).sum id = k * (3 * k - 1) / 2 := by
  obtain ⟨p, hp⟩ := even_pent_qs3 (k-1)
  rw [show k-1+1 = k from by omega, show 3*(k-1)+2 = 3*k-1 from by omega] at hp
  suffices h : 2 * (Finset.Icc k (2*k-1)).sum id = k * (3*k-1) by omega
  have h_eq : Finset.Icc k (2*k-1) = Finset.range (2*k) \ Finset.range k := by
    ext x; simp [Finset.mem_range, Finset.mem_Icc]; omega
  rw [h_eq]; simp only [id]
  have h_sub : Finset.range k ⊆ Finset.range (2*k) := by
    intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
  set A := (Finset.range (2*k)).sum fun x => x
  set B := (Finset.range k).sum fun x => x
  set D := (Finset.range (2*k) \ Finset.range k).sum fun x => x
  have h_sdiff := (Finset.sum_sdiff h_sub (f := fun x => x)).symm
  have h2k_mul := Finset.sum_range_id_mul_two (2*k)
  have hk2_mul := Finset.sum_range_id_mul_two k
  have h_sdiff_int : (D : Int) + B = A := by exact_mod_cast h_sdiff.symm
  have hA_eq : A = (Finset.range (2*k)).sum id := by simp [A, id]
  have hB_eq : B = (Finset.range k).sum id := by simp [B, id]
  have h2k_mul : A * 2 = (2*k) * (2*k-1) := by rw [hA_eq]; exact Finset.sum_range_id_mul_two (2*k)
  have hk2_mul : B * 2 = k * (k-1) := by rw [hB_eq]; exact Finset.sum_range_id_mul_two k
  have h2k_add : A * 2 + 2 * k = 2 * k * (2 * k) := by
    suffices (↑(A*2+2*k) : Int) = ↑(2*k*(2*k)) by exact_mod_cast this
    push_cast; have : (↑(2*k-1) : Int) = 2*↑k-1 := by omega
    nlinarith
  have hk2_add : B * 2 + k = k * k := by
    suffices (↑(B*2+k) : Int) = ↑(k*k) by exact_mod_cast this
    push_cast; have : (↑(k-1) : Int) = ↑k-1 := by omega
    nlinarith
  have h2k_int : (A : Int) * 2 = 2 * ↑k * (2 * ↑k - 1) := by
    have : (A : Int) * 2 + 2 * ↑k = 2 * ↑k * (2 * ↑k) := by exact_mod_cast h2k_add
    linarith
  have hk2_int : (B : Int) * 2 = ↑k * (↑k - 1) := by
    have : (B : Int) * 2 + ↑k = ↑k * ↑k := by exact_mod_cast hk2_add
    linarith
  have h := weight_int_qs3 ↑D ↑B ↑A ↑k h_sdiff_int h2k_int hk2_int
  exact_mod_cast show (2 * D : Int) = ↑(k * (3*k-1)) by
    rw [show (↑(k*(3*k-1)) : Int) = ↑k * ↑(3*k-1) from by push_cast; ring]
    rw [show (↑(3*k-1) : Int) = 3*↑k - 1 from by omega]; exact h

private theorem type_B_weight_qs3 (k : Nat) (hk : 1 ≤ k) :
    (Finset.Icc (k+1) (2*k)).sum id = k * (3 * k + 1) / 2 := by
  obtain ⟨p, hp⟩ := even_pent_B_qs3 k hk
  suffices h : 2 * (Finset.Icc (k+1) (2*k)).sum id = k * (3*k+1) by omega
  have h_eq : Finset.Icc (k+1) (2*k) = Finset.range (2*k+1) \ Finset.range (k+1) := by
    ext x; simp [Finset.mem_range, Finset.mem_Icc]; omega
  rw [h_eq]; simp only [id]
  have h_sub : Finset.range (k+1) ⊆ Finset.range (2*k+1) := by
    intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
  set A := (Finset.range (2*k+1)).sum fun x => x
  set B := (Finset.range (k+1)).sum fun x => x
  set D := (Finset.range (2*k+1) \ Finset.range (k+1)).sum fun x => x
  have h_sdiff := (Finset.sum_sdiff h_sub (f := fun x => x)).symm
  have h_sdiff_int : (D : Int) + B = A := by exact_mod_cast h_sdiff.symm
  have h2k_mul := Finset.sum_range_id_mul_two (2*k+1)
  have hk2_mul := Finset.sum_range_id_mul_two (k+1)
  have h2k_int : (A : Int) * 2 = (2*↑k+1) * (2*↑k) := by
    have : A * 2 = (2*k+1) * (2*k+1-1) := h2k_mul
    have : (A : Int) * 2 = ↑((2*k+1) * (2*k+1-1)) := by exact_mod_cast this
    simp only [show 2*k+1-1 = 2*k from by omega] at this; exact_mod_cast this
  have hk2_int : (B : Int) * 2 = (↑k+1) * ↑k := by
    have : B * 2 = (k+1) * ((k+1)-1) := hk2_mul
    have : (B : Int) * 2 = ↑((k+1) * ((k+1)-1)) := by exact_mod_cast this
    simp only [show (k+1)-1 = k from by omega] at this; exact_mod_cast this
  have h := weight_B_int_qs3 ↑D ↑B ↑A ↑k h_sdiff_int h2k_int hk2_int
  exact_mod_cast show (2 * D : Int) = ↑(k*(3*k+1)) by push_cast; linarith



private theorem identify_fixed_qs3 {n : Nat} (hn : 0 < n) {S : Finset Nat}
    (hS : S ∈ StrictPartitionSet n) (hf : franklinInv S = S) :
    ∃ k, k ≥ 1 ∧ (S = Finset.Icc k (2*k-1) ∧ n = k*(3*k-1)/2 ∨
                    S = Finset.Icc (k+1) (2*k) ∧ n = k*(3*k+1)/2) := by
  have hne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h
    simp [StrictPartitionSet, Finset.mem_filter] at hS; omega
  have hpos : ∀ x ∈ S, 0 < x := by simp [StrictPartitionSet, Finset.mem_filter] at hS; exact hS.2.1
  have hw := (by simp [StrictPartitionSet, Finset.mem_filter] at hS; exact hS.2.2 : S.sum id = n)
  rw [franklinInv_fixed_iff_pentagonal_qs3 hne hpos] at hf
  obtain ⟨k, hk, hSk | hSk⟩ := hf
  · exact ⟨k, hk, Or.inl ⟨hSk, by rw [hSk] at hw; rw [← hw, type_A_weight_qs3 k hk]⟩⟩
  · exact ⟨k, hk, Or.inr ⟨hSk, by rw [hSk] at hw; rw [← hw, type_B_weight_qs3 k hk]⟩⟩

private theorem icc_A_mem_SPS_qs3 (k : Nat) (hk : 1 ≤ k) :
    Finset.Icc k (2*k-1) ∈ StrictPartitionSet (k*(3*k-1)/2) := by
  simp only [StrictPartitionSet, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_, type_A_weight_qs3 k hk⟩
  · intro x hx; exact Finset.mem_range.mpr (by
      have hle : x ≤ (Finset.Icc k (2*k-1)).sum id := by
        calc x = ({x} : Finset Nat).sum id := by simp
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hx)
      rw [type_A_weight_qs3 k hk] at hle; omega)
  · intro x hx; have := (Finset.mem_Icc.mp hx).1; omega

private theorem icc_B_mem_SPS_qs3 (k : Nat) (hk : 1 ≤ k) :
    Finset.Icc (k+1) (2*k) ∈ StrictPartitionSet (k*(3*k+1)/2) := by
  simp only [StrictPartitionSet, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_, type_B_weight_qs3 k hk⟩
  · intro x hx; exact Finset.mem_range.mpr (by
      have hle : x ≤ (Finset.Icc (k+1) (2*k)).sum id := by
        calc x = ({x} : Finset Nat).sum id := by simp
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hx)
      rw [type_B_weight_qs3 k hk] at hle; omega)
  · intro x hx; have := (Finset.mem_Icc.mp hx).1; omega

private theorem type_A_fixed_qs3 (k : Nat) (hk : 1 ≤ k) :
    franklinInv (Finset.Icc k (2*k-1)) = Finset.Icc k (2*k-1) :=
  (pentagonal_implies_fixed_qs3
    ⟨k, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
    (fun x hx => by have := (Finset.mem_Icc.mp hx).1; omega)
    ⟨k, hk, Or.inl rfl⟩)

private theorem type_B_fixed_qs3 (k : Nat) (hk : 1 ≤ k) :
    franklinInv (Finset.Icc (k+1) (2*k)) = Finset.Icc (k+1) (2*k) :=
  (pentagonal_implies_fixed_qs3
    ⟨k+1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
    (fun x hx => by have := (Finset.mem_Icc.mp hx).1; omega)
    ⟨k, hk, Or.inr rfl⟩)

private theorem pent_le_A_qs3 (k : Nat) (hk : 1 ≤ k) : k ≤ k * (3*k-1) / 2 := by
  rcases k with _ | k; · omega
  obtain ⟨m, hm⟩ := even_pent_qs3 k
  have : m ≥ k + 1 := by nlinarith
  have h3 : (k+1) * (3*(k+1)-1) = 2*m := by rw [show 3*(k+1)-1 = 3*k+2 from by omega]; exact hm
  omega

private theorem pent_le_B_qs3 (k : Nat) (hk : 1 ≤ k) : k ≤ k * (3*k+1) / 2 := by
  obtain ⟨m, hm⟩ := even_pent_B_qs3 k (by omega)
  suffices m ≥ k by omega
  nlinarith

end PentagonalArithmetic

 

section FinalAssembly

open Finset

private theorem hpos_of_mem_qs3 {n : Nat} {S : Finset Nat} (hS : S ∈ StrictPartitionSet n) :
    ∀ x ∈ S, 0 < x := by
  simp only [StrictPartitionSet, Finset.mem_filter, Finset.mem_powerset] at hS; exact hS.2.1

private theorem sign_cancel_qs3 {S : Finset Nat} (hpos : ∀ x ∈ S, 0 < x)
    (hne : franklinInv S ≠ S) :
    (-1 : Int) ^ S.card + (-1 : Int) ^ (franklinInv S).card = 0 := by
  rcases franklinInv_card S hpos hne with h | h
  · rw [show S.card = (franklinInv S).card + 1 from by omega]; ring_nf
  · rw [show (franklinInv S).card = S.card + 1 from by omega]; ring_nf

private theorem sum_nonfixed_zero_qs3 (n : Nat) :
    ∑ S ∈ (StrictPartitionSet n).filter (fun S => franklinInv S ≠ S),
      (-1 : Int) ^ S.card = 0 := by
  apply Finset.sum_involution (fun S _ => franklinInv S)
  · intro S hS; exact sign_cancel_qs3 (hpos_of_mem_qs3 (Finset.mem_filter.mp hS).1) (Finset.mem_filter.mp hS).2
  · intro S hS _; exact (Finset.mem_filter.mp hS).2
  · intro S hS
    rw [Finset.mem_filter]; refine ⟨franklinInv_mem_StrictPartitionSet (Finset.mem_filter.mp hS).1, ?_⟩
    intro heq; rw [franklinInv_involutive S (hpos_of_mem_qs3 (Finset.mem_filter.mp hS).1)] at heq
    exact (Finset.mem_filter.mp hS).2 heq.symm
  · intro S hS; exact franklinInv_involutive S (hpos_of_mem_qs3 (Finset.mem_filter.mp hS).1)

private theorem fixed_sum_eq_pentagonalSign_qs3 (n : Nat) :
    ∑ S ∈ (StrictPartitionSet n).filter (fun S => franklinInv S = S), (-1:Int)^S.card =
    pentagonalSign n := by
  rcases n with _ | n
  · decide
  · simp only [pentagonalSign]; split
    · rename_i k hfind
      have hpred := (List.find?_eq_some_iff_append.mp hfind).1
      simp only [decide_eq_true_eq] at hpred
      have hk : 1 ≤ k := by rcases k with _ | k <;> [simp at hpred; omega]
      have hfilt : (StrictPartitionSet (n+1)).filter (fun S => franklinInv S = S) = {Icc k (2*k-1)} := by
        ext S; simp only [mem_filter, mem_singleton]; constructor
        · intro ⟨hS, hf⟩
          obtain ⟨j, hj, (⟨hSj, hnj⟩ | ⟨hSj, hnj⟩)⟩ := identify_fixed_qs3 (by omega) hS hf
          · have := pent_A_inj_qs3 (show j*(3*j-1)/2 = k*(3*k-1)/2 by omega); subst this; exact hSj
          · exact absurd (show j*(3*j+1)/2 = k*(3*k-1)/2 by omega) (fun h => pent_B_not_A_qs3 (by omega) h)
        · intro h; subst h
          exact ⟨by rw [hpred]; exact icc_A_mem_SPS_qs3 k hk, type_A_fixed_qs3 k hk⟩
      rw [hfilt, sum_singleton]; congr 1; rw [Nat.card_Icc]; omega
    · 
      rename_i h_nA_raw
      have h_nA : ∀ j ∈ List.range (n+1+1), ¬(decide (n+1 = j*(3*j-1)/2) = true) := by
        rwa [List.find?_eq_none] at h_nA_raw
      split
      · rename_i k hfind
        have hpred := (List.find?_eq_some_iff_append.mp hfind).1
        simp only [decide_eq_true_eq] at hpred
        have hk : 1 ≤ k := hpred.1
        have hfilt : (StrictPartitionSet (n+1)).filter (fun S => franklinInv S = S) = {Icc (k+1) (2*k)} := by
          ext S; simp only [mem_filter, mem_singleton]; constructor
          · intro ⟨hS, hf⟩
            obtain ⟨j, hj, (⟨hSj, hnj⟩ | ⟨hSj, hnj⟩)⟩ := identify_fixed_qs3 (by omega) hS hf
            · exfalso
              have hj_range : j ∈ List.range (n+1+1) := List.mem_range.mpr (by
                have := pent_le_A_qs3 j hj; omega)
              have := h_nA j hj_range; simp [hnj] at this
            · have := pent_B_inj_qs3 (show 0 < j by omega) (show 0 < k by omega) (show j*(3*j+1)/2 = k*(3*k+1)/2 by omega)
              subst this; exact hSj
          · intro h; subst h
            exact ⟨by rw [hpred.2]; exact icc_B_mem_SPS_qs3 k hk, type_B_fixed_qs3 k hk⟩
        rw [hfilt, sum_singleton]; congr 1; rw [Nat.card_Icc]; omega
      · rename_i h_nB_raw
        have h_nB : ∀ j ∈ List.range (n+1+1), ¬(decide (0 < j ∧ n+1 = j*(3*j+1)/2) = true) := by
          rwa [List.find?_eq_none] at h_nB_raw
        suffices h : (StrictPartitionSet (n+1)).filter (fun S => franklinInv S = S) = ∅ by
          rw [h, sum_empty]
        ext S; simp only [mem_filter]; constructor
        · intro ⟨hS, hf⟩
          obtain ⟨k, hk, (⟨_, hnk⟩ | ⟨_, hnk⟩)⟩ := identify_fixed_qs3 (by omega) hS hf
          · exact absurd (h_nA k (List.mem_range.mpr (by have := pent_le_A_qs3 k hk; omega))) (by simp [hnk])
          · have hk_range := List.mem_range.mpr (show k < n+1+1 by have := pent_le_B_qs3 k hk; omega)
            have := h_nB k hk_range
            simp only [decide_eq_true_eq] at this
            exact absurd ⟨by omega, hnk⟩ this
        · simp

end FinalAssembly

 




theorem euler_pentagonal_combinatorial (n : Nat) :
    signedStrictPartitionCount n = pentagonalSign n := by
  simp only [signedStrictPartitionCount]
  have h_split := Finset.sum_filter_add_sum_filter_not (StrictPartitionSet n)
    (fun S => franklinInv S ≠ S) (fun S => (-1 : Int) ^ S.card)
  have h_nf := sum_nonfixed_zero_qs3 n
  have : ∑ S ∈ StrictPartitionSet n, (-1 : Int) ^ S.card =
      ∑ S ∈ (StrictPartitionSet n).filter (fun S => ¬(franklinInv S ≠ S)), (-1 : Int) ^ S.card := by
    linarith [h_split]
  rw [this]; simp only [ne_eq, not_not]
  exact fixed_sum_eq_pentagonalSign_qs3 n

end QseriesFormalization.PartI.Ch04Franklin
end

/- QseriesFormalization.Chapter19 -/
section
namespace QseriesFormalization
namespace PartIV
namespace Ch19

open QseriesFormalization.Ch01 (partitionCount)
open PowerSeries




 
noncomputable def partitionGenFun (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  Nat.Partition.genFun (fun _ _ => (1 : R))

 
theorem coeff_partitionGenFun_int (n : Nat) :
    (partitionGenFun ℤ).coeff n = (partitionCount n : ℤ) := by
  unfold partitionGenFun
  rw [Nat.Partition.coeff_genFun]
  simp [partitionCount]

 
section EulerProductFormal

open scoped PowerSeries.WithPiTopology

 






theorem partitionGenFun_eq_tprod (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    partitionGenFun R =
      ∏' i, ((1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) := by
  have h := Nat.Partition.genFun_eq_tprod (R := R) (fun _ _ => (1 : R))
  convert h using 2 with i
  congr 1
  ext j
  simp

 

theorem multipliable_one_sub_X_pow_succ (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    Multipliable fun n : ℕ => (1 : R⟦X⟧) - PowerSeries.X ^ (n + 1) :=
  PowerSeries.WithPiTopology.multipliable_one_sub_X_pow R

 






theorem factor_geom_series_identity
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (i : Nat) :
    ((1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) *
      ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) = 1 := by
  have hi : (i + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero i
  have hbase : (PowerSeries.mk 1 : R⟦X⟧) * (1 - PowerSeries.X) = 1 :=
    PowerSeries.mk_one_mul_one_sub_eq_one R
  have h_expanded := congrArg (PowerSeries.expand (i + 1) hi) hbase
  rw [map_mul, map_one, map_sub, map_one, PowerSeries.expand_X] at h_expanded
  
  suffices h_eq : PowerSeries.expand (i + 1) hi (PowerSeries.mk 1 : R⟦X⟧) =
      (1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1)) by
    rw [← h_eq]; exact h_expanded
  
  ext n
  rw [PowerSeries.coeff_expand, map_add]
  rw [show PowerSeries.coeff (R := R) (n / (i + 1))
        (PowerSeries.mk (1 : ℕ → R)) = 1 from
    PowerSeries.coeff_mk (n / (i + 1)) 1]
  
  
  
  have h_summable : Summable fun j : ℕ =>
      (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1)) := by
    have := Nat.Partition.summable_genFun_term (R := R) (fun _ _ => (1 : R)) i
    simpa using this
  have h_coeff_tsum :
      PowerSeries.coeff (R := R) n (∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) =
      ∑' j, PowerSeries.coeff (R := R) n ((PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) :=
    h_summable.map_tsum (PowerSeries.coeff (R := R) n)
      (PowerSeries.WithPiTopology.continuous_coeff R n)
  rw [h_coeff_tsum]
  simp_rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
  
  
  have h_indicator : (∑' j : ℕ, if n = (i + 1) * (j + 1) then (1 : R) else 0)
      = if (i + 1) ∣ n ∧ n ≠ 0 then 1 else 0 := by
    by_cases hn : n = 0
    · subst hn
      have h_zero : ∀ j : ℕ, ((if (0 : ℕ) = (i + 1) * (j + 1) then (1 : R) else 0)) = 0 := fun j => by
        have h_ne : (0 : ℕ) ≠ (i + 1) * (j + 1) := by positivity
        simp [h_ne]
      rw [tsum_congr h_zero, tsum_zero]
      simp
    · by_cases h_dvd : (i + 1) ∣ n
      · obtain ⟨q, hq⟩ := h_dvd
        have hq_pos : q ≠ 0 := fun h => hn (by rw [hq, h, mul_zero])
        obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos
        have hdvd_orig : (i + 1) ∣ n := ⟨q' + 1, hq⟩
        have h_eq : (∑' j : ℕ, if n = (i + 1) * (j + 1) then (1 : R) else 0) = 1 := by
          rw [tsum_eq_single q' (fun j' hj' => by
            have hne : n ≠ (i + 1) * (j' + 1) := by
              rw [hq]; intro habs
              have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) habs
              omega
            simp [hne])]
          simp [hq]
        rw [h_eq]
        simp [hdvd_orig, hn]
      · have h_zero : ∀ j : ℕ, ((if n = (i + 1) * (j + 1) then (1 : R) else 0)) = 0 := fun j => by
          have h_ne : n ≠ (i + 1) * (j + 1) := fun habs => h_dvd ⟨j + 1, habs⟩
          simp [h_ne]
        rw [tsum_congr h_zero, tsum_zero]
        simp [h_dvd]
  rw [h_indicator]
  
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases h_dvd : (i + 1) ∣ n <;> simp [hn0, h_dvd]

end EulerProductFormal

 
theorem coeff_partitionGenFun (R : Type*) [CommSemiring R] (n : Nat) :
    (partitionGenFun R).coeff n = (Fintype.card (Nat.Partition n) : R) := by
  unfold partitionGenFun
  rw [Nat.Partition.coeff_genFun]
  simp

 
theorem coeff_zero_partitionGenFun (R : Type*) [CommSemiring R] :
    (partitionGenFun R).coeff 0 = 1 := by
  rw [coeff_partitionGenFun]
  simp [Ch01.partitionCount_zero]

 
instance powerSeries_charP (R : Type*) [CommSemiring R] (p : Nat) [CharP R p] :
    CharP R⟦X⟧ p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      
      have h0 : (PowerSeries.constantCoeff : R⟦X⟧ →+* R) (n : R⟦X⟧) = 0 := by
        rw [h]; exact map_zero _
      rw [map_natCast] at h0
      exact (CharP.cast_eq_zero_iff R p n).mp h0
    · intro h
      have hR : (n : R) = 0 := (CharP.cast_eq_zero_iff R p n).mpr h
      have hcast : (n : R⟦X⟧) = (PowerSeries.C : R →+* R⟦X⟧) (n : R) :=
        (map_natCast (PowerSeries.C : R →+* R⟦X⟧) n).symm
      rw [hcast, hR, map_zero]

 



theorem PowerSeries.expand_eq_pow_zmod (p : Nat) [Fact (Nat.Prime p)]
    (hp : p ≠ 0) (f : (ZMod p)⟦X⟧) :
    PowerSeries.expand p hp f = f ^ p := by
  have h : (PowerSeries.expand p hp f).map (frobenius (ZMod p) p) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p hp
  have hfrob : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
    ext x; simp [ZMod.pow_card]
  rw [hfrob, PowerSeries.map_id] at h
  simpa using h

 

noncomputable def qPochInfPS (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (partitionGenFun R) 1

 
theorem partitionGenFun_mul_qPochInfPS (R : Type*) [CommRing R] :
    partitionGenFun R * qPochInfPS R = 1 := by
  unfold qPochInfPS
  apply PowerSeries.mul_invOfUnit
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_partitionGenFun]
  rfl

 
theorem qPochInfPS_mul_partitionGenFun (R : Type*) [CommRing R] :
    qPochInfPS R * partitionGenFun R = 1 := by
  rw [mul_comm]
  exact partitionGenFun_mul_qPochInfPS R

 
theorem map_partitionGenFun {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) :
    PowerSeries.map f (partitionGenFun R) = partitionGenFun S := by
  ext n
  rw [PowerSeries.coeff_map, coeff_partitionGenFun, coeff_partitionGenFun]
  simp

 

theorem map_qPochInfPS {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (qPochInfPS R) = qPochInfPS S := by
  
  have h1 : PowerSeries.map f (qPochInfPS R) * partitionGenFun S = 1 := by
    rw [← map_partitionGenFun f, ← map_mul, qPochInfPS_mul_partitionGenFun]
    exact (PowerSeries.map f).map_one
  have h2 : qPochInfPS S * partitionGenFun S = 1 := qPochInfPS_mul_partitionGenFun S
  
  calc PowerSeries.map f (qPochInfPS R)
      = PowerSeries.map f (qPochInfPS R) * (partitionGenFun S * qPochInfPS S) := by
        rw [partitionGenFun_mul_qPochInfPS]; ring
    _ = (PowerSeries.map f (qPochInfPS R) * partitionGenFun S) * qPochInfPS S := by ring
    _ = 1 * qPochInfPS S := by rw [h1]
    _ = qPochInfPS S := one_mul _

section FormalEulerBridge

open scoped PowerSeries.WithPiTopology

 













theorem qPochInfPS_eq_tprod_of_factor_identity
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (h_factor : ∀ i : Nat,
      ((1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) *
        ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) = 1) :
    qPochInfPS R = ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) := by
  
  have h_partJ : HasProd
      (fun i : ℕ => (1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1)))
      (partitionGenFun R) := by
    have hM := (Nat.Partition.multipliable_genFun (R := R) (fun _ _ => 1)).hasProd
    have heq : (fun i : ℕ => (1 : R⟦X⟧) +
        ∑' j, (1 : R) • (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) =
        fun i : ℕ => (1 : R⟦X⟧) +
        ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1)) := by
      funext i; congr 1; ext j; simp
    rw [← heq]
    convert hM using 1
    rw [partitionGenFun_eq_tprod, heq]
  
  have h_partQ : HasProd
      (fun i : ℕ => (1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))
      (∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) :=
    (multipliable_one_sub_X_pow_succ R).hasProd
  
  have h_mul := h_partJ.mul h_partQ
  
  have h_const : (fun i : ℕ =>
      ((1 : R⟦X⟧) + ∑' j, (PowerSeries.X (R := R)) ^ ((i + 1) * (j + 1))) *
        ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) = fun _ => (1 : R⟦X⟧) := by
    funext i; exact h_factor i
  rw [h_const] at h_mul
  
  have h_one_prod : HasProd (fun _ : ℕ => (1 : R⟦X⟧)) 1 := hasProd_one
  have h_eq : partitionGenFun R * ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) = 1 :=
    h_mul.unique h_one_prod
  
  have h_qPoch : qPochInfPS R * partitionGenFun R = 1 := qPochInfPS_mul_partitionGenFun R
  calc qPochInfPS R
      = qPochInfPS R * 1 := (mul_one _).symm
    _ = qPochInfPS R *
          (partitionGenFun R * ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) := by rw [h_eq]
    _ = (qPochInfPS R * partitionGenFun R) *
          ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) := by ring
    _ = 1 * ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) := by rw [h_qPoch]
    _ = ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) := one_mul _

 









theorem qPochInfPS_eq_tprod
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    qPochInfPS R = ∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)) :=
  qPochInfPS_eq_tprod_of_factor_identity R (factor_geom_series_identity R)

 





theorem partial_prod_one_sub_X_pow_succ_coeff_stable
    (R : Type*) [CommRing R] (k N : Nat) (hN : k ≤ N) :
    PowerSeries.coeff k
        (∏ i ∈ Finset.range (N + 1), ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) =
      PowerSeries.coeff k
        (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) := by
  rw [Finset.prod_range_succ]
  
  rw [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun i j =>
      PowerSeries.coeff i (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) *
        PowerSeries.coeff j ((1 : R⟦X⟧) - PowerSeries.X ^ (N + 1))) k]
  
  
  
  
  rw [Finset.sum_range_succ]
  
  
  have h_one_sub : PowerSeries.coeff 0 ((1 : R⟦X⟧) - PowerSeries.X ^ (N + 1)) = 1 := by
    rw [map_sub, PowerSeries.coeff_one]
    simp [PowerSeries.coeff_X_pow]
  rw [show k - k = 0 from Nat.sub_self k, h_one_sub, mul_one]
  
  have h_rest : ∀ i ∈ Finset.range k,
      PowerSeries.coeff i (∏ j ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (j + 1))) *
        PowerSeries.coeff (k - i) ((1 : R⟦X⟧) - PowerSeries.X ^ (N + 1)) = 0 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have h_ki : k - i > 0 := by omega
    have h_ki' : k - i ≤ k := Nat.sub_le k i
    have h_ki_lt : k - i < N + 1 := by omega
    have : PowerSeries.coeff (k - i) ((1 : R⟦X⟧) - PowerSeries.X ^ (N + 1)) = 0 := by
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      have h1 : ¬ (k - i = 0) := by omega
      have h2 : ¬ (k - i = N + 1) := by omega
      simp [h1, h2]
    rw [this, mul_zero]
  rw [Finset.sum_eq_zero h_rest, zero_add]

 


theorem partial_prod_one_sub_X_pow_succ_coeff_eq
    (R : Type*) [CommRing R] (k N M : Nat) (hkN : k ≤ N) (hNM : N ≤ M) :
    PowerSeries.coeff k
        (∏ i ∈ Finset.range M, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) =
      PowerSeries.coeff k
        (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    rw [partial_prod_one_sub_X_pow_succ_coeff_stable R k M (by omega), ih]

section CoeffTprodBridge

open Filter Topology

 



theorem coeff_tprod_one_sub_X_pow_succ
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (k : Nat) :
    PowerSeries.coeff k (∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) =
      PowerSeries.coeff k
        (∏ i ∈ Finset.range (k + 1), ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) := by
  have h_mult := multipliable_one_sub_X_pow_succ R
  
  have h_tendsto : Tendsto
      (fun N : ℕ => ∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)))
      atTop (𝓝 (∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1)))) :=
    h_mult.tendsto_prod_tprod_nat
  
  have h_coeff_tendsto : Tendsto
      (fun N : ℕ =>
        PowerSeries.coeff k (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))))
      atTop (𝓝 (PowerSeries.coeff k (∏' i, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))))) :=
    ((PowerSeries.WithPiTopology.continuous_coeff R k).tendsto _).comp h_tendsto
  
  have h_const_tendsto : Tendsto
      (fun N : ℕ =>
        PowerSeries.coeff k (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))))
      atTop (𝓝 (PowerSeries.coeff k
        (∏ i ∈ Finset.range (k + 1), ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))))) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨k + 1, fun N hN =>
      (partial_prod_one_sub_X_pow_succ_coeff_eq R k (k + 1) N (by omega) hN).symm⟩
  exact tendsto_nhds_unique h_coeff_tendsto h_const_tendsto

end CoeffTprodBridge

end FormalEulerBridge

 
theorem constantCoeff_qPochInfPS (R : Type*) [CommRing R] :
    (PowerSeries.constantCoeff : R⟦X⟧ →+* R) (qPochInfPS R) = 1 := by
  unfold qPochInfPS
  rw [PowerSeries.constantCoeff_invOfUnit]
  rfl

 
theorem qPochInfPS_pow_eq_expand (p : Nat) [Fact (Nat.Prime p)] (hp : p ≠ 0) :
    (qPochInfPS (ZMod p)) ^ p =
      PowerSeries.expand p hp (qPochInfPS (ZMod p)) :=
  (PowerSeries.expand_eq_pow_zmod p hp _).symm

 





theorem coeff_zero_qPochInfPS (R : Type*) [CommRing R] :
    (qPochInfPS R).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_qPochInfPS R

section SignedStrictPartition

open scoped PowerSeries.WithPiTopology

 





end SignedStrictPartition

section BridgeToCh05Pentagonal

open PowerSeries
open scoped PowerSeries.WithPiTopology

 

theorem finite_product_one_sub_X_pow_eq_subset_sum (R : Type*) [CommRing R] (N : Nat) :
    (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) =
      ∑ t ∈ (Finset.range N).powerset,
        (-1 : R⟦X⟧) ^ t.card * PowerSeries.X ^ (∑ i ∈ t, (i + 1)) := by
  rw [Finset.prod_sub (f := fun _ : Nat => (1 : R⟦X⟧)) (g := fun i => PowerSeries.X ^ (i + 1))]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]

 
theorem coeff_neg_one_pow_mul_X_pow (R : Type*) [CommRing R] (k m n : Nat) :
    ((-1 : R⟦X⟧) ^ k * PowerSeries.X ^ m).coeff n =
      if n = m then (-1 : R) ^ k else 0 := by
  have h_neg_one : ((-1 : R⟦X⟧) : R⟦X⟧) = (PowerSeries.C : R →+* R⟦X⟧) (-1) := by
    rw [map_neg, map_one]
  rw [show ((-1 : R⟦X⟧) ^ k) = (PowerSeries.C : R →+* R⟦X⟧) ((-1 : R) ^ k) from by
    rw [h_neg_one, ← map_pow]]
  rw [PowerSeries.coeff_C_mul_X_pow]

 

theorem coeff_finite_product_one_sub_X_pow_succ (R : Type*) [CommRing R] (n N : Nat) :
    (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))).coeff n =
      ∑ t ∈ ((Finset.range N).powerset).filter (fun t => ∑ i ∈ t, (i + 1) = n),
        (-1 : R) ^ t.card := by
  rw [finite_product_one_sub_X_pow_eq_subset_sum]
  rw [map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [coeff_neg_one_pow_mul_X_pow R t.card (∑ i ∈ t, (i + 1)) n]
  by_cases h : ∑ i ∈ t, (i + 1) = n
  · simp [h]
  · have h' : n ≠ ∑ i ∈ t, (i + 1) := fun habs => h habs.symm
    simp [h, h']

 






theorem coeff_finite_product_eq_signedStrictPartitionCount (n : Nat) :
    (∑ t ∈ ((Finset.range (n + 1)).powerset).filter (fun t => ∑ i ∈ t, (i + 1) = n),
        (-1 : ℤ) ^ t.card) =
      QseriesFormalization.PartI.Ch04Franklin.signedStrictPartitionCount n := by
  unfold QseriesFormalization.PartI.Ch04Franklin.signedStrictPartitionCount
  unfold QseriesFormalization.PartI.Ch04Franklin.StrictPartitionSet
  refine Finset.sum_nbij' (fun t => t.image (· + 1)) (fun S => S.image (· - 1))
    ?hi ?hj ?h_li ?h_ri ?h_val
  case hi =>
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨i, hi, hki⟩ := hk
      have h_i := ht.1 hi
      simp only [Finset.mem_range] at h_i ⊢
      
      
      have h_le : i + 1 ≤ n := by
        rw [← ht.2]
        exact Finset.single_le_sum (f := fun i => i + 1)
          (fun _ _ => Nat.zero_le _) hi
      omega
    · intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨_, _, hki⟩ := hk; omega
    · rw [Finset.sum_image (fun a _ b _ h => by omega)]
      exact ht.2
  case hj =>
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    obtain ⟨hSrange, hSpos, hSsum⟩ := hS
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨a, haS, hka⟩ := hk
      have ha_in := hSrange haS
      have ha_pos := hSpos a haS
      simp only [Finset.mem_range] at ha_in ⊢
      omega
    · rw [Finset.sum_image (fun a haS b hbS h => by
        have := hSpos a haS; have := hSpos b hbS; omega)]
      have hcong : ∀ k ∈ S, k - 1 + 1 = k := fun k hk => by
        have := hSpos k hk; omega
      rw [Finset.sum_congr rfl hcong]; exact hSsum
  case h_li =>
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht
    ext i
    simp only [Finset.mem_image]
    refine ⟨fun ⟨k, hk_mem, hk_eq⟩ => ?_, fun hi => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := hk_mem
      have : i = j := by omega
      rw [this]; exact hj
    · refine ⟨i + 1, ⟨i, hi, rfl⟩, by omega⟩
  case h_ri =>
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨_, hSpos, _⟩ := hS
    ext j
    simp only [Finset.mem_image]
    refine ⟨fun ⟨k, hk_mem, hk_eq⟩ => ?_, fun hj => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := hk_mem
      have h_pos := hSpos a ha
      have : a - 1 + 1 = a := by omega
      rw [this] at hk_eq; rw [← hk_eq]; exact ha
    · have h_pos := hSpos j hj
      refine ⟨j - 1, ⟨j, hj, rfl⟩, by omega⟩
  case h_val =>
    intro t _
    rw [Finset.card_image_of_injective _ (fun a b h => by omega)]

end BridgeToCh05Pentagonal

 






theorem coeff_qPochInfPS_eq_coeff_finite_product
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (k : Nat) :
    (qPochInfPS R).coeff k =
      (∏ i ∈ Finset.range (k + 1), ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))).coeff k := by
  rw [qPochInfPS_eq_tprod]
  exact coeff_tprod_one_sub_X_pow_succ R k

 












theorem coeff_qPochInfPS_int_eq_pentagonalSign (n : Nat) :
    (qPochInfPS ℤ).coeff n = QseriesFormalization.PartI.Ch04Franklin.pentagonalSign n := by
  rw [coeff_qPochInfPS_eq_coeff_finite_product ℤ n,
      coeff_finite_product_one_sub_X_pow_succ ℤ n (n + 1),
      coeff_finite_product_eq_signedStrictPartitionCount n,
      QseriesFormalization.PartI.Ch04Franklin.euler_pentagonal_combinatorial n]

 


theorem coeff_qPochInfPS_eq_pentagonalSign
    (R : Type*) [CommRing R] (n : Nat) :
    (qPochInfPS R).coeff n =
      ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign n : ℤ) : R) := by
  rw [← coeff_qPochInfPS_int_eq_pentagonalSign n]
  rw [← map_qPochInfPS (Int.castRingHom R)]
  rw [PowerSeries.coeff_map]
  rfl

 





 
def jacobiTripleSign (n : Nat) : Int :=
  match (List.range (n + 1)).find? (fun k => n = k * (k + 1) / 2) with
  | some k => (-1 : Int) ^ k * (2 * k + 1)
  | none => 0



noncomputable def jacobiThetaPS (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n => ((jacobiTripleSign n : ℤ) : R)

 
@[simp] theorem coeff_jacobiThetaPS (R : Type*) [CommRing R] (n : Nat) :
    (jacobiThetaPS R).coeff n = ((jacobiTripleSign n : ℤ) : R) := by
  unfold jacobiThetaPS; rw [PowerSeries.coeff_mk]











 

theorem coeff_qPochInfPS_eq_coeff_finite_product_of_lt
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (k N : Nat) (hkN : k < N) :
    (qPochInfPS R).coeff k =
      (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))).coeff k := by
  rw [coeff_qPochInfPS_eq_coeff_finite_product]
  exact (partial_prod_one_sub_X_pow_succ_coeff_eq R k (k + 1) N (Nat.le_succ k) hkN).symm

 

theorem trunc_qPochInfPS_eq_trunc_finite_product
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (N : Nat) :
    PowerSeries.trunc N (qPochInfPS R) =
      PowerSeries.trunc N
        (∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) := by
  ext k
  rcases Nat.lt_or_ge k N with hkN | hkN
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos hkN, if_pos hkN]
    exact coeff_qPochInfPS_eq_coeff_finite_product_of_lt R k N hkN
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
        if_neg (not_lt.mpr hkN), if_neg (not_lt.mpr hkN)]

 



theorem coeff_qPochInfPS_pow_eq_coeff_finite_product_pow
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (e k N : Nat) (hkN : k < N) :
    ((qPochInfPS R) ^ e).coeff k =
      ((∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) ^ e).coeff k := by
  have h_trunc := trunc_qPochInfPS_eq_trunc_finite_product R N
  have h_pow : PowerSeries.trunc N ((qPochInfPS R) ^ e) =
      PowerSeries.trunc N
        ((∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))) ^ e) := by
    rw [← PowerSeries.trunc_trunc_pow, h_trunc, PowerSeries.trunc_trunc_pow]
  have hcoeff := congrArg (fun p : Polynomial R => p.coeff k) h_pow
  simp only [PowerSeries.coeff_trunc, if_pos hkN] at hcoeff
  exact hcoeff

 
theorem ramanujan_key_identity (p : Nat) [Fact (Nat.Prime p)] (hp : p ≠ 0) :
    partitionGenFun (ZMod p) * PowerSeries.expand p hp (qPochInfPS (ZMod p)) =
      (qPochInfPS (ZMod p)) ^ (p - 1) := by
  
  have h1 : partitionGenFun (ZMod p) * qPochInfPS (ZMod p) = 1 :=
    partitionGenFun_mul_qPochInfPS (ZMod p)
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  
  have hfrob : (qPochInfPS (ZMod p)) ^ p =
      PowerSeries.expand p hp (qPochInfPS (ZMod p)) :=
    qPochInfPS_pow_eq_expand p hp
  
  have hsplit : (qPochInfPS (ZMod p)) ^ p =
      qPochInfPS (ZMod p) * (qPochInfPS (ZMod p)) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_one_add_one hp]
  
  
  have h2 : partitionGenFun (ZMod p) * (qPochInfPS (ZMod p)) ^ p =
      (qPochInfPS (ZMod p)) ^ (p - 1) := by
    rw [hsplit, ← mul_assoc, h1, one_mul]
  
  rw [← hfrob]
  exact h2

 









 

theorem coeff_eq_of_key_identity (p : Nat) [Fact (Nat.Prime p)] (hp : p ≠ 0) (m : Nat) :
    (partitionGenFun (ZMod p) * PowerSeries.expand p hp (qPochInfPS (ZMod p))).coeff m =
      ((qPochInfPS (ZMod p)) ^ (p - 1)).coeff m :=
  congr_arg (fun f => (PowerSeries.coeff m) f) (ramanujan_key_identity p hp)

 





theorem coeff_mul_expand_of_lt (R : Type*) [CommRing R] (p : Nat) (hp : p ≠ 0)
    (f g : R⟦X⟧) (n r : Nat) (hr : r < p) :
    (f * PowerSeries.expand p hp g).coeff (p * n + r) =
      ∑ k ∈ Finset.range (n + 1), f.coeff (p * (n - k) + r) * g.coeff k := by
  rw [PowerSeries.coeff_mul]
  
  have hterm : ∀ ij ∈ Finset.antidiagonal (p * n + r),
      f.coeff ij.1 * (PowerSeries.expand p hp g).coeff ij.2 =
        if p ∣ ij.2 then f.coeff ij.1 * g.coeff (ij.2 / p) else 0 := by
    intro ij _
    rw [PowerSeries.coeff_expand p hp]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  
  rw [← Finset.sum_filter]
  
  apply Finset.sum_bij' (fun ij _ => ij.2 / p) (fun k _ => (p * (n - k) + r, p * k))
  · 
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
    obtain ⟨hsum, hdvd⟩ := hij
    simp only [Finset.mem_range]
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.mul_div_cancel_left _ (p.pos_of_ne_zero hp)]
    by_contra h; push_neg at h
    have h1 : p * (n + 1) ≤ p * k := Nat.mul_le_mul_left _ h
    have hmul : p * (n + 1) = p * n + p := by ring
    have h3 : p * k ≤ p * n + r := by rw [← hk]; omega
    linarith
  · 
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    simp only [Finset.mem_range] at hk
    refine ⟨?_, ⟨k, rfl⟩⟩
    have : p * (n - k) + r + p * k = p * (n - k) + p * k + r := by ring
    rw [this, ← Nat.mul_add, Nat.sub_add_cancel (by omega : k ≤ n)]
  · 
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
    obtain ⟨hsum, hdvd⟩ := hij
    obtain ⟨k, hk⟩ := hdvd
    simp only [hk, Nat.mul_div_cancel_left _ (p.pos_of_ne_zero hp)]
    have hkn : k ≤ n := by
      by_contra h; push_neg at h
      have h1 : p * (n + 1) ≤ p * k := Nat.mul_le_mul_left _ h
      have hmul : p * (n + 1) = p * n + p := by ring
      have h3 : p * k ≤ p * n + r := by rw [← hk]; omega
      linarith
    have hi : i = p * (n - k) + r := by
      have h_eq : p * (n - k) + p * k = p * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hkn]
      omega
    refine Prod.ext ?_ rfl
    exact hi.symm
  · 
    intro k _
    exact Nat.mul_div_cancel_left _ (p.pos_of_ne_zero hp)
  · 
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
    obtain ⟨hsum, hdvd⟩ := hij
    obtain ⟨k, hk⟩ := hdvd
    have hkn : k ≤ n := by
      by_contra h; push_neg at h
      have h1 : p * (n + 1) ≤ p * k := Nat.mul_le_mul_left _ h
      have hmul : p * (n + 1) = p * n + p := by ring
      have h3 : p * k ≤ p * n + r := by rw [← hk]; omega
      linarith
    simp only [hk, Nat.mul_div_cancel_left _ (p.pos_of_ne_zero hp)]
    have hi : i = p * (n - k) + r := by
      have h_eq : p * (n - k) + p * k = p * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hkn]
      omega
    rw [hi]

 










theorem ramanujan_from_pochInf_vanishes (p : Nat) [Fact (Nat.Prime p)] (hp : p ≠ 0)
    (r : Nat) (hr : r < p)
    (hvanish : ∀ n, ((qPochInfPS (ZMod p)) ^ (p - 1)).coeff (p * n + r) = 0) :
    ∀ n, ((partitionCount (p * n + r) : Nat) : ZMod p) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    
    have hext := coeff_mul_expand_of_lt (ZMod p) p hp
      (partitionGenFun (ZMod p)) (qPochInfPS (ZMod p)) n r hr
    
    have hkey := coeff_eq_of_key_identity p hp (p * n + r)
    rw [hext] at hkey
    
    
    rw [hvanish n] at hkey
    
    
    rw [Finset.sum_range_succ'] at hkey
    simp only [Nat.sub_zero, coeff_zero_qPochInfPS, mul_one] at hkey
    
    
    
    have hzero_sum : ∑ k ∈ Finset.range n,
        (partitionGenFun (ZMod p)).coeff (p * (n - (k + 1)) + r) *
          (qPochInfPS (ZMod p)).coeff (k + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_range] at hk
      have h_lt : n - (k + 1) < n := by omega
      
      rw [coeff_partitionGenFun]
      show ((Fintype.card (Nat.Partition (p * (n - (k + 1)) + r)) : Nat) : ZMod p) *
        _ = 0
      have : ((partitionCount (p * (n - (k + 1)) + r) : Nat) : ZMod p) = 0 := IH _ h_lt
      simp [partitionCount] at this
      rw [this]; ring
    rw [hzero_sum, zero_add] at hkey
    
    rw [coeff_partitionGenFun] at hkey
    show ((partitionCount (p * n + r) : Nat) : ZMod p) = 0
    simp [partitionCount]
    exact hkey

 





 
end Ch19
end PartIV
end QseriesFormalization
end

/- QseriesFormalization.Chapter19_Section5 -/
section
namespace QseriesFormalization
namespace PartIV
namespace Ch19

open PowerSeries

 



noncomputable def section_kr (R : Type*) [CommSemiring R] (k r : ℕ)
    (φ : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => PowerSeries.coeff (R := R) (k * n + r) φ)

@[simp]
theorem coeff_section_kr (R : Type*) [CommSemiring R] (k r n : ℕ)
    (φ : PowerSeries R) :
    PowerSeries.coeff (R := R) n (section_kr R k r φ) =
      PowerSeries.coeff (R := R) (k * n + r) φ := by
  unfold section_kr
  exact PowerSeries.coeff_mk n _

 
end Ch19
end PartIV
end QseriesFormalization
end

/- QseriesFormalization.Chapter01_GenFun -/
section
namespace QseriesFormalization
namespace Ch01

open PowerSeries
open scoped PowerSeries.WithPiTopology

 




theorem coeff_partitionGenFun (n : Nat) :
    (PartIV.Ch19.partitionGenFun ℤ).coeff n = (partitionCount n : ℤ) :=
  PartIV.Ch19.coeff_partitionGenFun_int n

 
end Ch01
end QseriesFormalization
end

/- QseriesFormalization.Chapter17_SectionBridge -/
section
namespace QseriesFormalization
namespace PartIV
namespace Ch17

open PowerSeries
open QseriesFormalization.PartIV.Ch19

 







end Ch17
end PartIV
end QseriesFormalization
end

/- QseriesFormalization.Chapter17_Mod5ResidueAnalysis -/
section
namespace QseriesFormalization
namespace PartIV
namespace Ch17

open ZMod

 

def triangularMod5 (k : ZMod 5) : ZMod 5 := 3 * k * (k + 1)

 

def pentagonalMod5 (j : ZMod 5) : ZMod 5 := 3 * j * (3 * j + 1)

 

theorem pentagonalMod5_range : ∀ j : ZMod 5,
    pentagonalMod5 j = 0 ∨ pentagonalMod5 j = 1 ∨ pentagonalMod5 j = 2 := by
  decide

 
theorem triangular_when_jacobi_nonzero (k : ZMod 5)
    (h : (2 * k + 1 : ZMod 5) ≠ 0) :
    triangularMod5 k = 0 ∨ triangularMod5 k = 1 := by
  fin_cases k <;> first | (exfalso; apply h; decide) | (left; decide) |
    (right; decide)

 



theorem triangular_plus_pentagonal_ne_four
    (k j : ZMod 5) (hk : (2 * k + 1 : ZMod 5) ≠ 0) :
    triangularMod5 k + pentagonalMod5 j ≠ 4 := by
  
  
  
  rcases triangular_when_jacobi_nonzero k hk with htri | htri <;>
  rcases pentagonalMod5_range j with hp | hp | hp <;>
  rw [htri, hp] <;> decide

end Ch17
end PartIV
end QseriesFormalization
end

/- QseriesFormalization.Chapter17_PerTermAnalysis -/
section
namespace QseriesFormalization
namespace PartIV
namespace Ch17

open QseriesFormalization.PartIV.Ch19
open QseriesFormalization.PartI.Ch04Franklin

 

theorem jacobiTripleSign_ne_zero_extract (n : Nat) (h : jacobiTripleSign n ≠ 0) :
    ∃ k, k ≤ n ∧ n = k * (k + 1) / 2 ∧
      jacobiTripleSign n = (-1 : Int) ^ k * (2 * k + 1) := by
  unfold jacobiTripleSign at h ⊢
  generalize h_find :
    (List.range (n + 1)).find? (fun k => n = k * (k + 1) / 2) = res
  rcases res with _ | k
  · rw [h_find] at h; simp at h
  · refine ⟨k, ?_, ?_, rfl⟩
    · have hk_range : k ∈ List.range (n + 1) := List.mem_of_find?_eq_some h_find
      exact Nat.lt_succ_iff.mp (List.mem_range.mp hk_range)
    · have hk_pred := List.find?_some h_find
      simpa using hk_pred

 


theorem pentagonalSign_ne_zero_extract (n : Nat) (h : pentagonalSign n ≠ 0) :
    ∃ k, k ≤ n ∧
      (n = k * (3 * k - 1) / 2 ∨ (0 < k ∧ n = k * (3 * k + 1) / 2)) ∧
      pentagonalSign n = (-1 : Int) ^ k := by
  unfold pentagonalSign at h ⊢
  generalize h_find1 :
    (List.range (n + 1)).find? (fun k => n = k * (3 * k - 1) / 2) = res1
  rcases res1 with _ | k1
  · 
    rw [h_find1] at h
    simp only at h
    generalize h_find2 :
      (List.range (n + 1)).find? (fun k => 0 < k ∧ n = k * (3 * k + 1) / 2) = res2
    rcases res2 with _ | k2
    · rw [h_find2] at h; simp at h
    · refine ⟨k2, ?_, Or.inr ?_, ?_⟩
      · have hk_range : k2 ∈ List.range (n + 1) :=
          List.mem_of_find?_eq_some h_find2
        exact Nat.lt_succ_iff.mp (List.mem_range.mp hk_range)
      · have hk_pred := List.find?_some h_find2
        simpa using hk_pred
      · rfl
  · refine ⟨k1, ?_, Or.inl ?_, ?_⟩
    · have hk_range : k1 ∈ List.range (n + 1) :=
        List.mem_of_find?_eq_some h_find1
      exact Nat.lt_succ_iff.mp (List.mem_range.mp hk_range)
    · have hk_pred := List.find?_some h_find1
      simpa using hk_pred
    · rfl

 

 
theorem triangular_cast_eq_triangularMod5 (k : Nat) :
    ((k * (k + 1) / 2 : ℕ) : ZMod 5) = triangularMod5 (k : ZMod 5) := by
  have heven : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with he | ho
    · exact Dvd.dvd.mul_right he.two_dvd _
    · rcases ho with ⟨m, hm⟩
      refine Dvd.dvd.mul_left ?_ k
      exact ⟨m + 1, by omega⟩
  obtain ⟨q, hq⟩ := heven
  have h_div : k * (k + 1) / 2 = q := by
    rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
  rw [h_div]
  
  
  have h_cast : ((k : ZMod 5)) * ((k : ZMod 5) + 1) = 2 * (q : ZMod 5) := by
    have : ((k * (k + 1) : ℕ) : ZMod 5) = ((2 * q : ℕ) : ZMod 5) := by rw [hq]
    push_cast at this
    convert this using 1
  unfold triangularMod5
  calc (q : ZMod 5)
      = 6 * (q : ZMod 5) := by
        rw [show (6 : ZMod 5) = 1 from by decide]; ring
    _ = 3 * (2 * (q : ZMod 5)) := by ring
    _ = 3 * ((k : ZMod 5) * ((k : ZMod 5) + 1)) := by rw [← h_cast]
    _ = 3 * (k : ZMod 5) * ((k : ZMod 5) + 1) := by ring

 


def pentagonalMod5Minus (k : ZMod 5) : ZMod 5 := 3 * k * (3 * k + 4)

 
theorem pentagonalMod5Minus_range : ∀ k : ZMod 5,
    pentagonalMod5Minus k = 0 ∨ pentagonalMod5Minus k = 1 ∨
    pentagonalMod5Minus k = 2 := by decide

 

theorem triangular_plus_pentagonalMinus_ne_four
    (k j : ZMod 5) (hk : (2 * k + 1 : ZMod 5) ≠ 0) :
    triangularMod5 k + pentagonalMod5Minus j ≠ 4 := by
  rcases triangular_when_jacobi_nonzero k hk with htri | htri <;>
  rcases pentagonalMod5Minus_range j with hp | hp | hp <;>
  rw [htri, hp] <;> decide

 

theorem pentagonal_plus_cast_eq_pentagonalMod5 (k : Nat) :
    ((k * (3 * k + 1) / 2 : ℕ) : ZMod 5) = pentagonalMod5 (k : ZMod 5) := by
  have heven : 2 ∣ k * (3 * k + 1) := by
    rcases Nat.even_or_odd k with he | ⟨m, hm⟩
    · exact Dvd.dvd.mul_right he.two_dvd _
    · 
      refine Dvd.dvd.mul_left ?_ k
      exact ⟨3 * m + 2, by omega⟩
  obtain ⟨q, hq⟩ := heven
  have h_div : k * (3 * k + 1) / 2 = q := by
    rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
  rw [h_div]
  have h_cast : ((k : ZMod 5)) * (3 * (k : ZMod 5) + 1) = 2 * (q : ZMod 5) := by
    have : ((k * (3 * k + 1) : ℕ) : ZMod 5) = ((2 * q : ℕ) : ZMod 5) := by rw [hq]
    push_cast at this
    convert this using 1
  unfold pentagonalMod5
  calc (q : ZMod 5)
      = 6 * (q : ZMod 5) := by
        rw [show (6 : ZMod 5) = 1 from by decide]; ring
    _ = 3 * (2 * (q : ZMod 5)) := by ring
    _ = 3 * ((k : ZMod 5) * (3 * (k : ZMod 5) + 1)) := by rw [← h_cast]
    _ = 3 * (k : ZMod 5) * (3 * (k : ZMod 5) + 1) := by ring

 


theorem pentagonal_minus_cast_eq_pentagonalMod5Minus (k : Nat) (hk : 0 < k) :
    ((k * (3 * k - 1) / 2 : ℕ) : ZMod 5) = pentagonalMod5Minus (k : ZMod 5) := by
  have heven : 2 ∣ k * (3 * k - 1) := by
    rcases Nat.even_or_odd k with he | ⟨m, hm⟩
    · exact Dvd.dvd.mul_right he.two_dvd _
    · refine Dvd.dvd.mul_left ?_ k
      exact ⟨3 * m + 1, by omega⟩
  obtain ⟨q, hq⟩ := heven
  have h_div : k * (3 * k - 1) / 2 = q := by
    rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
  rw [h_div]
  
  have h_sub_cast : ((3 * k - 1 : ℕ) : ZMod 5) = 3 * (k : ZMod 5) + 4 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * k)]
    push_cast
    have h41 : (4 : ZMod 5) = -1 + 5 := by decide
    have h50 : (5 : ZMod 5) = 0 := by decide
    rw [h41, h50]
    ring
  have h_cast_eq : (k : ZMod 5) * (3 * (k : ZMod 5) + 4) = 2 * (q : ZMod 5) := by
    have h1 : ((k * (3 * k - 1) : ℕ) : ZMod 5) = ((2 * q : ℕ) : ZMod 5) := by rw [hq]
    
    rw [show ((k * (3 * k - 1) : ℕ) : ZMod 5) =
        (k : ZMod 5) * ((3 * k - 1 : ℕ) : ZMod 5) from by push_cast; ring] at h1
    rw [h_sub_cast] at h1
    push_cast at h1
    exact h1
  unfold pentagonalMod5Minus
  calc (q : ZMod 5)
      = 6 * (q : ZMod 5) := by rw [show (6 : ZMod 5) = 1 from by decide]; ring
    _ = 3 * (2 * (q : ZMod 5)) := by ring
    _ = 3 * ((k : ZMod 5) * (3 * (k : ZMod 5) + 4)) := by rw [← h_cast_eq]
    _ = 3 * (k : ZMod 5) * (3 * (k : ZMod 5) + 4) := by ring

 





theorem jacobiPentagonal_per_term_zero_mod_5
    (i j m : Nat) (h_sum : i + j = 5 * m + 4) :
    ((jacobiTripleSign i : ℤ) : ZMod 5) *
      ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign j : ℤ) : ZMod 5) = 0 := by
  
  by_cases h_jac_zero : jacobiTripleSign i = 0
  · rw [h_jac_zero]; simp
  
  by_cases h_pent_zero : QseriesFormalization.PartI.Ch04Franklin.pentagonalSign j = 0
  · rw [h_pent_zero]; simp
  
  obtain ⟨k, hk_le, hk_eq, hk_sign⟩ :=
    jacobiTripleSign_ne_zero_extract i h_jac_zero
  obtain ⟨l, hl_le, hl_side, hl_sign⟩ :=
    pentagonalSign_ne_zero_extract j h_pent_zero
  
  
  
  
  
  rw [hk_sign]
  
  
  by_cases h2k1 : ((2 * (k : ZMod 5) + 1 : ZMod 5)) = 0
  · 
    have h_fact_zero : (((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : ZMod 5) = 0 := by
      push_cast
      rw [h2k1]
      ring
    rw [h_fact_zero]
    simp
  
  exfalso
  
  have h_i_mod : (i : ZMod 5) = triangularMod5 (k : ZMod 5) := by
    rw [hk_eq, triangular_cast_eq_triangularMod5]
  
  have h_sum_mod5 : (i : ZMod 5) + (j : ZMod 5) = 4 := by
    have : ((i + j : ℕ) : ZMod 5) = ((5 * m + 4 : ℕ) : ZMod 5) := by rw [h_sum]
    push_cast at this
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [show (5 * (m : ZMod 5) + 4 : ZMod 5) = (5 : ZMod 5) * (m : ZMod 5) + 4 from rfl, h5,
        zero_mul, zero_add] at this
    exact this
  rcases hl_side with hl_minus | ⟨hl_pos, hl_plus⟩
  · 
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · 
      
      
      simp only [Nat.zero_mul, Nat.zero_div] at hl_minus
      have h_j_zero : (j : ZMod 5) = 0 := by rw [hl_minus]; simp
      rw [h_j_zero, add_zero] at h_sum_mod5
      
      
      
      rw [h_i_mod] at h_sum_mod5
      rcases triangular_when_jacobi_nonzero (k : ZMod 5) h2k1 with hkv | hkv <;>
        rw [hkv] at h_sum_mod5 <;> exact absurd h_sum_mod5 (by decide)
    · 
      have h_j_mod : (j : ZMod 5) = pentagonalMod5Minus (l : ZMod 5) := by
        rw [hl_minus, pentagonal_minus_cast_eq_pentagonalMod5Minus l hl_pos]
      rw [h_i_mod, h_j_mod] at h_sum_mod5
      exact triangular_plus_pentagonalMinus_ne_four (k : ZMod 5) (l : ZMod 5) h2k1 h_sum_mod5
  · 
    have h_j_mod : (j : ZMod 5) = pentagonalMod5 (l : ZMod 5) := by
      rw [hl_plus, pentagonal_plus_cast_eq_pentagonalMod5]
    rw [h_i_mod, h_j_mod] at h_sum_mod5
    exact triangular_plus_pentagonal_ne_four (k : ZMod 5) (l : ZMod 5) h2k1 h_sum_mod5

end Ch17
end PartIV
end QseriesFormalization
end

/- QseriesFormalization.Chapter02 -/
section
namespace QseriesFormalization
namespace PartI
namespace Ch02

section Field

variable {R : Type*} [Field R]

 
def jacobiProductTrunc (q z : R) : Nat → R
  | 0 => 1
  | Nat.succ n =>
      jacobiProductTrunc q z n *
        (1 - q ^ (Nat.succ n)) *
        (1 + z * q ^ n) *
        (1 + (q ^ (Nat.succ n)) / z)

@[simp] theorem jacobiProductTrunc_zero (q z : R) : jacobiProductTrunc q z 0 = 1 := rfl

@[simp] theorem jacobiProductTrunc_succ (q z : R) (n : Nat) :
    jacobiProductTrunc q z (Nat.succ n) =
      jacobiProductTrunc q z n *
        (1 - q ^ (Nat.succ n)) *
        (1 + z * q ^ n) *
        (1 + (q ^ (Nat.succ n)) / z) := rfl

def jacobiSeriesTrunc (q z : R) : Nat → R
  | 0 => 1
  | Nat.succ n =>
      jacobiSeriesTrunc q z n +
        z ^ (Nat.succ n) * q ^ (triangular (Nat.succ n)) +
        (Inv.inv z) ^ (Nat.succ n) * q ^ (triangular (Nat.succ n))

@[simp] theorem jacobiSeriesTrunc_zero (q z : R) : jacobiSeriesTrunc q z 0 = 1 := rfl

@[simp] theorem jacobiSeriesTrunc_succ (q z : R) (n : Nat) :
    jacobiSeriesTrunc q z (Nat.succ n) =
      jacobiSeriesTrunc q z n +
        z ^ (Nat.succ n) * q ^ (triangular (Nat.succ n)) +
        (Inv.inv z) ^ (Nat.succ n) * q ^ (triangular (Nat.succ n)) := rfl

end Field

section InfiniteForms

open Filter
open scoped Topology

 





noncomputable def jacobiInfiniteProduct (q z : ℂ) : ℂ :=
  ∏' n : ℕ+, (1 - q ^ (2 * n.val)) *
    (1 + z * q ^ (2 * n.val - 1)) *
    (1 + z⁻¹ * q ^ (2 * n.val - 1))

 
def jacobiProductEvenFactor (q : ℂ) (n : ℕ) : ℂ :=
  1 - q ^ (2 * (n + 1))

 
def jacobiProductOddFactor (q c : ℂ) (n : ℕ) : ℂ :=
  1 + c * q ^ (2 * (n + 1) - 1)

 
noncomputable def jacobiProductNatFactor (q z : ℂ) (n : ℕ) : ℂ :=
  jacobiProductEvenFactor q n * jacobiProductOddFactor q z n *
    jacobiProductOddFactor q z⁻¹ n

 
noncomputable def jacobiProductPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∏ n ∈ Finset.range N, jacobiProductNatFactor q z n

 
@[simp] theorem jacobiProductPartial_zero (q z : ℂ) :
    jacobiProductPartial q z 0 = 1 := by
  simp [jacobiProductPartial]

 



theorem jacobiProductPartial_eq_qPoch (q z : ℂ) (N : ℕ) :
    jacobiProductPartial q z N =
      qPoch (q ^ 2) (q ^ 2) N * qPoch (-(z * q)) (q ^ 2) N *
        qPoch (-(z⁻¹ * q)) (q ^ 2) N := by
  induction N with
  | zero =>
      simp [jacobiProductPartial]
  | succ N ih =>
      rw [jacobiProductPartial, Finset.prod_range_succ]
      change jacobiProductPartial q z N * jacobiProductNatFactor q z N =
        qPoch (q ^ 2) (q ^ 2) (N + 1) * qPoch (-(z * q)) (q ^ 2) (N + 1) *
          qPoch (-(z⁻¹ * q)) (q ^ 2) (N + 1)
      rw [ih]
      have heven : q ^ 2 * (q ^ 2) ^ N = q ^ (2 * (N + 1)) := by
        rw [show q ^ 2 * (q ^ 2) ^ N = (q ^ 2) ^ (N + 1) by
          rw [pow_succ]
          ring]
        rw [pow_mul]
      have hodd : z * q * (q ^ 2) ^ N = z * q ^ (2 * (N + 1) - 1) := by
        rw [show z * q * (q ^ 2) ^ N = z * (q * (q ^ 2) ^ N) by ring]
        rw [show q * (q ^ 2) ^ N = q ^ (2 * (N + 1) - 1) by
          rw [show 2 * (N + 1) - 1 = 1 + 2 * N by omega]
          rw [pow_add, pow_mul]
          simp]
      have hoddInv : z⁻¹ * q * (q ^ 2) ^ N = z⁻¹ * q ^ (2 * (N + 1) - 1) := by
        rw [show z⁻¹ * q * (q ^ 2) ^ N = z⁻¹ * (q * (q ^ 2) ^ N) by ring]
        rw [show q * (q ^ 2) ^ N = q ^ (2 * (N + 1) - 1) by
          rw [show 2 * (N + 1) - 1 = 1 + 2 * N by omega]
          rw [pow_add, pow_mul]
          simp]
      simp [jacobiProductNatFactor, jacobiProductEvenFactor, jacobiProductOddFactor,
        heven, hodd, hoddInv]
      ring

 
theorem jacobiInfiniteProduct_eq_tprod_natFactor (q z : ℂ) :
    jacobiInfiniteProduct q z = ∏' n : ℕ, jacobiProductNatFactor q z n := by
  rw [jacobiInfiniteProduct]
  rw [tprod_pnat_eq_tprod_succ (f := fun m : ℕ => (1 - q ^ (2 * m)) *
    (1 + z * q ^ (2 * m - 1)) * (1 + z⁻¹ * q ^ (2 * m - 1)))]
  simp [jacobiProductNatFactor, jacobiProductEvenFactor, jacobiProductOddFactor]

 
noncomputable def jacobiInfiniteSeries (q z : ℂ) : ℂ :=
  ∑' n : ℤ, z ^ n * q ^ (n ^ 2)

 
noncomputable def jacobiSeriesSymmetricPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), z ^ n * q ^ (n ^ 2)

 
noncomputable def jacobiSeriesSymmetricPairTerm (q z : ℂ) (n : ℕ) : ℂ :=
  z ^ (-(((n + 1 : ℕ) : ℤ))) * q ^ ((-(((n + 1 : ℕ) : ℤ))) ^ 2) +
    z ^ (((n + 1 : ℕ) : ℤ)) * q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2)

 
noncomputable def jacobiSeriesSymmetricPairNormMajorant (q z : ℂ) (n : ℕ) : ℝ :=
  ‖z ^ (-(((n + 1 : ℕ) : ℤ))) * q ^ ((-(((n + 1 : ℕ) : ℤ))) ^ 2)‖ +
    ‖z ^ (((n + 1 : ℕ) : ℤ)) * q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2)‖

 
noncomputable def jacobiSeriesSymmetricPairPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, jacobiSeriesSymmetricPairTerm q z n

@[simp] theorem jacobiSeriesSymmetricPairPartial_zero (q z : ℂ) :
    jacobiSeriesSymmetricPairPartial q z 0 = 0 := by
  simp [jacobiSeriesSymmetricPairPartial]

@[simp] theorem jacobiSeriesSymmetricPartial_zero (q z : ℂ) :
    jacobiSeriesSymmetricPartial q z 0 = 1 := by
  simp [jacobiSeriesSymmetricPartial]

 
theorem jacobiSeriesSymmetricPartial_succ (q z : ℂ) (N : ℕ) :
    jacobiSeriesSymmetricPartial q z (N + 1) =
      jacobiSeriesSymmetricPartial q z N + jacobiSeriesSymmetricPairTerm q z N := by
  simp only [jacobiSeriesSymmetricPartial, jacobiSeriesSymmetricPairTerm]
  norm_num only [Int.natCast_add, Int.natCast_one]
  rw [Finset.Icc_succ_succ N N]
  have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) (N : ℤ))
      ({-((N : ℤ) + 1), (N : ℤ) + 1} : Finset ℤ) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp [Finset.mem_Icc] at ha hb
    rcases hb with hb | hb <;> omega
  rw [Finset.sum_union hdisj]
  rw [Finset.sum_pair (by omega)]

 
theorem jacobiSeriesSymmetricPartial_eq_one_add_pairPartial (q z : ℂ) (N : ℕ) :
    jacobiSeriesSymmetricPartial q z N =
      1 + jacobiSeriesSymmetricPairPartial q z N := by
  induction N with
  | zero =>
      simp [jacobiSeriesSymmetricPairPartial]
  | succ N ih =>
      rw [jacobiSeriesSymmetricPartial_succ, ih]
      simp [jacobiSeriesSymmetricPairPartial, Finset.sum_range_succ]
      ring

 
theorem summable_jacobiSeries_nat (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => z ^ n * q ^ (n * n) := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => ((1 / 2 : ℝ) ^ n))
    ?hgeom ?hbound
  · exact summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  · have hqpow : Tendsto (fun n : ℕ => ‖q‖ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
    have hscale : Tendsto (fun n : ℕ => ‖z‖ * ‖q‖ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hqpow :
        Tendsto (fun n : ℕ => ‖z‖ * ‖q‖ ^ n) atTop (𝓝 (‖z‖ * 0)))
    have hev_atTop : ∀ᶠ n : ℕ in atTop, ‖z‖ * ‖q‖ ^ n ≤ (1 / 2 : ℝ) :=
      hscale.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hev : ∀ᶠ n : ℕ in cofinite, ‖z‖ * ‖q‖ ^ n ≤ (1 / 2 : ℝ) := by
      rw [Filter.eventually_cofinite]
      rcases Filter.eventually_atTop.mp hev_atTop with ⟨N, hN⟩
      refine (Set.finite_lt_nat N).subset ?_
      intro n hn
      simp only [Set.mem_setOf_eq] at hn ⊢
      by_contra hlt
      exact hn (hN n (le_of_not_gt hlt))
    filter_upwards [hev] with n hn
    have hbase_nonneg : 0 ≤ ‖z‖ * ‖q‖ ^ n :=
      mul_nonneg (norm_nonneg z) (pow_nonneg (norm_nonneg q) n)
    have hnorm : ‖z ^ n * q ^ (n * n)‖ = (‖z‖ * ‖q‖ ^ n) ^ n := by
      rw [norm_mul, norm_pow, norm_pow, pow_mul, mul_pow]
    rw [hnorm]
    exact pow_le_pow_left₀ hbase_nonneg hn n

 
theorem summable_jacobiInfiniteSeries_terms (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℤ => z ^ n * q ^ (n ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact (summable_jacobiSeries_nat q z hq).congr fun n => by
      have hsq : ((n : ℤ) ^ 2) = ((n * n : ℕ) : ℤ) := by
        norm_num [sq, Int.natCast_mul]
      rw [zpow_natCast, hsq, zpow_natCast]
  · exact (summable_jacobiSeries_nat q z⁻¹ hq).congr fun n => by
      have hsq : (-(n : ℤ)) ^ 2 = ((n * n : ℕ) : ℤ) := by
        norm_num [sq, Int.natCast_mul]
      rw [hsq, zpow_natCast]
      simp [zpow_neg, zpow_natCast, inv_pow]

 
theorem summable_norm_mul_geometric_complex (c r : ℂ) (hr : ‖r‖ < 1) :
    Summable fun n : ℕ => ‖c * r ^ n‖ := by
  exact summable_norm_iff.mpr ((summable_geometric_of_norm_lt_one hr).mul_left c)

private theorem summable_norm_jacobiProduct_first_tail_qs10 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun k : ℕ => ‖-q ^ (2 * (k + 1))‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := summable_norm_mul_geometric_complex (-(q ^ 2)) (q ^ 2) hq2
  refine h.congr fun k => ?_
  congr 1
  rw [show -q ^ 2 * (q ^ 2) ^ k = -((q ^ 2) ^ (k + 1)) by
    rw [pow_succ]
    ring]
  rw [pow_mul]

private theorem summable_norm_jacobiProduct_odd_tail_qs10 (q c : ℂ) (hq : ‖q‖ < 1) :
    Summable fun k : ℕ => ‖c * q ^ (2 * (k + 1) - 1)‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := summable_norm_mul_geometric_complex (c * q) (q ^ 2) hq2
  refine h.congr fun k => ?_
  congr 1
  have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hexp]
  rw [show c * q * (q ^ 2) ^ k = c * q ^ (2 * k + 1) by
    have hqpow : q * (q ^ 2) ^ k = q ^ (2 * k + 1) := by
      rw [← pow_mul]
      rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add]
      simp
    rw [show c * q * (q ^ 2) ^ k = c * (q * (q ^ 2) ^ k) by ring, hqpow]]

 
theorem multipliable_jacobiProductEvenFactor (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => jacobiProductEvenFactor q n := by
  have h := multipliable_one_add_of_summable (summable_norm_jacobiProduct_first_tail_qs10 q hq)
  simpa [jacobiProductEvenFactor, sub_eq_add_neg] using h

 
theorem jacobiProductEvenFactor_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    jacobiProductEvenFactor q n ≠ 0 := by
  intro hzero
  have hqpow_lt : ‖q ^ (2 * (n + 1))‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have h_eq : q ^ (2 * (n + 1)) = 1 := by
    have hzero' : 1 - q ^ (2 * (n + 1)) = 0 := by
      simpa [jacobiProductEvenFactor] using hzero
    linear_combination -hzero'
  rw [h_eq, norm_one] at hqpow_lt
  norm_num at hqpow_lt

 
theorem qPochhammer_qsq_eq_jacobiProductEvenPartial (q : ℂ) (N : ℕ) :
    qPochhammer (q ^ 2) N =
      ∏ n ∈ Finset.range N, jacobiProductEvenFactor q n := by
  induction N with
  | zero =>
      simp [jacobiProductEvenFactor]
  | succ N ih =>
      rw [qPochhammer_succ, Finset.prod_range_succ, ← ih]
      congr 1
      simp [jacobiProductEvenFactor]
      rw [pow_mul]

 
theorem tendsto_qPoch_qsq (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) N) atTop
      (𝓝 (∏' n : ℕ, jacobiProductEvenFactor q n)) := by
  have h := (multipliable_jacobiProductEvenFactor q hq).tendsto_prod_tprod_nat
  simpa [qPochhammer_qsq_eq_jacobiProductEvenPartial] using h

 
theorem tprod_jacobiProductEvenFactor_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    (∏' n : ℕ, jacobiProductEvenFactor q n) ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (2 * (n + 1))) ?_ ?_
  · intro n
    simpa [jacobiProductEvenFactor, sub_eq_add_neg] using
      jacobiProductEvenFactor_ne_zero q hq n
  · simpa using summable_norm_jacobiProduct_first_tail_qs10 q hq

 
theorem multipliable_jacobiProductOddFactor (q c : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => jacobiProductOddFactor q c n := by
  have h := multipliable_one_add_of_summable (summable_norm_jacobiProduct_odd_tail_qs10 q c hq)
  simpa [jacobiProductOddFactor] using h

 
theorem multipliable_jacobiProductNatFactor (q z : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => jacobiProductNatFactor q z n := by
  have h0 := multipliable_jacobiProductEvenFactor q hq
  have h1 := multipliable_jacobiProductOddFactor q z hq
  have h2 := multipliable_jacobiProductOddFactor q z⁻¹ hq
  exact ((h0.mul h1).mul h2).congr fun n => by
    simp [jacobiProductNatFactor, mul_assoc]

 
theorem hasProd_jacobiProductNatFactor (q z : ℂ) (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => jacobiProductNatFactor q z n) (jacobiInfiniteProduct q z) := by
  have h := (multipliable_jacobiProductNatFactor q z hq).hasProd
  rw [jacobiInfiniteProduct_eq_tprod_natFactor q z]
  exact h

 
theorem tendsto_jacobiProductPartial (q z : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => jacobiProductPartial q z N) atTop
      (𝓝 (jacobiInfiniteProduct q z)) := by
  have h := (hasProd_jacobiProductNatFactor q z hq).tendsto_prod_nat
  simpa [jacobiProductPartial] using h

 
theorem hasSum_jacobiInfiniteSeries_terms (q z : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ => z ^ n * q ^ (n ^ 2)) (jacobiInfiniteSeries q z) :=
  (summable_jacobiInfiniteSeries_terms q z hq).hasSum

 
theorem tendsto_jacobiSeriesSymmetricPartial (q z : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => jacobiSeriesSymmetricPartial q z N) atTop
      (𝓝 (jacobiInfiniteSeries q z)) := by
  have hsum := hasSum_jacobiInfiniteSeries_terms q z hq
  have hsym : HasSum (fun n : ℤ => z ^ n * q ^ (n ^ 2)) (jacobiInfiniteSeries q z)
      (SummationFilter.symmetricIcc ℤ) := by
    exact hsum.mono_left (SummationFilter.symmetricIcc ℤ).le_atTop
  simpa [jacobiSeriesSymmetricPartial] using
    (SummationFilter.hasSum_symmetricIcc_iff.mp hsym)

 
theorem tendsto_jacobiSeriesSymmetricPairPartial (q z : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => jacobiSeriesSymmetricPairPartial q z N) atTop
      (𝓝 (jacobiInfiniteSeries q z - 1)) := by
  have h : Tendsto (fun N : ℕ => jacobiSeriesSymmetricPartial q z N - (1 : ℂ)) atTop
      (𝓝 (jacobiInfiniteSeries q z - 1)) :=
    (tendsto_jacobiSeriesSymmetricPartial q z hq).sub tendsto_const_nhds
  have hcongr : (fun N : ℕ => jacobiSeriesSymmetricPartial q z N - 1) =
      fun N : ℕ => jacobiSeriesSymmetricPairPartial q z N := by
    funext N
    rw [jacobiSeriesSymmetricPartial_eq_one_add_pairPartial]
    ring
  simpa [hcongr] using h

 
theorem summable_jacobiSeriesSymmetricPairTerm_neg (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ =>
      z ^ (-(((n + 1 : ℕ) : ℤ))) * q ^ ((-(((n + 1 : ℕ) : ℤ))) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (summable_jacobiSeries_nat q z⁻¹ hq)
  refine h.congr fun n => ?_
  rw [← zpow_natCast (z⁻¹) (n + 1), inv_zpow']
  rw [show ((n + 1) * (n + 1)) = (n + 1) ^ 2 by ring]
  rw [← zpow_natCast q ((n + 1) ^ 2)]
  rw [show ((-(((n + 1 : ℕ) : ℤ))) ^ 2) = (((n + 1) ^ 2 : ℕ) : ℤ) by
    norm_num [sq, Int.natCast_mul]
    ring]

 
theorem summable_jacobiSeriesSymmetricPairTerm_pos (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ =>
      z ^ (((n + 1 : ℕ) : ℤ)) * q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (summable_jacobiSeries_nat q z hq)
  refine h.congr fun n => ?_
  rw [← zpow_natCast z (n + 1)]
  rw [show ((n + 1) * (n + 1)) = (n + 1) ^ 2 by ring]
  rw [← zpow_natCast q ((n + 1) ^ 2)]
  rw [show ((((n + 1 : ℕ) : ℤ)) ^ 2) = (((n + 1) ^ 2 : ℕ) : ℤ) by
    norm_num [sq, Int.natCast_mul]]

 
theorem summable_jacobiSeriesSymmetricPairTerm (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => jacobiSeriesSymmetricPairTerm q z n := by
  have hneg := summable_jacobiSeriesSymmetricPairTerm_neg q z hq
  have hpos := summable_jacobiSeriesSymmetricPairTerm_pos q z hq
  simpa [jacobiSeriesSymmetricPairTerm] using hneg.add hpos

 
theorem summable_jacobiSeriesSymmetricPairNormMajorant (q z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => jacobiSeriesSymmetricPairNormMajorant q z n := by
  have hneg := (summable_jacobiSeriesSymmetricPairTerm_neg q z hq).norm
  have hpos := (summable_jacobiSeriesSymmetricPairTerm_pos q z hq).norm
  simpa [jacobiSeriesSymmetricPairNormMajorant] using hneg.add hpos

 
theorem hasSum_jacobiSeriesSymmetricPairTerm (q z : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => jacobiSeriesSymmetricPairTerm q z n)
      (jacobiInfiniteSeries q z - 1) := by
  have hsumm := summable_jacobiSeriesSymmetricPairTerm q z hq
  exact (hsumm.hasSum_iff_tendsto_nat).mpr (by
    simpa [jacobiSeriesSymmetricPairPartial] using
      tendsto_jacobiSeriesSymmetricPairPartial q z hq)

 



theorem hasSum_jacobiSeriesSymmetricPairTerm_tail (q z : ℂ) (hq : ‖q‖ < 1) (M : ℕ) :
    HasSum (fun n : ℕ => jacobiSeriesSymmetricPairTerm q z (n + M))
      (jacobiInfiniteSeries q z - jacobiSeriesSymmetricPartial q z M) := by
  have hfull := hasSum_jacobiSeriesSymmetricPairTerm q z hq
  have htail :
      HasSum (fun n : ℕ => jacobiSeriesSymmetricPairTerm q z (n + M))
        ((jacobiInfiniteSeries q z - 1) -
          ∑ n ∈ Finset.range M, jacobiSeriesSymmetricPairTerm q z n) :=
    (hasSum_nat_add_iff' M).mpr hfull
  convert htail using 1
  rw [jacobiSeriesSymmetricPartial_eq_one_add_pairPartial]
  simp [jacobiSeriesSymmetricPairPartial]
  ring

 
theorem tsum_jacobiSeriesSymmetricPairTerm_tail (q z : ℂ) (hq : ‖q‖ < 1) (M : ℕ) :
    (∑' n : ℕ, jacobiSeriesSymmetricPairTerm q z (n + M)) =
      jacobiInfiniteSeries q z - jacobiSeriesSymmetricPartial q z M :=
  (hasSum_jacobiSeriesSymmetricPairTerm_tail q z hq M).tsum_eq

 
private theorem jacobiInfiniteProduct_zero_factor_qs10 (z : ℂ) (n : ℕ+) :
    (1 - (0 : ℂ) ^ (2 * n.val)) *
      (1 + z * (0 : ℂ) ^ (2 * n.val - 1)) *
      (1 + z⁻¹ * (0 : ℂ) ^ (2 * n.val - 1)) = 1 := by
  have hnpos : 0 < n.val := n.property
  have heven : 2 * n.val ≠ 0 := by omega
  have hodd : 2 * n.val - 1 ≠ 0 := by omega
  simp [heven, hodd]

 
theorem jacobiInfiniteProduct_zero (z : ℂ) : jacobiInfiniteProduct 0 z = 1 := by
  rw [jacobiInfiniteProduct]
  rw [show (fun n : ℕ+ => (1 - (0 : ℂ) ^ (2 * n.val)) *
      (1 + z * (0 : ℂ) ^ (2 * n.val - 1)) *
      (1 + z⁻¹ * (0 : ℂ) ^ (2 * n.val - 1))) = (fun _ : ℕ+ => (1 : ℂ)) by
    funext n
    exact jacobiInfiniteProduct_zero_factor_qs10 z n]
  exact tprod_one

 
theorem jacobiInfiniteSeries_zero (z : ℂ) : jacobiInfiniteSeries 0 z = 1 := by
  rw [jacobiInfiniteSeries]
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    have hs : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    rw [zero_zpow (n ^ 2) hs]
    simp

 
theorem jacobiTripleProduct_q_zero (z : ℂ) :
    jacobiInfiniteProduct 0 z = jacobiInfiniteSeries 0 z := by
  rw [jacobiInfiniteProduct_zero, jacobiInfiniteSeries_zero]

end InfiniteForms

end Ch02
end PartI
end QseriesFormalization
end

/- QseriesFormalization.Chapter03 -/
section
namespace QseriesFormalization
namespace PartI
namespace Ch03

section CommRing

variable {R : Type*} [CommRing R]

end CommRing

section CommSemiring

variable {R : Type*} [CommSemiring R]

 
def qBinomialLHS (q x : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qBinomialLHS q x n * (1 + x * q ^ n)

 
def qBinomialTerm (q x : R) (n k : Nat) : R :=
  gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k

 
def qBinomialRHS (q x : R) (n : Nat) : R :=
  natSum (fun k => qBinomialTerm q x n k) n

@[simp] theorem qBinomialLHS_zero (q x : R) : qBinomialLHS q x 0 = 1 := rfl

@[simp] theorem qBinomialRHS_zero (q x : R) : qBinomialRHS q x 0 = 1 := by
  simp [qBinomialRHS, qBinomialTerm]

@[simp] theorem qBinomialLHS_one (q x : R) : qBinomialLHS q x 1 = 1 + x := by
  simp [qBinomialLHS]

@[simp] theorem qBinomialRHS_one (q x : R) : qBinomialRHS q x 1 = 1 + x := by
  simp [qBinomialRHS, qBinomialTerm, gaussianBinom, natSum]

 
lemma natSum_congr_le {f g : Nat → R} :
    ∀ n, (∀ k, k ≤ n → f k = g k) → natSum f n = natSum g n
  | 0, h => by simp [h 0 (by omega)]
  | Nat.succ n, h => by
      rw [natSum_succ, natSum_succ]
      rw [natSum_congr_le n (fun k hk => h k (by omega))]
      rw [h (Nat.succ n) (by omega)]

lemma natSum_add (f g : Nat → R) :
    ∀ n, natSum (fun k => f k + g k) n = natSum f n + natSum g n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_succ, natSum_add f g n]
      ring

lemma natSum_mul_right (f : Nat → R) (a : R) :
    ∀ n, natSum (fun k => f k * a) n = natSum f n * a
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_right f a n]
      ring

lemma natSum_mul_left (a : R) (f : Nat → R) :
    ∀ n, natSum (fun k => a * f k) n = a * natSum f n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_left a f n]
      ring

 
theorem natSum_eq_sum_range (f : ℕ → R) (N : ℕ) :
    natSum f N = ∑ n ∈ Finset.range (N + 1), f n := by
  induction N with
  | zero =>
      simp [natSum]
  | succ N ih =>
      rw [natSum_succ, ih]
      simp [Finset.sum_range_succ, Nat.add_assoc]

lemma natSum_succ_shift (f : Nat → R) :
    ∀ n, natSum f (Nat.succ n) = f 0 + natSum (fun k => f (Nat.succ k)) n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ_shift f n, natSum_succ]
      ring

@[simp] lemma gaussianBinom_eq_zero_of_lt (q : R) :
    ∀ {n k : Nat}, n < k → gaussianBinom q n k = 0
  | 0, 0, h => by omega
  | 0, Nat.succ k, _ => by rfl
  | Nat.succ n, 0, h => by omega
  | Nat.succ n, Nat.succ k, h => by
      simp [gaussianBinom, gaussianBinom_eq_zero_of_lt q (n := n) (k := Nat.succ k) (by omega),
        gaussianBinom_eq_zero_of_lt q (n := n) (k := k) (by omega)]

@[simp] lemma gaussianBinom_self (q : R) :
    ∀ n : Nat, gaussianBinom q n n = 1
  | 0 => by simp
  | Nat.succ n => by
      simp [gaussianBinom, gaussianBinom_self q n]

lemma qBinomialTerm_zero (q x : R) (n : Nat) :
    qBinomialTerm q x n 0 = 1 := by
  simp [qBinomialTerm]

lemma qBinomialTerm_succ_row_succ (q x : R) (n k : Nat) :
    qBinomialTerm q x (Nat.succ n) (Nat.succ k) =
      gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k +
        (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) *
          x ^ Nat.succ k := by
  simp [qBinomialTerm, gaussianBinom, Nat.succ_eq_add_one]
  ring

lemma qBinomialTerm_succ_eq_shift_part (q x : R) (n k : Nat) :
    gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k =
      qBinomialTerm q x n (Nat.succ k) := by
  simp [qBinomialTerm]

lemma qBinomialTerm_mul_part (q x : R) (n k : Nat) (hk : k ≤ n) :
    (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k =
      qBinomialTerm q x n k * (x * q ^ n) := by
  have htri : (Nat.succ k) * k / 2 = k * (k - 1) / 2 + k := by
    simpa [Nat.succ_eq_add_one] using Nat.triangle_succ k
  simp [qBinomialTerm, pow_succ, htri]
  rw [pow_add]
  have hn : n - k + k = n := Nat.sub_add_cancel hk
  calc
    q ^ (n - k) * gaussianBinom q n k * (q ^ (k * (k - 1) / 2) * q ^ k) *
          (x ^ k * x) =
        gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k *
          (x * (q ^ (n - k) * q ^ k)) := by
      ring
    _ = gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k * (x * q ^ n) := by
      rw [← pow_add, hn]

lemma qBinomialRHS_eq_one_add_shift (q x : R) :
    ∀ n : Nat,
      qBinomialRHS q x n =
        1 + natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n
  | 0 => by
      simp [qBinomialRHS, qBinomialTerm]
  | Nat.succ n => by
      rw [qBinomialRHS, natSum_succ_shift]
      simp [qBinomialTerm]

lemma qBinomialRHS_succ_eq_one_add_shift (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) =
      1 + natSum (fun k => qBinomialTerm q x (Nat.succ n) (Nat.succ k)) n := by
  rw [qBinomialRHS, natSum_succ_shift]
  simp [qBinomialTerm_zero]

lemma natSum_shift_qBinomialTerm_eq_tail (q x : R) (n : Nat) :
    natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n =
      natSum (fun k =>
        gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k) n := by
  exact natSum_congr_le n (fun k _ => by rw [qBinomialTerm_succ_eq_shift_part])

lemma qBinomialRHS_succ (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) = qBinomialRHS q x n * (1 + x * q ^ n) := by
  rw [qBinomialRHS_succ_eq_one_add_shift q x n]
  rw [natSum_congr_le n (fun k _ => qBinomialTerm_succ_row_succ q x n k)]
  rw [natSum_add]
  rw [← natSum_shift_qBinomialTerm_eq_tail q x n]
  rw [natSum_congr_le n (fun k hk => qBinomialTerm_mul_part q x n k hk)]
  rw [natSum_mul_right]
  change
    1 + (natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n +
      qBinomialRHS q x n * (x * q ^ n)) =
        qBinomialRHS q x n * (1 + x * q ^ n)
  rw [qBinomialRHS_eq_one_add_shift q x n]
  ring

 




theorem finiteQBinomialTheorem (q x : R) (n : Nat) :
    qBinomialLHS q x n = qBinomialRHS q x n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [qBinomialLHS, qBinomialRHS_succ, ih]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

lemma qPochhammer_eq_pred_mul (q : R) {n : Nat} (hn : 0 < n) :
    qPochhammer q n = qPochhammer q (n - 1) * (1 - q ^ n) := by
  cases n with
  | zero => omega
  | succ n =>
      simp

 

theorem gaussianBinom_mul_qPochhammer_eq (q : R) :
    ∀ n m, m ≤ n →
      gaussianBinom q n m * qPochhammer q m * qPochhammer q (n - m) =
        qPochhammer q n
  | 0, m, hm => by
      have : m = 0 := by omega
      subst m
      simp
  | Nat.succ n, 0, _ => by
      simp
  | Nat.succ n, Nat.succ k, hkm => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hkm) with hk_eq | hk_lt
      · subst k
        simp [gaussianBinom_self]
      · have hskn : Nat.succ k ≤ n := by omega
        have hkn : k ≤ n := by omega
        have hleft := gaussianBinom_mul_qPochhammer_eq q n (Nat.succ k) hskn
        have hright := gaussianBinom_mul_qPochhammer_eq q n k hkn
        have hsub_succ : Nat.succ n - Nat.succ k = n - k := by omega
        have hsub_pred : n - Nat.succ k = n - k - 1 := by omega
        have hpoch_tail :
            qPochhammer q (n - k) =
              qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k)) := by
          rw [qPochhammer_eq_pred_mul q (n := n - k) (by omega)]
          rw [hsub_pred]
        have hpow :
            q ^ (n - k) * q ^ Nat.succ k = q ^ Nat.succ n := by
          rw [← pow_add]
          congr 1
          omega
        simp only [gaussianBinom, hsub_succ, qPochhammer_succ]
        rw [hpoch_tail]
        calc
          (gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k) *
                (qPochhammer q k * (1 - q ^ Nat.succ k)) *
                (qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k))) =
              (gaussianBinom q n (Nat.succ k) * qPochhammer q (Nat.succ k) *
                    qPochhammer q (n - Nat.succ k)) * (1 - q ^ (n - k)) +
                q ^ (n - k) *
                  (gaussianBinom q n k * qPochhammer q k * qPochhammer q (n - k)) *
                  (1 - q ^ Nat.succ k) := by
            rw [qPochhammer_succ, hpoch_tail]
            ring
          _ = qPochhammer q n * (1 - q ^ (n - k)) +
                q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) := by
            rw [hleft, hright]
          _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
            calc
              qPochhammer q n * (1 - q ^ (n - k)) +
                    q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) =
                  qPochhammer q n * (1 - q ^ (n - k) * q ^ Nat.succ k) := by
                ring
              _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
                rw [hpow]
          _ = qPochhammer q (Nat.succ n) := by
            rw [qPochhammer_succ]

 
theorem gaussianBinom_center_add_mul_qPochhammer_eq (q : R) (n r : Nat) (hr : r ≤ n) :
    gaussianBinom q (2 * n) (n + r) * qPochhammer q (n + r) *
        qPochhammer q (n - r) =
      qPochhammer q (2 * n) := by
  have h := gaussianBinom_mul_qPochhammer_eq q (2 * n) (n + r) (by omega)
  simpa [show 2 * n - (n + r) = n - r by omega] using h

 
theorem gaussianBinom_center_sub_mul_qPochhammer_eq (q : R) (n r : Nat) (hr : r ≤ n) :
    gaussianBinom q (2 * n) (n - r) * qPochhammer q (n - r) *
        qPochhammer q (n + r) =
      qPochhammer q (2 * n) := by
  have h := gaussianBinom_mul_qPochhammer_eq q (2 * n) (n - r) (by omega)
  simpa [show 2 * n - (n - r) = n + r by omega] using h

 

theorem qPoch_add (q a : R) (m n : Nat) :
    qPoch a q (m + n) = qPoch a q m * qPoch (a * q ^ m) q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.add_succ, qPoch_succ, ih, qPoch_succ]
      rw [pow_add]
      ring

 
theorem qPoch_split (q a : R) (n k : Nat) (hk : k ≤ n) :
    qPoch a q n = qPoch a q k * qPoch (a * q ^ k) q (n - k) := by
  have hsum : k + (n - k) = n := by omega
  simpa [hsum] using qPoch_add q a k (n - k)

 
lemma qBinomialLHS_neg_eq_qPoch (q z : R) :
    ∀ n : Nat, qBinomialLHS q (-z) n = qPoch z q n
  | 0 => by
      simp [qBinomialLHS]
  | Nat.succ n => by
      rw [qBinomialLHS, qPoch_succ, qBinomialLHS_neg_eq_qPoch q z n]
      ring

 

theorem qBinomialTheorem_chanForm (q z : R) (n : Nat) :
    qPoch z q n =
      natSum (fun k => gaussianBinom q n k * q ^ (k * (k - 1) / 2) * (-1 : R) ^ k * z ^ k) n := by
  have h := finiteQBinomialTheorem q (-z) n
  rw [qBinomialLHS_neg_eq_qPoch q z n] at h
  calc
    qPoch z q n = qBinomialRHS q (-z) n := h
    _ = natSum
        (fun k => gaussianBinom q n k * q ^ (k * (k - 1) / 2) * (-1 : R) ^ k * z ^ k) n := by
      unfold qBinomialRHS qBinomialTerm
      exact natSum_congr_le n (fun k _ => by
        rw [show (-z) ^ k = (-1 : R) ^ k * z ^ k by
          rw [show -z = (-1 : R) * z by ring]
          rw [mul_pow]]
        ring)

end CommRing

section ComplexLimits

open Filter
open scoped Topology

 
theorem qPochhammer_qsq_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    qPochhammer (q ^ 2) N ≠ 0 := by
  rw [Ch02.qPochhammer_qsq_eq_jacobiProductEvenPartial]
  exact Finset.prod_ne_zero_iff.mpr fun n _ => Ch02.jacobiProductEvenFactor_ne_zero q hq n

 



theorem qPoch_mul_gaussian_center_add_eq_ratio (q : ℂ) (hq : ‖q‖ < 1)
    (N r : ℕ) (hr : r ≤ N) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r) =
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r)) := by
  have hcenter := gaussianBinom_center_add_mul_qPochhammer_eq (q ^ 2) N r hr
  have hden :
      qPochhammer (q ^ 2) (N + r) * qPochhammer (q ^ 2) (N - r) ≠ 0 := by
    exact mul_ne_zero (qPochhammer_qsq_ne_zero q hq (N + r))
      (qPochhammer_qsq_ne_zero q hq (N - r))
  simp only [qPoch_q_eq_qPochhammer]
  rw [eq_div_iff hden]
  rw [show qPochhammer (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r) *
      (qPochhammer (q ^ 2) (N + r) * qPochhammer (q ^ 2) (N - r)) =
      qPochhammer (q ^ 2) N *
        (gaussianBinom (q ^ 2) (2 * N) (N + r) * qPochhammer (q ^ 2) (N + r) *
          qPochhammer (q ^ 2) (N - r)) by ring]
  rw [hcenter]

 



theorem qPoch_mul_gaussian_center_sub_eq_ratio (q : ℂ) (hq : ‖q‖ < 1)
    (N r : ℕ) (hr : r ≤ N) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r) =
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r)) := by
  have hcenter := gaussianBinom_center_sub_mul_qPochhammer_eq (q ^ 2) N r hr
  have hden :
      qPochhammer (q ^ 2) (N - r) * qPochhammer (q ^ 2) (N + r) ≠ 0 := by
    exact mul_ne_zero (qPochhammer_qsq_ne_zero q hq (N - r))
      (qPochhammer_qsq_ne_zero q hq (N + r))
  simp only [qPoch_q_eq_qPochhammer]
  rw [eq_div_iff hden]
  rw [show qPochhammer (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r) *
      (qPochhammer (q ^ 2) (N - r) * qPochhammer (q ^ 2) (N + r)) =
      qPochhammer (q ^ 2) N *
        (gaussianBinom (q ^ 2) (2 * N) (N - r) * qPochhammer (q ^ 2) (N - r) *
          qPochhammer (q ^ 2) (N + r)) by ring]
  rw [hcenter]

 
private theorem exists_qPoch_qsq_norm_bound_qs11 (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖qPoch (q ^ 2) (q ^ 2) n‖ ≤ B := by
  have hlim := (Ch02.tendsto_qPoch_qsq q hq).norm
  have hbdd : BddAbove (Set.range fun n : ℕ => ‖qPoch (q ^ 2) (q ^ 2) n‖) :=
    hlim.bddAbove_range
  rcases hbdd with ⟨B, hB⟩
  refine ⟨max B 0, le_max_right _ _, fun n => ?_⟩
  exact (hB (Set.mem_range_self n)).trans (le_max_left _ _)

 
private theorem exists_qPoch_qsq_inv_norm_bound_qs11 (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ D := by
  let A : ℂ := ∏' n : ℕ, Ch02.jacobiProductEvenFactor q n
  have hA_ne : A ≠ 0 := Ch02.tprod_jacobiProductEvenFactor_ne_zero q hq
  have hlim : Tendsto (fun n : ℕ => qPoch (q ^ 2) (q ^ 2) n) atTop (𝓝 A) := by
    simpa [A] using Ch02.tendsto_qPoch_qsq q hq
  have hinv := (hlim.inv₀ hA_ne).norm
  have hbdd : BddAbove (Set.range fun n : ℕ => ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖) :=
    hinv.bddAbove_range
  rcases hbdd with ⟨D, hD⟩
  refine ⟨max D 0, le_max_right _ _, fun n => ?_⟩
  exact (hD (Set.mem_range_self n)).trans (le_max_left _ _)

 



theorem exists_qPoch_mul_gaussian_center_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N r : ℕ, r ≤ N →
      ‖qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r)‖ ≤ C ∧
      ‖qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r)‖ ≤ C := by
  rcases exists_qPoch_qsq_norm_bound_qs11 q hq with ⟨B, hB_nonneg, hB⟩
  rcases exists_qPoch_qsq_inv_norm_bound_qs11 q hq with ⟨D, hD_nonneg, hD⟩
  refine ⟨B * B * D * D, by positivity, fun N r hr => ?_⟩
  have hnum : ‖qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)‖ ≤ B * B := by
    rw [norm_mul]
    exact mul_le_mul (hB N) (hB (2 * N)) (norm_nonneg _) hB_nonneg
  have hnum_nonneg : 0 ≤ B * B := mul_nonneg hB_nonneg hB_nonneg
  have hden_add :
      ‖(qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))⁻¹‖ ≤
        D * D := by
    rw [mul_inv_rev, norm_mul]
    exact mul_le_mul (hD (N - r)) (hD (N + r)) (norm_nonneg _) hD_nonneg
  have hden_sub :
      ‖(qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))⁻¹‖ ≤
        D * D := by
    rw [mul_inv_rev, norm_mul]
    exact mul_le_mul (hD (N + r)) (hD (N - r)) (norm_nonneg _) hD_nonneg
  constructor
  · rw [qPoch_mul_gaussian_center_add_eq_ratio q hq N r hr]
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)‖ *
          ‖(qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))⁻¹‖
          ≤ (B * B) * (D * D) :=
        mul_le_mul hnum hden_add (norm_nonneg _) hnum_nonneg
      _ = B * B * D * D := by ring
  · rw [qPoch_mul_gaussian_center_sub_eq_ratio q hq N r hr]
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)‖ *
          ‖(qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))⁻¹‖
          ≤ (B * B) * (D * D) :=
        mul_le_mul hnum hden_sub (norm_nonneg _) hnum_nonneg
      _ = B * B * D * D := by ring

 
theorem tendsto_qPoch_qsq_two_mul (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (2 * N)) atTop
      (𝓝 (∏' n : ℕ, Ch02.jacobiProductEvenFactor q n)) := by
  have h2idx : Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
    exact tendsto_atTop_mono (f := fun N : ℕ => N) (g := fun N => 2 * N)
      (fun N => Nat.le_mul_of_pos_left N (by norm_num : 0 < 2)) tendsto_id
  exact (Ch02.tendsto_qPoch_qsq q hq).comp h2idx

 



theorem tendsto_qPoch_mul_gaussian_center_add (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r)) atTop
      (𝓝 1) := by
  let A : ℂ := ∏' n : ℕ, Ch02.jacobiProductEvenFactor q n
  have hA_ne : A ≠ 0 := Ch02.tprod_jacobiProductEvenFactor_ne_zero q hq
  have hN : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) N) atTop (𝓝 A) := by
    simpa [A] using Ch02.tendsto_qPoch_qsq q hq
  have h2N : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (2 * N)) atTop
      (𝓝 A) := by
    simpa [A] using tendsto_qPoch_qsq_two_mul q hq
  have hadd : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N + r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_add_atTop_nat r)
  have hsub : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N - r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_sub_atTop_nat r)
  have hratio : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))) atTop
      (𝓝 ((A * A) / (A * A))) := by
    exact (hN.mul h2N).div (hadd.mul hsub) (mul_ne_zero hA_ne hA_ne)
  have heq : (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + r)) =ᶠ[atTop]
      (fun N : ℕ =>
        (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
          (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))) := by
    filter_upwards [eventually_ge_atTop r] with N hNge
    exact qPoch_mul_gaussian_center_add_eq_ratio q hq N r hNge
  have hlim : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N + r) * qPoch (q ^ 2) (q ^ 2) (N - r))) atTop
      (𝓝 1) := by
    simpa [hA_ne] using hratio
  exact hlim.congr' heq.symm

 



theorem tendsto_qPoch_mul_gaussian_center_sub (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r)) atTop
      (𝓝 1) := by
  let A : ℂ := ∏' n : ℕ, Ch02.jacobiProductEvenFactor q n
  have hA_ne : A ≠ 0 := Ch02.tprod_jacobiProductEvenFactor_ne_zero q hq
  have hN : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) N) atTop (𝓝 A) := by
    simpa [A] using Ch02.tendsto_qPoch_qsq q hq
  have h2N : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (2 * N)) atTop
      (𝓝 A) := by
    simpa [A] using tendsto_qPoch_qsq_two_mul q hq
  have hadd : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N + r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_add_atTop_nat r)
  have hsub : Tendsto (fun N : ℕ => qPoch (q ^ 2) (q ^ 2) (N - r)) atTop
      (𝓝 A) := by
    exact hN.comp (tendsto_sub_atTop_nat r)
  have hratio : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))) atTop
      (𝓝 ((A * A) / (A * A))) := by
    exact (hN.mul h2N).div (hsub.mul hadd) (mul_ne_zero hA_ne hA_ne)
  have heq : (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - r)) =ᶠ[atTop]
      (fun N : ℕ =>
        (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
          (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))) := by
    filter_upwards [eventually_ge_atTop r] with N hNge
    exact qPoch_mul_gaussian_center_sub_eq_ratio q hq N r hNge
  have hlim : Tendsto (fun N : ℕ =>
      (qPoch (q ^ 2) (q ^ 2) N * qPoch (q ^ 2) (q ^ 2) (2 * N)) /
        (qPoch (q ^ 2) (q ^ 2) (N - r) * qPoch (q ^ 2) (q ^ 2) (N + r))) atTop
      (𝓝 1) := by
    simpa [hA_ne] using hratio
  exact hlim.congr' heq.symm

 



theorem tendsto_qPoch_mul_gaussian_center_pair (q z : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N *
        (gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) *
            z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) +
          gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) *
            z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2))) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairTerm q z r)) := by
  have hneg := (tendsto_qPoch_mul_gaussian_center_sub q hq (r + 1)).mul_const
    (z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2))
  have hpos := (tendsto_qPoch_mul_gaussian_center_add q hq (r + 1)).mul_const
    (z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2))
  convert hneg.add hpos using 1
  · ext N
    ring
  · simp [Ch02.jacobiSeriesSymmetricPairTerm]

 
noncomputable def gaussianWeightedPairTerm (q z : ℂ) (N r : ℕ) : ℂ :=
  gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) *
      z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) +
    gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) *
      z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2)

 
theorem tendsto_qPoch_mul_gaussianWeightedPairTerm (q z : ℂ) (hq : ‖q‖ < 1)
    (r : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N r) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairTerm q z r)) := by
  simpa [gaussianWeightedPairTerm] using tendsto_qPoch_mul_gaussian_center_pair q z hq r

 
noncomputable def gaussianWeightedPairPartial (q z : ℂ) (N M : ℕ) : ℂ :=
  ∑ r ∈ Finset.range M, gaussianWeightedPairTerm q z N r

@[simp] theorem gaussianWeightedPairPartial_zero (q z : ℂ) (N : ℕ) :
    gaussianWeightedPairPartial q z N 0 = 0 := by
  simp [gaussianWeightedPairPartial]

noncomputable def gaussianWeightedPairTail (q z : ℂ) (N M K : ℕ) : ℂ :=
  ∑ r ∈ Finset.Ico M K, gaussianWeightedPairTerm q z N r

 




noncomputable def gaussianWeightedTailSummand (q z : ℂ) (N M k : ℕ) : ℂ :=
  if M + k < N then
    qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N (M + k)
  else
    0

 



theorem exists_gaussianWeightedTailSummand_pairMajorant_bound (q z : ℂ)
    (hq : ‖q‖ < 1) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ N in atTop, ∀ k,
        ‖gaussianWeightedTailSummand q z N M k‖ ≤
          C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M) := by
  rcases exists_qPoch_mul_gaussian_center_norm_bound q hq with ⟨C, hC_nonneg, hC⟩
  refine ⟨C, hC_nonneg, Eventually.of_forall fun N k => ?_⟩
  by_cases hlt : M + k < N
  · have hMk : M + k = k + M := by omega
    have hoff : k + M + 1 ≤ N := by omega
    have hcoeff := hC N (k + M + 1) hoff
    let negTerm : ℂ :=
      z ^ (-(((k + M + 1 : ℕ) : ℤ))) * q ^ ((-(((k + M + 1 : ℕ) : ℤ))) ^ 2)
    let posTerm : ℂ :=
      z ^ (((k + M + 1 : ℕ) : ℤ)) * q ^ ((((k + M + 1 : ℕ) : ℤ)) ^ 2)
    let coeffNeg : ℂ :=
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N - (k + M + 1))
    let coeffPos : ℂ :=
      qPoch (q ^ 2) (q ^ 2) N * gaussianBinom (q ^ 2) (2 * N) (N + (k + M + 1))
    have hterm :
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N (k + M) =
          coeffNeg * negTerm + coeffPos * posTerm := by
      dsimp [coeffNeg, coeffPos, negTerm, posTerm]
      simp [gaussianWeightedPairTerm]
      ring
    rw [gaussianWeightedTailSummand, if_pos hlt, hMk, hterm]
    calc
      ‖coeffNeg * negTerm + coeffPos * posTerm‖
          ≤ ‖coeffNeg * negTerm‖ + ‖coeffPos * posTerm‖ :=
        norm_add_le _ _
      _ ≤ C * ‖negTerm‖ + C * ‖posTerm‖ := by
        have hneg : ‖coeffNeg * negTerm‖ ≤ C * ‖negTerm‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hcoeff.2 (norm_nonneg _)
        have hpos : ‖coeffPos * posTerm‖ ≤ C * ‖posTerm‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hcoeff.1 (norm_nonneg _)
        exact add_le_add
          hneg hpos
      _ = C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M) := by
        dsimp [negTerm, posTerm]
        rw [Ch02.jacobiSeriesSymmetricPairNormMajorant]
        rw [mul_add]
        norm_num [Int.natCast_add]
  · rw [gaussianWeightedTailSummand, if_neg hlt, norm_zero]
    exact mul_nonneg hC_nonneg (by
      rw [Ch02.jacobiSeriesSymmetricPairNormMajorant]
      positivity)

 
theorem tendsto_gaussianWeightedTailSummand (q z : ℂ) (hq : ‖q‖ < 1)
    (M k : ℕ) :
    Tendsto (fun N : ℕ => gaussianWeightedTailSummand q z N M k) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairTerm q z (M + k))) := by
  have hbase := tendsto_qPoch_mul_gaussianWeightedPairTerm q z hq (M + k)
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (M + k)] with N hN
  simp [gaussianWeightedTailSummand, hN]

 
theorem qPoch_mul_gaussianWeightedPairTail_eq_shiftedRange_sum (q z : ℂ)
    (N M : ℕ) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N =
      ∑ k ∈ Finset.range (N - M),
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTerm q z N (M + k) := by
  simp only [gaussianWeightedPairTail, Finset.mul_sum]
  rw [Finset.sum_Ico_eq_sum_range]

 
theorem qPoch_mul_gaussianWeightedPairTail_eq_shiftedTailSummand_sum (q z : ℂ)
    (N M : ℕ) :
    qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N =
      ∑ k ∈ Finset.range (N - M), gaussianWeightedTailSummand q z N M k := by
  rw [qPoch_mul_gaussianWeightedPairTail_eq_shiftedRange_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hklt : k < N - M := by simpa using hk
  have hMN : M + k < N := by omega
  simp [gaussianWeightedTailSummand, hMN]

 
theorem tsum_gaussianWeightedTailSummand (q z : ℂ) (N M : ℕ) :
    (∑' k : ℕ, gaussianWeightedTailSummand q z N M k) =
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N := by
  rw [tsum_eq_sum (s := Finset.range (N - M))]
  · rw [qPoch_mul_gaussianWeightedPairTail_eq_shiftedTailSummand_sum]
  · intro k hk
    have hkge : N - M ≤ k := by simpa using hk
    have hnot : ¬ M + k < N := by omega
    simp [gaussianWeightedTailSummand, hnot]

 



theorem gaussianWeightedPairPartial_eq_add_tail (q z : ℂ) {N M : ℕ} (hMN : M ≤ N) :
    gaussianWeightedPairPartial q z N N =
      gaussianWeightedPairPartial q z N M + gaussianWeightedPairTail q z N M N := by
  simp only [gaussianWeightedPairPartial, gaussianWeightedPairTail]
  exact (Finset.sum_range_add_sum_Ico _ hMN).symm

 



theorem tendsto_qPoch_mul_gaussianWeightedPairPartial (q z : ℂ) (hq : ‖q‖ < 1)
    (M : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairPartial q z N M) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPairPartial q z M)) := by
  simpa [gaussianWeightedPairPartial, gaussianWeightedPairTerm,
    Ch02.jacobiSeriesSymmetricPairPartial, Finset.mul_sum]
    using tendsto_finsetSum (Finset.range M)
      (fun r _ => tendsto_qPoch_mul_gaussian_center_pair q z hq r)

 
noncomputable def gaussianWeightedSymmetricPartial (q z : ℂ) (N M : ℕ) : ℂ :=
  gaussianBinom (q ^ 2) (2 * N) N + gaussianWeightedPairPartial q z N M

 



theorem gaussianWeightedSymmetricPartial_eq_add_tail (q z : ℂ) {N M : ℕ} (hMN : M ≤ N) :
    gaussianWeightedSymmetricPartial q z N N =
      gaussianWeightedSymmetricPartial q z N M + gaussianWeightedPairTail q z N M N := by
  simp only [gaussianWeightedSymmetricPartial]
  rw [gaussianWeightedPairPartial_eq_add_tail q z hMN]
  ring

 



theorem tendsto_qPoch_mul_gaussianWeightedSymmetricPartial (q z : ℂ)
    (hq : ‖q‖ < 1) (M : ℕ) :
    Tendsto (fun N : ℕ =>
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M) atTop
      (𝓝 (Ch02.jacobiSeriesSymmetricPartial q z M)) := by
  have hzero := tendsto_qPoch_mul_gaussian_center_add q hq 0
  have hpairs := tendsto_qPoch_mul_gaussianWeightedPairPartial q z hq M
  convert hzero.add hpairs using 1
  · ext N
    simp [gaussianWeightedSymmetricPartial]
    ring
  · rw [Ch02.jacobiSeriesSymmetricPartial_eq_one_add_pairPartial]

 
noncomputable def gaussianWeightedLaurentSummand (q z : ℂ) (N k : ℕ) : ℂ :=
  gaussianBinom (q ^ 2) (2 * N) k * z ^ ((k : Int) - (N : Int)) *
    q ^ (((k : Int) - (N : Int)) ^ 2)

 



theorem gaussianWeightedSymmetricPartial_eq_weightedLaurentNatSum (q z : ℂ) (N : ℕ) :
    gaussianWeightedSymmetricPartial q z N N =
      natSum (gaussianWeightedLaurentSummand q z N) (2 * N) := by
  rw [natSum_eq_sum_range]
  rw [show 2 * N + 1 = N + (N + 1) by omega]
  rw [Finset.sum_range_add]
  rw [Finset.sum_range_succ']
  rw [← Finset.sum_range_reflect (gaussianWeightedLaurentSummand q z N) N]
  simp only [gaussianWeightedSymmetricPartial, gaussianWeightedPairPartial,
    gaussianWeightedPairTerm, gaussianWeightedLaurentSummand]
  rw [Finset.sum_add_distrib]
  have hleft :
      (∑ j ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N - 1 - j) *
          z ^ ((↑(N - 1 - j) : Int) - ↑N) * q ^ (((↑(N - 1 - j) : Int) - ↑N) ^ 2)) =
      ∑ r ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) *
          z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) := by
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hrlt : r < N := by simpa using hr
    have hidx : N - 1 - r = N - (r + 1) := by omega
    have hcast : ((N - (r + 1) : ℕ) : ℤ) - (N : ℤ) =
        -(((r + 1 : ℕ) : ℤ)) := by
      omega
    rw [hidx, hcast]
  have hright :
      (∑ k ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N + (k + 1)) *
          z ^ ((↑(N + (k + 1)) : Int) - ↑N) * q ^ (((↑(N + (k + 1)) : Int) - ↑N) ^ 2)) =
      ∑ r ∈ Finset.range N,
        gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) *
          z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2) := by
    refine Finset.sum_congr rfl ?_
    intro r _
    have hcast : ((N + (r + 1) : ℕ) : ℤ) - (N : ℤ) = (((r + 1 : ℕ) : ℤ)) := by
      omega
    rw [hcast]
  rw [hleft, hright]
  simp
  ring

end ComplexLimits

section FiniteJTP

open Filter
open scoped Topology

variable {R : Type*} [Field R]

 






def finiteJTPSummand (q z : R) (n k : Nat) : R :=
  let l : Int := (k : Int) - (n : Int)
  gaussianBinom q (2 * n) k *
    q ^ ((l * (l - 1) / 2).toNat) *
    (-z) ^ l

 



def finiteJTPRHS (q z : R) (n : Nat) : R :=
  natSum (fun k => finiteJTPSummand q z n k) (2 * n)

 
lemma triangular_succ_add (n : Nat) :
    triangular (Nat.succ n) = triangular n + Nat.succ n := by
  simpa [triangular, Nat.succ_eq_add_one, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using Nat.triangle_succ (Nat.succ n)

lemma qPoch_succ_front (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = (1 - a) * qPoch (a * q) q n := by
  have h := qPoch_add q a 1 n
  simpa [qPoch, Nat.one_add, pow_one, mul_comm, mul_left_comm, mul_assoc] using h

lemma one_sub_div_qpow_succ (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    1 - z / q ^ Nat.succ n =
      (-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n) := by
  have hqpow : q ^ Nat.succ n ≠ 0 := pow_ne_zero _ hq
  field_simp [hz, hqpow]
  ring

lemma qPoch_substitute_div_qpow (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) :
    ∀ n : Nat,
      qPoch (z / q ^ n) q n =
        (-z) ^ n * (q ^ triangular n)⁻¹ * qPoch (z⁻¹ * q) q n
  | 0 => by
      simp [triangular]
  | Nat.succ n => by
      have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq
      have hqpow_succ : q ^ Nat.succ n ≠ 0 := pow_ne_zero _ hq
      calc
        qPoch (z / q ^ Nat.succ n) q (Nat.succ n)
            = (1 - z / q ^ Nat.succ n) *
                qPoch ((z / q ^ Nat.succ n) * q) q n := by
              rw [qPoch_succ_front]
        _ = (1 - z / q ^ Nat.succ n) * qPoch (z / q ^ n) q n := by
              have harg : (z / q ^ Nat.succ n) * q = z / q ^ n := by
                rw [pow_succ]
                field_simp [hq, hqpow]
              rw [harg]
        _ = ((-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n)) *
              qPoch (z / q ^ n) q n := by
              rw [one_sub_div_qpow_succ q z hz hq n]
        _ = ((-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n)) *
              ((-z) ^ n * (q ^ triangular n)⁻¹ * qPoch (z⁻¹ * q) q n) := by
              rw [qPoch_substitute_div_qpow q z hz hq n]
        _ = (-z) ^ Nat.succ n * (q ^ triangular (Nat.succ n))⁻¹ *
              qPoch (z⁻¹ * q) q (Nat.succ n) := by
              rw [qPoch_succ, triangular_succ_add]
              rw [pow_add]
              field_simp [hz, hq, hqpow, hqpow_succ]
              rw [pow_succ (-z) n, pow_succ q n]
              ring_nf

lemma qPoch_substitute_div_qpow_two_mul (q z : R) (hz : z ≠ 0) (hq : q ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) =
      (-z) ^ n * (q ^ triangular n)⁻¹ *
        (qPoch (z⁻¹ * q) q n * qPoch z q n) := by
  have hsplit := qPoch_split q (z / q ^ n) (2 * n) n (by omega)
  have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq
  have harg : (z / q ^ n) * q ^ n = z := by
    field_simp [hqpow]
  calc
    qPoch (z / q ^ n) q (2 * n)
        = qPoch (z / q ^ n) q n * qPoch ((z / q ^ n) * q ^ n) q (2 * n - n) := hsplit
    _ = qPoch (z / q ^ n) q n * qPoch z q n := by
          rw [harg]
          congr 1
          congr 1
          omega
    _ = (-z) ^ n * (q ^ triangular n)⁻¹ *
          (qPoch (z⁻¹ * q) q n * qPoch z q n) := by
          rw [qPoch_substitute_div_qpow q z hz hq n]
          ring

 




theorem qPoch_reflection_two_mul_shifted (q z : R) (hq : q ≠ 0) (hz : z ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) * q ^ triangular n =
      (-z) ^ n * qPoch (z⁻¹ * q) q n * qPoch z q n := by
  have hqtri : q ^ triangular n ≠ 0 := pow_ne_zero _ hq
  rw [qPoch_substitute_div_qpow_two_mul q z hz hq n]
  field_simp [hqtri]

 

 
private lemma neg_z_zpow_shift_qs11 (z : R) (hz : z ≠ 0) (n k : Nat) :
    (-z) ^ (n : Nat) * (-z) ^ ((k : Int) - (n : Int)) = (-z) ^ (k : Nat) := by
  have hnz : (-z : R) ≠ 0 := neg_ne_zero.mpr hz
  rw [← zpow_natCast (-z) n, ← zpow_natCast (-z) k, ← zpow_add₀ hnz]
  congr 1
  ring

 
private lemma int_l_mul_l_sub_one_div_two_nonneg_qs11 (l : Int) : 0 ≤ l * (l - 1) / 2 := by
  apply Int.ediv_nonneg _ (by omega)
  nlinarith [sq_nonneg (2 * l - 1)]

 
private lemma int_two_dvd_mul_pred_qs11 (l : Int) : (2 : Int) ∣ l * (l - 1) := by
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (l - 1), by rw [hm]; ring⟩
  · exact ⟨l * m, by rw [hm]; ring⟩

 

private lemma finiteJTP_exponent_shift_qs11 (n k : Nat) :
    ((((k : Int) - (n : Int)) * (((k : Int) - (n : Int)) - 1) / 2).toNat) + n * k =
      k * (k - 1) / 2 + triangular n := by
  set l : Int := (k : Int) - (n : Int)
  have hl_nn : 0 ≤ l * (l - 1) / 2 := int_l_mul_l_sub_one_div_two_nonneg_qs11 l
  apply Nat.cast_injective (R := Rat)
  have hE_cast :
      (((((l * (l - 1) / 2 : Int).toNat) : Nat) : Rat) =
        (l : Rat) * ((l : Rat) - 1) / 2) := by
    have hto_int : (((l * (l - 1) / 2 : Int).toNat : Int) = l * (l - 1) / 2) :=
      Int.toNat_of_nonneg hl_nn
    have hto_rat :
        (((((l * (l - 1) / 2 : Int).toNat) : Nat) : Rat) =
          ((l * (l - 1) / 2 : Int) : Rat)) := by
      exact_mod_cast hto_int
    rw [hto_rat]
    rw [Int.cast_div (int_two_dvd_mul_pred_qs11 l)
      (by norm_num : ((2 : Int) : Rat) ≠ 0)]
    push_cast
    ring
  have hk_cast :
      (((k * (k - 1) / 2 : Nat) : Rat) =
        (k : Rat) * ((k : Rat) - 1) / 2) := by
    rw [← Nat.choose_two_right k]
    rw [Nat.cast_choose_two Rat k]
  have htri_cast :
      ((triangular n : Nat) : Rat) = (n : Rat) * ((n : Rat) + 1) / 2 := by
    rw [show triangular n = Nat.choose (n + 1) 2 by
      rw [Nat.choose_two_right]
      simp [triangular, Nat.mul_comm]]
    rw [Nat.cast_choose_two Rat (n + 1)]
    push_cast
    ring
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hE_cast, hk_cast, htri_cast]
  subst l
  push_cast
  ring

 

private lemma summand_shift_qs11 (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n k : Nat) :
    (-z) ^ n * finiteJTPSummand q z n k =
      gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) * (-1) ^ k *
        (z / q ^ n) ^ k * q ^ (triangular n) := by
  simp only [finiteJTPSummand]
  set l : Int := (k : Int) - (n : Int)
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have hqnk : q ^ (n * k) ≠ 0 := pow_ne_zero _ hq
  have hqtri : q ^ (triangular n) ≠ 0 := pow_ne_zero _ hq
  
  have hzpow : (-z) ^ n * (-z) ^ l = (-z) ^ k := neg_z_zpow_shift_qs11 z hz n k
  
  have hneg_z_k : (-z : R) ^ k = (-1 : R) ^ k * z ^ k := by
    rw [show (-z : R) = (-1 : R) * z from by ring, mul_pow]
  
  have hdiv_k : (z / q ^ n) ^ k = z ^ k / q ^ (n * k) := by
    rw [div_pow, ← pow_mul]
  
  have hexp := finiteJTP_exponent_shift_qs11 n k
  
  
  
  
  
  rw [hdiv_k]
  field_simp [hqn, hqnk, hqtri]
  calc
    (-z) ^ n * gaussianBinom q (2 * n) k * q ^ (l * (l - 1) / 2).toNat *
          (-z) ^ l * q ^ (n * k)
        = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            (q ^ (l * (l - 1) / 2).toNat * q ^ (n * k)) := by
          rw [show (-z) ^ n * gaussianBinom q (2 * n) k *
              q ^ (l * (l - 1) / 2).toNat * (-z) ^ l * q ^ (n * k) =
              gaussianBinom q (2 * n) k * q ^ (l * (l - 1) / 2).toNat *
                ((-z) ^ n * (-z) ^ l) * q ^ (n * k) by ring]
          rw [hzpow, hneg_z_k]
          ring
    _ = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            q ^ ((l * (l - 1) / 2).toNat + n * k) := by
          rw [pow_add]
    _ = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            q ^ (k * (k - 1) / 2 + triangular n) := by
          rw [show (l * (l - 1) / 2).toNat + n * k =
            k * (k - 1) / 2 + triangular n from by simpa [l] using hexp]
    _ = gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) *
          (-1 : R) ^ k * z ^ k * q ^ triangular n := by
          rw [pow_add]
          ring

 




theorem finiteJTPSummand_qsq_neg_zq (q z : ℂ) (hq : q ≠ 0) (n k : Nat) :
    finiteJTPSummand (q ^ 2) (-(z * q)) n k =
      gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
        q ^ (((k : Int) - (n : Int)) ^ 2) := by
  simp only [finiteJTPSummand]
  set l : Int := (k : Int) - (n : Int)
  have hl_nonneg : 0 ≤ l * (l - 1) / 2 := int_l_mul_l_sub_one_div_two_nonneg_qs11 l
  have htwo : (2 : Int) ∣ l * (l - 1) := int_two_dvd_mul_pred_qs11 l
  have hpow : (q ^ 2) ^ (l * (l - 1) / 2).toNat = q ^ (l * (l - 1)) := by
    have hto : (((l * (l - 1) / 2).toNat : Int) = l * (l - 1) / 2) :=
      Int.toNat_of_nonneg hl_nonneg
    rw [← zpow_natCast (q ^ 2) (l * (l - 1) / 2).toNat]
    rw [hto]
    change (q ^ (2 : ℤ)) ^ (l * (l - 1) / 2) = q ^ (l * (l - 1))
    rw [← zpow_mul q (2 : ℤ) (l * (l - 1) / 2)]
    congr 1
    have hdiv := Int.ediv_mul_cancel htwo
    omega
  rw [hpow]
  rw [show -(-(z * q)) = z * q by ring]
  rw [mul_zpow]
  rw [show gaussianBinom (q ^ 2) (2 * n) k * q ^ (l * (l - 1)) * (z ^ l * q ^ l) =
      gaussianBinom (q ^ 2) (2 * n) k * z ^ l * (q ^ (l * (l - 1)) * q ^ l) by
    ring]
  rw [← zpow_add₀ hq]
  congr 2
  ring

 
theorem finiteJTPRHS_qsq_neg_zq (q z : ℂ) (hq : q ≠ 0) (n : Nat) :
    finiteJTPRHS (q ^ 2) (-(z * q)) n =
      natSum (fun k =>
        gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
          q ^ (((k : Int) - (n : Int)) ^ 2)) (2 * n) := by
  unfold finiteJTPRHS
  exact natSum_congr_le (2 * n) fun k _ => finiteJTPSummand_qsq_neg_zq q z hq n k

 
private lemma finiteJTPRHS_mul_neg_z_pow_qs11 (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    (-z) ^ n * finiteJTPRHS q z n =
      qPoch (z / q ^ n) q (2 * n) * q ^ (triangular n) := by
  rw [qBinomialTheorem_chanForm q (z / q ^ n) (2 * n)]
  simp only [finiteJTPRHS]
  
  rw [← natSum_mul_left ((-z) ^ n)
    (fun k => finiteJTPSummand q z n k) (2 * n)]
  rw [← natSum_mul_right
    (fun k => gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) *
      (-1) ^ k * (z / q ^ n) ^ k) (q ^ triangular n) (2 * n)]
  exact natSum_congr_le (2 * n) fun k _ => summand_shift_qs11 q z hz hq n k

 



theorem finite_jacobi_triple_product (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    qPoch z q n * qPoch (z⁻¹ * q) q n = finiteJTPRHS q z n := by
  have hnz : (-z) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hz)
  have hrefl := qPoch_reflection_two_mul_shifted q z hq hz n
  have hsum := finiteJTPRHS_mul_neg_z_pow_qs11 q z hz hq n
  
  
  
  have h : (-z) ^ n * finiteJTPRHS q z n =
      (-z) ^ n * (qPoch z q n * qPoch (z⁻¹ * q) q n) := by
    rw [hsum, hrefl]; ring
  exact (mul_left_cancel₀ hnz h).symm

 



theorem jacobiProductPartial_eq_qPoch_mul_finiteJTPRHS (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) (n : Nat) :
    Ch02.jacobiProductPartial q z n =
      qPoch (q ^ 2) (q ^ 2) n * finiteJTPRHS (q ^ 2) (-(z * q)) n := by
  rw [Ch02.jacobiProductPartial_eq_qPoch]
  have hparam : (-(z * q))⁻¹ * q ^ 2 = -(z⁻¹ * q) := by
    field_simp [hq, hz]
  have hfinite := finite_jacobi_triple_product (q ^ 2) (-(z * q))
    (neg_ne_zero.mpr (mul_ne_zero hz hq)) (pow_ne_zero 2 hq) n
  rw [hparam] at hfinite
  rw [← hfinite]
  ring

 




theorem jacobiProductPartial_eq_qPoch_mul_weightedLaurentSum (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) (n : Nat) :
    Ch02.jacobiProductPartial q z n =
      qPoch (q ^ 2) (q ^ 2) n *
        natSum (fun k =>
          gaussianBinom (q ^ 2) (2 * n) k * z ^ ((k : Int) - (n : Int)) *
            q ^ (((k : Int) - (n : Int)) ^ 2)) (2 * n) := by
  rw [jacobiProductPartial_eq_qPoch_mul_finiteJTPRHS q z hq hz n]
  rw [finiteJTPRHS_qsq_neg_zq q z hq n]

 



theorem jacobiProductPartial_eq_qPoch_mul_gaussianWeightedSymmetricPartial (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) (N : Nat) :
    Ch02.jacobiProductPartial q z N =
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N N := by
  rw [jacobiProductPartial_eq_qPoch_mul_weightedLaurentSum q z hq hz N]
  rw [gaussianWeightedSymmetricPartial_eq_weightedLaurentNatSum]
  congr 1

 



theorem jacobiProductPartial_eq_qPoch_mul_fixedSymmetricPartial_add_tail (q z : ℂ)
    (hq : q ≠ 0) (hz : z ≠ 0) {N M : Nat} (hMN : M ≤ N) :
    Ch02.jacobiProductPartial q z N =
      qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M +
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N := by
  rw [jacobiProductPartial_eq_qPoch_mul_gaussianWeightedSymmetricPartial q z hq hz N]
  rw [gaussianWeightedSymmetricPartial_eq_add_tail q z hMN]
  ring

 



theorem jacobiTripleProduct_of_gaussianWeightedTail_tendsto (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat)
    (htail :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (Ch02.jacobiInfiniteSeries q z - Ch02.jacobiSeriesSymmetricPartial q z M))) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  have hproduct := Ch02.tendsto_jacobiProductPartial q z hq_norm
  have hcore := tendsto_qPoch_mul_gaussianWeightedSymmetricPartial q z hq_norm M
  have hsum :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M +
          qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (Ch02.jacobiInfiniteSeries q z)) := by
    have h := hcore.add htail
    simpa using h
  have hdecomp :
      (fun N : ℕ => Ch02.jacobiProductPartial q z N) =ᶠ[atTop]
        (fun N : ℕ =>
          qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedSymmetricPartial q z N M +
            qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) := by
    filter_upwards [eventually_ge_atTop M] with N hMN
    exact jacobiProductPartial_eq_qPoch_mul_fixedSymmetricPartial_add_tail q z hq hz hMN
  have hproduct_to_series : Tendsto (fun N : ℕ => Ch02.jacobiProductPartial q z N) atTop
      (𝓝 (Ch02.jacobiInfiniteSeries q z)) :=
    hsum.congr' hdecomp.symm
  exact tendsto_nhds_unique hproduct hproduct_to_series

 



theorem jacobiTripleProduct_of_gaussianWeightedTail_tendsto_tsum (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat)
    (htail :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (∑' n : ℕ, Ch02.jacobiSeriesSymmetricPairTerm q z (n + M)))) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  refine jacobiTripleProduct_of_gaussianWeightedTail_tendsto q z hq_norm hq hz M ?_
  simpa [Ch02.tsum_jacobiSeriesSymmetricPairTerm_tail q z hq_norm M] using htail

 



theorem jacobiTripleProduct_of_gaussianWeightedTail_dominated (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat)
    (bound : ℕ → ℝ) (h_sum : Summable bound)
    (h_bound :
      ∀ᶠ N in atTop, ∀ k,
        ‖gaussianWeightedTailSummand q z N M k‖ ≤ bound k) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  have htail_tsum :
      Tendsto (fun N : ℕ => ∑' k : ℕ, gaussianWeightedTailSummand q z N M k) atTop
        (𝓝 (∑' k : ℕ, Ch02.jacobiSeriesSymmetricPairTerm q z (k + M))) := by
    exact tendsto_tsum_of_dominated_convergence h_sum
      (fun k => by
        simpa [Nat.add_comm] using tendsto_gaussianWeightedTailSummand q z hq_norm M k)
      h_bound
  have htail :
      Tendsto (fun N : ℕ =>
        qPoch (q ^ 2) (q ^ 2) N * gaussianWeightedPairTail q z N M N) atTop
        (𝓝 (∑' k : ℕ, Ch02.jacobiSeriesSymmetricPairTerm q z (k + M))) :=
    htail_tsum.congr' (Eventually.of_forall fun N =>
      tsum_gaussianWeightedTailSummand q z N M)
  refine jacobiTripleProduct_of_gaussianWeightedTail_tendsto_tsum q z hq_norm hq hz M ?_
  simpa [Nat.add_comm] using htail

 




theorem jacobiTripleProduct_of_gaussianWeightedTail_norm_le_pairMajorant (q z : ℂ)
    (hq_norm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) (M : Nat) (C : ℝ)
    (h_bound :
      ∀ᶠ N in atTop, ∀ k,
        ‖gaussianWeightedTailSummand q z N M k‖ ≤
          C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M)) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  have hmajorant : Summable fun r : ℕ =>
      Ch02.jacobiSeriesSymmetricPairNormMajorant q z r :=
    Ch02.summable_jacobiSeriesSymmetricPairNormMajorant q z hq_norm
  have hshift : Summable fun k : ℕ =>
      Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M) := by
    exact (summable_nat_add_iff M).mpr hmajorant
  exact jacobiTripleProduct_of_gaussianWeightedTail_dominated q z hq_norm hq hz M
    (fun k => C * Ch02.jacobiSeriesSymmetricPairNormMajorant q z (k + M))
    (hshift.mul_left C) h_bound

 



theorem jacobiTripleProduct_via_finiteJTP (q z : ℂ) (hq_norm : ‖q‖ < 1) (hz : z ≠ 0) :
    Ch02.jacobiInfiniteProduct q z = Ch02.jacobiInfiniteSeries q z := by
  by_cases hq : q = 0
  · subst q
    exact Ch02.jacobiTripleProduct_q_zero z
  · rcases exists_gaussianWeightedTailSummand_pairMajorant_bound q z hq_norm 0 with
      ⟨C, _hC_nonneg, hbound⟩
    exact jacobiTripleProduct_of_gaussianWeightedTail_norm_le_pairMajorant q z hq_norm hq hz 0 C
      hbound

 
end FiniteJTP

end Ch03

namespace Ch02

 



theorem jacobiTripleProduct (q z : ℂ) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jacobiInfiniteProduct q z = jacobiInfiniteSeries q z :=
  Ch03.jacobiTripleProduct_via_finiteJTP q z hq hz

end Ch02

end PartI
end QseriesFormalization
end

/- QseriesFormalization.Chapter04 -/
section
namespace QseriesFormalization
namespace PartI
namespace Ch04

open QseriesFormalization.PartI.Ch02 (jacobiInfiniteProduct jacobiInfiniteSeries jacobiTripleProduct)
open QseriesFormalization.PartI.Ch03 (finiteJTPRHS finite_jacobi_triple_product)
open Filter

open scoped Topology

section Field

variable {R : Type*} [Field R]

 
def eulerProductTrunc (q : R) (n : Nat) : R :=
  qPochhammer q n

@[simp] theorem eulerProductTrunc_succ (q : R) (n : Nat) :
    eulerProductTrunc q (Nat.succ n) =
      eulerProductTrunc q n * (1 - q ^ (Nat.succ n)) := by
  rfl

 
noncomputable def eulerPentagonalCubicProductFactor (q : ℂ) (n : ℕ) : ℂ :=
  (1 - q ^ (3 * (n + 1))) *
    (1 - q ^ (3 * (n + 1) - 2)) *
    (1 - q ^ (3 * (n + 1) - 1))

 
theorem jacobiProductEvenFactor_eulerPentagonal_substitution
    (q Q : ℂ) (hQ : Q ^ 2 = q ^ 3) (n : ℕ) :
    Ch02.jacobiProductEvenFactor Q n = 1 - q ^ (3 * (n + 1)) := by
  simp [Ch02.jacobiProductEvenFactor]
  rw [show Q ^ (2 * (n + 1)) = (Q ^ 2) ^ (n + 1) by rw [pow_mul]]
  rw [hQ]
  rw [pow_mul]

 
theorem jacobiProductOddFactor_eulerPentagonal_substitution_left
    (q Q : ℂ) (hq : q ≠ 0) (hQ : Q ^ 2 = q ^ 3) (n : ℕ) :
    Ch02.jacobiProductOddFactor Q (-(Q / q ^ 2)) n =
      1 - q ^ (3 * (n + 1) - 2) := by
  have hpow : Q ^ (2 * (n + 1) - 1) = Q * (Q ^ 2) ^ n := by
    rw [show 2 * (n + 1) - 1 = 1 + 2 * n by omega]
    rw [pow_add, pow_mul]
    simp
  have hterm :
      (-(Q / q ^ 2)) * Q ^ (2 * (n + 1) - 1) =
        -q ^ (3 * (n + 1) - 2) := by
    rw [hpow, hQ]
    rw [← pow_mul]
    rw [show 3 * (n + 1) - 2 = 1 + 3 * n by omega]
    rw [pow_add]
    field_simp [hq]
    rw [hQ]
  rw [Ch02.jacobiProductOddFactor, hterm]
  ring

 
theorem jacobiProductOddFactor_eulerPentagonal_substitution_right
    (q Q : ℂ) (hq : q ≠ 0) (hQ : Q ^ 2 = q ^ 3) (n : ℕ) :
    Ch02.jacobiProductOddFactor Q (-(Q / q ^ 2))⁻¹ n =
      1 - q ^ (3 * (n + 1) - 1) := by
  have hQnz : Q ≠ 0 := by
    intro hzero
    have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq
    apply hq3
    rw [← hQ, hzero]
    norm_num
  have hpow : Q ^ (2 * (n + 1) - 1) = Q * (Q ^ 2) ^ n := by
    rw [show 2 * (n + 1) - 1 = 1 + 2 * n by omega]
    rw [pow_add, pow_mul]
    simp
  have hterm :
      (-(Q / q ^ 2))⁻¹ * Q ^ (2 * (n + 1) - 1) =
        -q ^ (3 * (n + 1) - 1) := by
    rw [hpow, hQ]
    rw [← pow_mul]
    rw [show 3 * (n + 1) - 1 = 2 + 3 * n by omega]
    rw [pow_add]
    field_simp [hq, hQnz]
  rw [Ch02.jacobiProductOddFactor, hterm]
  ring

 
theorem jacobiProductNatFactor_eulerPentagonal_substitution
    (q Q : ℂ) (hq : q ≠ 0) (hQ : Q ^ 2 = q ^ 3) (n : ℕ) :
    Ch02.jacobiProductNatFactor Q (-(Q / q ^ 2)) n =
      eulerPentagonalCubicProductFactor q n := by
  rw [Ch02.jacobiProductNatFactor, eulerPentagonalCubicProductFactor,
    jacobiProductEvenFactor_eulerPentagonal_substitution q Q hQ n,
    jacobiProductOddFactor_eulerPentagonal_substitution_left q Q hq hQ n,
    jacobiProductOddFactor_eulerPentagonal_substitution_right q Q hq hQ n]

 
theorem jacobiInfiniteProduct_eulerPentagonal_substitution_eq_tprod
    (q Q : ℂ) (hq : q ≠ 0) (hQ : Q ^ 2 = q ^ 3) :
    jacobiInfiniteProduct Q (-(Q / q ^ 2)) =
      ∏' n : ℕ, eulerPentagonalCubicProductFactor q n := by
  rw [Ch02.jacobiInfiniteProduct_eq_tprod_natFactor]
  exact tprod_congr fun n =>
    jacobiProductNatFactor_eulerPentagonal_substitution q Q hq hQ n

 
theorem eulerPentagonalCubicProduct_partial_eq_qPochhammer (q : ℂ) (N : ℕ) :
    (∏ n ∈ Finset.range N, eulerPentagonalCubicProductFactor q n) =
      qPochhammer q (3 * N) := by
  induction N with
  | zero =>
      simp [eulerPentagonalCubicProductFactor]
  | succ N ih =>
      rw [Finset.prod_range_succ, ih]
      have hpoch :
          qPochhammer q (3 * (N + 1)) =
            qPochhammer q (3 * N) *
              (1 - q ^ (3 * N + 1)) *
              (1 - q ^ (3 * N + 2)) *
              (1 - q ^ (3 * N + 3)) := by
        rw [show 3 * (N + 1) = Nat.succ (Nat.succ (Nat.succ (3 * N))) by omega]
        simp only [qPochhammer_succ]
      rw [hpoch]
      simp [eulerPentagonalCubicProductFactor,
        show 3 * (N + 1) = 3 * N + 3 by omega]
      ring

 
private lemma int_two_dvd_mul_succ_qs12 (l : Int) : (2 : Int) ∣ l * (l + 1) := by
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (l + 1), by rw [hm]; ring⟩
  · exact ⟨l * (m + 1), by rw [hm]; ring⟩

private lemma int_two_dvd_mul_three_sub_one_qs12 (l : Int) : (2 : Int) ∣ l * (3 * l - 1) := by
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (3 * l - 1), by rw [hm]; ring⟩
  · exact ⟨l * (3 * m + 1), by rw [hm]; ring⟩

private lemma int_three_mul_tri_sub_two_eq_qs12 (j : Int) :
    3 * (j * (j + 1) / 2) - 2 * j = j * (3 * j - 1) / 2 := by
  have h1 : (2 : Int) ∣ j * (j + 1) := int_two_dvd_mul_succ_qs12 j
  have h2 : (2 : Int) ∣ j * (3 * j - 1) := int_two_dvd_mul_three_sub_one_qs12 j
  apply (mul_right_injective₀ (show (2 : Int) ≠ 0 by norm_num))
  calc
    2 * (3 * (j * (j + 1) / 2) - 2 * j) = 3 * (j * (j + 1)) - 4 * j := by
      rw [mul_sub]
      rw [show 2 * (3 * (j * (j + 1) / 2)) =
          3 * ((j * (j + 1) / 2) * 2) by ring]
      rw [Int.ediv_mul_cancel h1]
      ring
    _ = j * (3 * j - 1) := by ring
    _ = 2 * (j * (3 * j - 1) / 2) := by
      rw [show 2 * (j * (3 * j - 1) / 2) =
          (j * (3 * j - 1) / 2) * 2 by ring]
      rw [Int.ediv_mul_cancel h2]

private lemma zpow_Q_sq_eulerPentagonal_substitution_qs12
    (q Q : ℂ) (hQ : Q ^ 2 = q ^ 3) (j : Int) :
    Q ^ (j * (j + 1)) = q ^ (3 * (j * (j + 1) / 2)) := by
  have hdiv : (2 : Int) ∣ j * (j + 1) := int_two_dvd_mul_succ_qs12 j
  have hmul : 2 * (j * (j + 1) / 2) = j * (j + 1) := by
    rw [show 2 * (j * (j + 1) / 2) = (j * (j + 1) / 2) * 2 by ring]
    exact Int.ediv_mul_cancel hdiv
  calc
    Q ^ (j * (j + 1)) = Q ^ (2 * (j * (j + 1) / 2)) := by rw [hmul]
    _ = (Q ^ (2 : Int)) ^ (j * (j + 1) / 2) := by rw [zpow_mul]
    _ = (Q ^ 2) ^ (j * (j + 1) / 2) := by rfl
    _ = (q ^ 3) ^ (j * (j + 1) / 2) := by rw [hQ]
    _ = q ^ (3 * (j * (j + 1) / 2)) := by
      simpa using (zpow_mul q (3 : ℤ) (j * (j + 1) / 2)).symm

 
theorem jacobiSeriesTerm_eulerPentagonal_substitution
    (q Q : ℂ) (hq : q ≠ 0) (hQ : Q ^ 2 = q ^ 3) (j : Int) :
    (-(Q / q ^ 2)) ^ j * Q ^ (j ^ 2) =
      (-1 : ℂ) ^ j * q ^ (j * (3 * j - 1) / 2) := by
  rw [show j ^ 2 = j * j by ring]
  have hQnz : Q ≠ 0 := by
    intro hzero
    have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq
    apply hq3
    rw [← hQ, hzero]
    norm_num
  have hbase : (-(Q / q ^ 2) : ℂ) = (-1 : ℂ) * Q * q ^ (-2 : ℤ) := by
    field_simp [hq]
  have hqneg : ((q ^ (-2 : ℤ)) ^ j) = q ^ ((-2 : ℤ) * j) := by
    simpa using (zpow_mul q (-2 : ℤ) j).symm
  rw [hbase]
  rw [mul_zpow, mul_zpow]
  rw [show ((-1 : ℂ) ^ j * Q ^ j * ((q ^ (-2 : ℤ)) ^ j)) * Q ^ (j * j) =
      (-1 : ℂ) ^ j * (Q ^ j * Q ^ (j * j)) * ((q ^ (-2 : ℤ)) ^ j) by ring]
  rw [← zpow_add₀ hQnz]
  rw [show j + j * j = j * (j + 1) by ring]
  rw [zpow_Q_sq_eulerPentagonal_substitution_qs12 q Q hQ j]
  rw [hqneg]
  rw [show (-1 : ℂ) ^ j * q ^ (3 * (j * (j + 1) / 2)) * q ^ ((-2 : ℤ) * j) =
      (-1 : ℂ) ^ j * (q ^ (3 * (j * (j + 1) / 2)) * q ^ ((-2 : ℤ) * j)) by ring]
  rw [← zpow_add₀ hq]
  rw [show 3 * (j * (j + 1) / 2) + (-2 : ℤ) * j =
      3 * (j * (j + 1) / 2) - 2 * j by ring]
  rw [int_three_mul_tri_sub_two_eq_qs12 j]

 
theorem jacobiInfiniteSeries_eulerPentagonal_substitution_eq_tsum_minus
    (q Q : ℂ) (hq : q ≠ 0) (hQ : Q ^ 2 = q ^ 3) :
    jacobiInfiniteSeries Q (-(Q / q ^ 2)) =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (3 * j - 1) / 2) := by
  rw [jacobiInfiniteSeries]
  exact tsum_congr fun j =>
    jacobiSeriesTerm_eulerPentagonal_substitution q Q hq hQ j

 
theorem eulerPentagonal_tsum_minus_eq_plus (q : ℂ) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (3 * j - 1) / 2)) =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (3 * j + 1) / 2) := by
  rw [← (Equiv.neg ℤ).tsum_eq
    (fun j : ℤ => (-1 : ℂ) ^ j * q ^ (j * (3 * j - 1) / 2))]
  exact tsum_congr fun j => by
    simp only [Equiv.neg_apply]
    have hsign : (-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j := by
      by_cases h : Even j <;> simp [neg_one_zpow_eq_ite, h]
    rw [hsign]
    congr 1
    ring_nf

 
theorem jacobiInfiniteSeries_eulerPentagonal_substitution_eq_tsum_plus
    (q Q : ℂ) (hq : q ≠ 0) (hQ : Q ^ 2 = q ^ 3) :
    jacobiInfiniteSeries Q (-(Q / q ^ 2)) =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (3 * j + 1) / 2) := by
  rw [jacobiInfiniteSeries_eulerPentagonal_substitution_eq_tsum_minus q Q hq hQ]
  exact eulerPentagonal_tsum_minus_eq_plus q

 
theorem eulerPentagonal_cubicProduct_eq_tsum
    (q Q : ℂ) (hQnorm : ‖Q‖ < 1) (hq : q ≠ 0) (hQ : Q ^ 2 = q ^ 3) :
    (∏' n : ℕ, eulerPentagonalCubicProductFactor q n) =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (3 * j + 1) / 2) := by
  have hQnz : Q ≠ 0 := by
    intro hzero
    have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq
    apply hq3
    rw [← hQ, hzero]
    norm_num
  have hz : (-(Q / q ^ 2) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hQnz (pow_ne_zero 2 hq))
  calc
    (∏' n : ℕ, eulerPentagonalCubicProductFactor q n)
        = jacobiInfiniteProduct Q (-(Q / q ^ 2)) := by
          exact (jacobiInfiniteProduct_eulerPentagonal_substitution_eq_tprod q Q hq hQ).symm
    _ = jacobiInfiniteSeries Q (-(Q / q ^ 2)) :=
          jacobiTripleProduct Q (-(Q / q ^ 2)) hQnorm hz
    _ = ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (3 * j + 1) / 2) :=
          jacobiInfiniteSeries_eulerPentagonal_substitution_eq_tsum_plus q Q hq hQ

 






 
def rrMod5Factor (q : ℂ) (k : ℕ) (n : ℕ) : ℂ :=
  1 - q ^ (k + 5 * n)

@[simp] theorem rrMod5Factor_def (q : ℂ) (k n : ℕ) :
    rrMod5Factor q k n = 1 - q ^ (k + 5 * n) := rfl

 
def eulerPentagonalProductFactor (q : ℂ) (n : ℕ) : ℂ :=
  1 - q ^ (n + 1)

 
noncomputable def eulerPentagonalInfiniteProduct (q : ℂ) : ℂ :=
  ∏' n : ℕ, eulerPentagonalProductFactor q n

private theorem summable_norm_eulerPentagonalProduct_tail_qs12 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖-q ^ (n + 1)‖ := by
  have h := Ch02.summable_norm_mul_geometric_complex (-q) q hq
  refine h.congr fun n => ?_
  congr 1
  rw [show -q * q ^ n = -q ^ (n + 1) by
    rw [pow_succ']
    ring]

 
theorem multipliable_eulerPentagonalProductFactor (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => eulerPentagonalProductFactor q n := by
  have h := multipliable_one_add_of_summable (summable_norm_eulerPentagonalProduct_tail_qs12 q hq)
  simpa [eulerPentagonalProductFactor, sub_eq_add_neg] using h

 
theorem eulerPentagonalProductFactor_partial_eq_qPochhammer (q : ℂ) (N : ℕ) :
    (∏ n ∈ Finset.range N, eulerPentagonalProductFactor q n) = qPochhammer q N := by
  induction N with
  | zero =>
      simp [eulerPentagonalProductFactor]
  | succ N ih =>
      rw [Finset.prod_range_succ, ih, qPochhammer_succ]
      simp [eulerPentagonalProductFactor]

 
theorem tendsto_eulerPentagonalProductTrunc (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPochhammer q N) atTop
      (𝓝 (eulerPentagonalInfiniteProduct q)) := by
  have h := (multipliable_eulerPentagonalProductFactor q hq).tendsto_prod_tprod_nat
  simpa [eulerPentagonalInfiniteProduct,
    eulerPentagonalProductFactor_partial_eq_qPochhammer] using h

 
private theorem summable_norm_eulerPentagonalCubicProduct_tail0_qs12 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖-q ^ (3 * (n + 1))‖ := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := Ch02.summable_norm_mul_geometric_complex (-(q ^ 3)) (q ^ 3) hq3
  refine h.congr fun n => ?_
  congr 1
  rw [show -(q ^ 3) * (q ^ 3) ^ n = -q ^ (3 * (n + 1)) by
    rw [← pow_mul]
    rw [show 3 * (n + 1) = 3 + 3 * n by omega]
    rw [pow_add]
    ring]

private theorem summable_norm_eulerPentagonalCubicProduct_tail1_qs12 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖-q ^ (3 * (n + 1) - 2)‖ := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := Ch02.summable_norm_mul_geometric_complex (-q) (q ^ 3) hq3
  refine h.congr fun n => ?_
  congr 1
  rw [show -q * (q ^ 3) ^ n = -q ^ (3 * (n + 1) - 2) by
    rw [← pow_mul]
    rw [show 3 * (n + 1) - 2 = 1 + 3 * n by omega]
    rw [pow_add]
    ring]

private theorem summable_norm_eulerPentagonalCubicProduct_tail2_qs12 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖-q ^ (3 * (n + 1) - 1)‖ := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := Ch02.summable_norm_mul_geometric_complex (-(q ^ 2)) (q ^ 3) hq3
  refine h.congr fun n => ?_
  congr 1
  rw [show -(q ^ 2) * (q ^ 3) ^ n = -q ^ (3 * (n + 1) - 1) by
    rw [← pow_mul]
    rw [show 3 * (n + 1) - 1 = 2 + 3 * n by omega]
    rw [pow_add]
    ring]

 
theorem multipliable_eulerPentagonalCubicProductFactor (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => eulerPentagonalCubicProductFactor q n := by
  have h0 : Multipliable fun n : ℕ => 1 - q ^ (3 * (n + 1)) := by
    have h := multipliable_one_add_of_summable
      (summable_norm_eulerPentagonalCubicProduct_tail0_qs12 q hq)
    simpa [sub_eq_add_neg] using h
  have h1 : Multipliable fun n : ℕ => 1 - q ^ (3 * (n + 1) - 2) := by
    have h := multipliable_one_add_of_summable
      (summable_norm_eulerPentagonalCubicProduct_tail1_qs12 q hq)
    simpa [sub_eq_add_neg] using h
  have h2 : Multipliable fun n : ℕ => 1 - q ^ (3 * (n + 1) - 1) := by
    have h := multipliable_one_add_of_summable
      (summable_norm_eulerPentagonalCubicProduct_tail2_qs12 q hq)
    simpa [sub_eq_add_neg] using h
  exact ((h0.mul h1).mul h2).congr fun n => by
    simp [eulerPentagonalCubicProductFactor, mul_assoc]

 
theorem eulerPentagonalInfiniteProduct_eq_tprod_cubicProductFactor
    (q : ℂ) (hq : ‖q‖ < 1) :
    eulerPentagonalInfiniteProduct q =
      ∏' n : ℕ, eulerPentagonalCubicProductFactor q n := by
  have h3 : Tendsto (fun N : ℕ => 3 * N) atTop atTop := by
    exact tendsto_atTop_mono (f := fun N : ℕ => N) (g := fun N => 3 * N)
      (fun N => Nat.le_mul_of_pos_left N (by norm_num : 0 < 3)) tendsto_id
  have heuler : Tendsto (fun N : ℕ => qPochhammer q (3 * N)) atTop
      (𝓝 (eulerPentagonalInfiniteProduct q)) := by
    exact (tendsto_eulerPentagonalProductTrunc q hq).comp h3
  have hcubic : Tendsto (fun N : ℕ => qPochhammer q (3 * N)) atTop
      (𝓝 (∏' n : ℕ, eulerPentagonalCubicProductFactor q n)) := by
    have h := (multipliable_eulerPentagonalCubicProductFactor q hq).tendsto_prod_tprod_nat
    simpa [eulerPentagonalCubicProduct_partial_eq_qPochhammer] using h
  exact tendsto_nhds_unique heuler hcubic

 
theorem eulerPentagonalInfiniteProduct_eq_tsum_of_sq
    (q Q : ℂ) (hqnorm : ‖q‖ < 1) (hQnorm : ‖Q‖ < 1) (hq : q ≠ 0)
    (hQ : Q ^ 2 = q ^ 3) :
    eulerPentagonalInfiniteProduct q =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (3 * j + 1) / 2) := by
  rw [eulerPentagonalInfiniteProduct_eq_tprod_cubicProductFactor q hqnorm]
  exact eulerPentagonal_cubicProduct_eq_tsum q Q hQnorm hq hQ

 
theorem exists_eulerPentagonal_substitution_sqrt
    (q : ℂ) (hqnorm : ‖q‖ < 1) :
    ∃ Q : ℂ, ‖Q‖ < 1 ∧ Q ^ 2 = q ^ 3 := by
  rcases IsAlgClosed.exists_pow_nat_eq (q ^ 3) (n := 2) (by norm_num) with ⟨Q, hQ⟩
  refine ⟨Q, ?_, hQ⟩
  have hnorm : ‖Q‖ ^ 2 = ‖q‖ ^ 3 := by
    have := congrArg norm hQ
    simpa [norm_pow] using this
  have hq3lt : ‖q‖ ^ 3 < 1 :=
    pow_lt_one₀ (norm_nonneg q) hqnorm (by norm_num)
  have hQsq_lt : ‖Q‖ ^ 2 < 1 := by
    simpa [hnorm] using hq3lt
  have hQabs : |‖Q‖| < 1 := (sq_lt_one_iff_abs_lt_one ‖Q‖).mp hQsq_lt
  simpa [abs_of_nonneg (norm_nonneg Q)] using hQabs

 
theorem eulerPentagonalInfiniteProduct_eq_tsum
    (q : ℂ) (hqnorm : ‖q‖ < 1) (hq : q ≠ 0) :
    eulerPentagonalInfiniteProduct q =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (3 * j + 1) / 2) := by
  rcases exists_eulerPentagonal_substitution_sqrt q hqnorm with ⟨Q, hQnorm, hQ⟩
  exact eulerPentagonalInfiniteProduct_eq_tsum_of_sq q Q hqnorm hQnorm hq hQ

 
theorem eulerPentagonalInfiniteProduct_eq_tsum' (q : ℂ) (hqnorm : ‖q‖ < 1) :
    eulerPentagonalInfiniteProduct q =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (3 * j + 1) / 2) := by
  by_cases hq : q = 0
  · subst hq
    
    have hL : eulerPentagonalInfiniteProduct (0 : ℂ) = 1 := by
      unfold eulerPentagonalInfiniteProduct
      rw [show (fun n : ℕ => eulerPentagonalProductFactor (0 : ℂ) n) = (fun _ : ℕ => 1) by
        funext n
        simp [eulerPentagonalProductFactor, zero_pow (Nat.succ_ne_zero n)]]
      exact tprod_one
    rw [hL]
    
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      
      have h_idx_ne : j * (3 * j + 1) / 2 ≠ 0 := by
        have h_even : (2 : Int) ∣ j * (3 * j + 1) := by
          have hsucc : (2 : Int) ∣ j * (j + 1) := int_two_dvd_mul_succ_qs12 j
          have : j * (3 * j + 1) = j * (j + 1) + 2 * j * j := by ring
          rw [this]
          exact dvd_add hsucc ⟨j * j, by ring⟩
        have h_mul_ne : j * (3 * j + 1) ≠ 0 := by
          intro h_mul_zero
          have h_factor : j = 0 ∨ 3 * j + 1 = 0 := mul_eq_zero.mp h_mul_zero
          rcases h_factor with h_j | h_3j
          · exact hj h_j
          · omega
        intro h_div_zero
        have : (2 : Int) * (j * (3 * j + 1) / 2) = j * (3 * j + 1) := by
          have h_mul_eq : (j * (3 * j + 1) / 2) * 2 = j * (3 * j + 1) :=
            Int.ediv_mul_cancel h_even
          linarith
        rw [h_div_zero, mul_zero] at this
        exact h_mul_ne this.symm
      rw [zero_zpow _ h_idx_ne]
      ring
  · exact eulerPentagonalInfiniteProduct_eq_tsum q hqnorm hq

 
def pentagonalIndex (j : Int) : Nat :=
  Int.toNat (j * (3 * j + 1) / 2)

 
end Field

 






section QuintupleAssembly

open scoped Topology
open Filter

 


end QuintupleAssembly

 

end Ch04
end PartI
end QseriesFormalization
end

/- QseriesFormalization.Chapter04_T43 -/
section
namespace QseriesFormalization
namespace PartI
namespace Ch04

section Theorem43

open scoped Topology
open Filter

 
noncomputable def jacobiSeriesT (Q : ℂ) (n : ℤ) : ℂ → ℂ :=
  fun z => z ^ n * Q ^ (n ^ 2)

 
noncomputable def jacobiSeriesT' (Q : ℂ) (n : ℤ) : ℂ → ℂ :=
  fun z => (n : ℂ) * z ^ (n - 1) * Q ^ (n ^ 2)

 
theorem hasDerivAt_jacobiSeriesT (Q : ℂ) (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (jacobiSeriesT Q n) (jacobiSeriesT' Q n z) z := by
  simp only [jacobiSeriesT']
  have h := (hasDerivAt_zpow n z (Or.inl hz)).mul_const (Q ^ (n ^ 2))
  convert h using 1 <;> rfl

 








 

theorem summable_jacobiSeriesT'_boundNat (Q : ℂ) (hQ : ‖Q‖ < 1) (R : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * R ^ (n + 1) * ‖Q‖ ^ (n * n)) := by
  have hQnn : 0 ≤ ‖Q‖ := norm_nonneg _
  by_cases hRzero : R = 0
  · refine summable_zero.congr ?_
    intro n
    simp [hRzero, pow_succ, mul_zero, zero_mul]
  
  have habsR : 0 < |R| := abs_pos.mpr hRzero
  have hQ_pow_tendsto : Tendsto (fun n : ℕ => ‖Q‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hQnn hQ
  have hε_pos : 0 < 1 / (2 * |R|) := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hQ_pow_tendsto (1 / (2 * |R|)) hε_pos
  have hN' : ∀ n ≥ N, ‖Q‖ ^ n ≤ 1 / (2 * |R|) := by
    intro n hn
    have hball := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hQnn n)] at hball
    exact hball.le
  
  set g : ℕ → ℝ := fun n => (n : ℝ) * |R| * (1 / 2 : ℝ) ^ n
  have hg_summable : Summable g := by
    have base : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (r := (1 / 2 : ℝ)) (by rw [Real.norm_eq_abs]; norm_num)
    have base' : Summable (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) := by
      simpa using base
    have := base'.mul_right |R|
    refine this.congr fun n => ?_
    simp [g]; ring
  refine hg_summable.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  
  rw [Real.norm_eq_abs]
  have habs_n : |((n : ℝ))| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have habs_pow : |R ^ (n + 1)| = |R| ^ (n + 1) := abs_pow R (n + 1)
  have habs_Q : |‖Q‖ ^ (n * n)| = ‖Q‖ ^ (n * n) :=
    abs_of_nonneg (pow_nonneg hQnn (n * n))
  have habs_f : |(n : ℝ) * R ^ (n + 1) * ‖Q‖ ^ (n * n)| =
      (n : ℝ) * |R| ^ (n + 1) * ‖Q‖ ^ (n * n) := by
    rw [abs_mul, abs_mul, habs_n, habs_pow, habs_Q]
  rw [habs_f]
  
  have hQ_pow_le : ‖Q‖ ^ (n * n) ≤ (‖Q‖ ^ N) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hQnn hQ.le (Nat.mul_le_mul_right n hn)
  
  have hRQ_le_half : |R| * ‖Q‖ ^ N ≤ 1 / 2 := by
    calc |R| * ‖Q‖ ^ N
        ≤ |R| * (1 / (2 * |R|)) := by
          exact mul_le_mul_of_nonneg_left (hN' N le_rfl) habsR.le
      _ = 1 / 2 := by field_simp
  
  have hpow_RQ_le : (|R| * ‖Q‖ ^ N) ^ n ≤ (1 / 2 : ℝ) ^ n := by
    apply pow_le_pow_left₀ (by positivity) hRQ_le_half n
  
  calc (n : ℝ) * |R| ^ (n + 1) * ‖Q‖ ^ (n * n)
      ≤ (n : ℝ) * |R| ^ (n + 1) * (‖Q‖ ^ N) ^ n := by
        apply mul_le_mul_of_nonneg_left hQ_pow_le
        exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg habsR.le _)
    _ = (n : ℝ) * |R| * (|R| * ‖Q‖ ^ N) ^ n := by
        rw [pow_succ, mul_pow]; ring
    _ ≤ (n : ℝ) * |R| * (1 / 2 : ℝ) ^ n := by
        apply mul_le_mul_of_nonneg_left hpow_RQ_le
        exact mul_nonneg (Nat.cast_nonneg n) habsR.le
    _ = g n := by simp [g]

 
theorem summable_jacobiSeriesT'_boundInt (Q : ℂ) (hQ : ‖Q‖ < 1) (R : ℝ) :
    Summable (fun n : ℤ =>
      (n.natAbs : ℝ) * R ^ (n.natAbs + 1) * ‖Q‖ ^ (n.natAbs * n.natAbs)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine (summable_jacobiSeriesT'_boundNat Q hQ R).congr fun n => ?_
    simp
  · refine (summable_jacobiSeriesT'_boundNat Q hQ R).congr fun n => ?_
    simp [Int.natAbs_neg]

 

private lemma norm_zpow_le_pow_natAbs_qs13 {y : ℂ} (hy : y ≠ 0) {R : ℝ}
    (hR1 : ‖y‖ ≤ R) (hR2 : ‖y‖⁻¹ ≤ R) (k : ℤ) :
    ‖y‖ ^ k ≤ R ^ k.natAbs := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hk : 0 ≤ k
  · have hcast : ((k.natAbs : ℕ) : ℤ) = k := Int.natAbs_of_nonneg hk
    have hrw : ‖y‖ ^ k = ‖y‖ ^ k.natAbs := by
      conv_lhs => rw [← hcast]
      rw [zpow_natCast]
    rw [hrw]
    exact pow_le_pow_left₀ (norm_nonneg _) hR1 k.natAbs
  · push_neg at hk
    have hnk_nonneg : 0 ≤ -k := by linarith
    have h_natAbs_eq : (-k).natAbs = k.natAbs := Int.natAbs_neg k
    have hcast : (((-k).natAbs : ℕ) : ℤ) = -k := Int.natAbs_of_nonneg hnk_nonneg
    have hk_eq : k = -((k.natAbs : ℕ) : ℤ) := by
      rw [← h_natAbs_eq, hcast]; ring
    have hrw : ‖y‖ ^ k = (‖y‖⁻¹) ^ k.natAbs := by
      conv_lhs => rw [hk_eq]
      rw [zpow_neg, zpow_natCast, ← inv_pow]
    rw [hrw]
    exact pow_le_pow_left₀ (by positivity) hR2 k.natAbs

 
theorem norm_jacobiSeriesT'_le (Q : ℂ) (n : ℤ) {y : ℂ} {R : ℝ}
    (hy_ne : y ≠ 0) (hyR : ‖y‖ ≤ R) (hyR' : ‖y‖⁻¹ ≤ R) :
    ‖jacobiSeriesT' Q n y‖ ≤
      (n.natAbs : ℝ) * R ^ (n.natAbs + 1) * ‖Q‖ ^ (n.natAbs * n.natAbs) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hR_pos : 0 < R := lt_of_lt_of_le hy_pos hyR
  
  have hR_ge_one : 1 ≤ R := by
    have hprod : ‖y‖ * ‖y‖⁻¹ ≤ R * R := mul_le_mul hyR hyR' (by positivity) hR_pos.le
    rw [mul_inv_cancel₀ hy_pos.ne'] at hprod
    nlinarith [hR_pos]
  
  simp only [jacobiSeriesT', norm_mul]
  
  have hn_norm : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  rw [hn_norm]
  
  have h_y : ‖y ^ (n - 1)‖ ≤ R ^ (n.natAbs + 1) := by
    rw [norm_zpow]
    have hb := norm_zpow_le_pow_natAbs_qs13 hy_ne hyR hyR' (n - 1)
    
    have hle : (n - 1).natAbs ≤ n.natAbs + 1 := by omega
    calc ‖y‖ ^ (n - 1) ≤ R ^ (n - 1).natAbs := hb
      _ ≤ R ^ (n.natAbs + 1) :=
        pow_le_pow_right₀ hR_ge_one hle
  
  have h_Q : ‖Q ^ (n ^ 2)‖ = ‖Q‖ ^ (n.natAbs * n.natAbs) := by
    have hsq_nonneg : (0 : ℤ) ≤ n ^ 2 := sq_nonneg n
    have hnatAbs_eq : (n ^ 2).natAbs = n.natAbs * n.natAbs := by
      rw [sq, Int.natAbs_mul]
    have hsq_eq : ((n.natAbs * n.natAbs : ℕ) : ℤ) = n ^ 2 := by
      rw [← hnatAbs_eq, Int.natAbs_of_nonneg hsq_nonneg]
    rw [show (n^2 : ℤ) = ((n.natAbs * n.natAbs : ℕ) : ℤ) from hsq_eq.symm,
        zpow_natCast, norm_pow]
  rw [h_Q]
  
  have h_nonneg : 0 ≤ (n.natAbs : ℝ) * ‖Q‖ ^ (n.natAbs * n.natAbs) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _)
  have h_yQ_bound :
      (n.natAbs : ℝ) * ‖y ^ (n - 1)‖ * ‖Q‖ ^ (n.natAbs * n.natAbs) ≤
      (n.natAbs : ℝ) * R ^ (n.natAbs + 1) * ‖Q‖ ^ (n.natAbs * n.natAbs) := by
    have hn_nonneg : 0 ≤ (n.natAbs : ℝ) := Nat.cast_nonneg _
    have hQ_nonneg : 0 ≤ ‖Q‖ ^ (n.natAbs * n.natAbs) := pow_nonneg (norm_nonneg _) _
    nlinarith [h_y, norm_nonneg (y ^ (n - 1))]
  
  
  convert h_yQ_bound using 1

 





 

theorem hasDerivAt_jacobiInfiniteSeries (Q : ℂ) (hQ : ‖Q‖ < 1) {y : ℂ} (hy : y ≠ 0) :
    HasDerivAt (fun z => Ch02.jacobiInfiniteSeries Q z)
      (∑' n : ℤ, jacobiSeriesT' Q n y) y := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  
  set r : ℝ := ‖y‖ / 2 with hr_def
  have hr_pos : 0 < r := half_pos hy_pos
  
  set R : ℝ := max (3 * ‖y‖ / 2) (2 / ‖y‖) with hR_def
  have hR_le_norm : 3 * ‖y‖ / 2 ≤ R := le_max_left _ _
  have hR_le_inv : 2 / ‖y‖ ≤ R := le_max_right _ _
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : (0 : ℝ) < 3 * ‖y‖ / 2) hR_le_norm
  
  let t : Set ℂ := Metric.ball y r
  have ht_open : IsOpen t := Metric.isOpen_ball
  have ht_y : y ∈ t := Metric.mem_ball_self hr_pos
  have ht_preconn : IsPreconnected t := (convex_ball y r).isPreconnected
  
  have h_ball_norm : ∀ z ∈ t, ‖z‖ ≤ 3 * ‖y‖ / 2 ∧ ‖y‖ / 2 ≤ ‖z‖ := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h_upper : ‖z‖ ≤ ‖y‖ + r := by
      have := norm_le_norm_add_norm_sub' y z
      have h' : ‖z - y‖ = ‖y - z‖ := norm_sub_rev z y
      have h1 : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by
        have := norm_sub_norm_le z y
        linarith
      linarith [hz.le]
    have h_lower : ‖y‖ - r ≤ ‖z‖ := by
      have h1 : ‖y‖ - ‖z‖ ≤ ‖y - z‖ := norm_sub_norm_le y z
      have h' : ‖y - z‖ = ‖z - y‖ := norm_sub_rev y z
      rw [h'] at h1
      linarith [hz.le]
    refine ⟨?_, ?_⟩
    · simp only [hr_def] at h_upper; linarith
    · simp only [hr_def] at h_lower; linarith
  
  have h_ball_ne : ∀ z ∈ t, z ≠ 0 := by
    intro z hz hz_zero
    have hzn := (h_ball_norm z hz).2
    rw [hz_zero, norm_zero] at hzn
    linarith
  have h_ball_inv : ∀ z ∈ t, ‖z‖⁻¹ ≤ R := by
    intro z hz
    have h_lower := (h_ball_norm z hz).2
    have h_z_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos hy_pos) h_lower
    have : ‖z‖⁻¹ ≤ (‖y‖ / 2)⁻¹ := by
      exact inv_anti₀ (half_pos hy_pos) h_lower
    have heq : (‖y‖ / 2)⁻¹ = 2 / ‖y‖ := by
      rw [inv_div]
    rw [heq] at this
    linarith [hR_le_inv]
  have h_ball_le_R : ∀ z ∈ t, ‖z‖ ≤ R := by
    intro z hz
    have h_upper := (h_ball_norm z hz).1
    linarith [hR_le_norm]
  
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun n : ℤ =>
      (n.natAbs : ℝ) * R ^ (n.natAbs + 1) * ‖Q‖ ^ (n.natAbs * n.natAbs))
    (g := fun n => jacobiSeriesT Q n)
    (g' := fun n => jacobiSeriesT' Q n)
    (summable_jacobiSeriesT'_boundInt Q hQ R)
    ht_open ht_preconn ?_ ?_ ht_y ?_ ht_y
  · 
    intro n z hz
    exact hasDerivAt_jacobiSeriesT Q n (h_ball_ne z hz)
  · 
    intro n z hz
    exact norm_jacobiSeriesT'_le Q n (h_ball_ne z hz)
      (h_ball_le_R z hz) (h_ball_inv z hz)
  · 
    have := Ch02.summable_jacobiInfiniteSeries_terms Q y hQ
    exact this.congr (fun n => rfl)

 












 
theorem hasDerivAt_oneAddInvMul_negQ {Q : ℂ} (hQ_ne : Q ≠ 0) :
    HasDerivAt (fun z : ℂ => 1 + z⁻¹ * Q) (-Q⁻¹) (-Q) := by
  have hnegQ_ne : (-Q : ℂ) ≠ 0 := neg_ne_zero.mpr hQ_ne
  
  have h1 : HasDerivAt (fun z : ℂ => z⁻¹) (-((-Q : ℂ) ^ 2)⁻¹) (-Q) := hasDerivAt_inv hnegQ_ne
  
  have h2 : HasDerivAt (fun z : ℂ => z⁻¹ * Q) (-((-Q : ℂ) ^ 2)⁻¹ * Q) (-Q) := h1.mul_const Q
  
  have h3 : HasDerivAt (fun z : ℂ => 1 + z⁻¹ * Q) (-((-Q : ℂ) ^ 2)⁻¹ * Q) (-Q) :=
    h2.const_add 1
  
  have hval : -((-Q : ℂ) ^ 2)⁻¹ * Q = -Q⁻¹ := by
    have hsq : (-Q : ℂ) ^ 2 = Q ^ 2 := by ring
    rw [hsq]; field_simp
  rw [← hval]
  exact h3

 




theorem hasDerivAt_mul_of_left_vanish {g R : ℂ → ℂ} {g' x : ℂ}
    (hg : HasDerivAt g g' x) (hg0 : g x = 0) (hR : ContinuousAt R x) :
    HasDerivAt (fun z => g z * R z) (g' * R x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h_slope_g : Tendsto (fun y => (y - x)⁻¹ • (g y - g x)) (𝓝[≠] x) (𝓝 g') := by
    rw [hasDerivAt_iff_tendsto_slope] at hg
    exact hg
  have h_slope_g' : Tendsto (fun y => (y - x)⁻¹ • g y) (𝓝[≠] x) (𝓝 g') := by
    refine h_slope_g.congr' ?_
    filter_upwards with y
    rw [hg0]; simp
  have hR_lim : Tendsto R (𝓝[≠] x) (𝓝 (R x)) :=
    (hR.tendsto).mono_left nhdsWithin_le_nhds
  
  have h_mul : Tendsto (fun y => (y - x)⁻¹ • (g y * R y - g x * R x))
      (𝓝[≠] x) (𝓝 (g' * R x)) := by
    refine (h_slope_g'.mul hR_lim).congr' ?_
    filter_upwards with y
    rw [hg0]; simp; ring
  exact h_mul

 






 

private theorem summable_norm_jacobiProduct_odd_tail_shifted_qs13
    (Q c : ℂ) (hQ : ‖Q‖ < 1) :
    Summable fun n : ℕ => ‖c * Q ^ (2 * (n + 2) - 1)‖ := by
  
  have h_geom : Summable fun n : ℕ => ‖c‖ * ‖Q‖ ^ (2 * n + 3) := by
    have hQnn : 0 ≤ ‖Q‖ := norm_nonneg _
    have h_base : Summable fun n : ℕ => ‖Q‖ ^ n :=
      summable_geometric_of_lt_one hQnn hQ
    
    have h_sq : Summable fun n : ℕ => (‖Q‖ ^ 2) ^ n := by
      refine summable_geometric_of_lt_one (by positivity) ?_
      calc ‖Q‖ ^ 2 = ‖Q‖ * ‖Q‖ := by ring
        _ < 1 * 1 := mul_lt_mul' hQ.le hQ hQnn one_pos
        _ = 1 := one_mul 1
    have h_scaled : Summable fun n : ℕ => ‖Q‖ ^ 3 * (‖Q‖ ^ 2) ^ n :=
      h_sq.mul_left _
    have h_pow_eq : ∀ n : ℕ, ‖Q‖ ^ (2 * n + 3) = ‖Q‖ ^ 3 * (‖Q‖ ^ 2) ^ n := by
      intro n
      rw [show 2 * n + 3 = 3 + 2 * n from by ring, pow_add, pow_mul]
    refine (h_scaled.mul_left ‖c‖).congr fun n => ?_
    rw [h_pow_eq n]
  refine h_geom.congr fun n => ?_
  rw [norm_mul, norm_pow]
  have h_exp : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
  rw [h_exp]

 
theorem multipliable_jacobiProductOddFactor_shifted
    (Q c : ℂ) (hQ : ‖Q‖ < 1) :
    Multipliable fun n : ℕ => 1 + c * Q ^ (2 * (n + 2) - 1) :=
  multipliable_one_add_of_summable
    (summable_norm_jacobiProduct_odd_tail_shifted_qs13 Q c hQ)

 
private theorem jacobiProductOddFactor_zinv_zero_qs13 (Q z : ℂ) :
    Ch02.jacobiProductOddFactor Q z⁻¹ 0 = 1 + z⁻¹ * Q := by
  simp [Ch02.jacobiProductOddFactor]

 
private theorem jacobiProductOddFactor_zinv_succ_qs13 (Q z : ℂ) (k : ℕ) :
    Ch02.jacobiProductOddFactor Q z⁻¹ (k + 1) = 1 + z⁻¹ * Q ^ (2 * (k + 2) - 1) := by
  simp [Ch02.jacobiProductOddFactor]

 
theorem multipliable_jacobiProductOddFactor_zinv_shifted
    (Q z : ℂ) (hQ : ‖Q‖ < 1) :
    Multipliable fun k : ℕ => Ch02.jacobiProductOddFactor Q z⁻¹ (k + 1) := by
  have h := multipliable_jacobiProductOddFactor_shifted Q z⁻¹ hQ
  refine h.congr fun k => ?_
  exact (jacobiProductOddFactor_zinv_succ_qs13 Q z k).symm

 
theorem tprod_jacobiProductOddFactor_zinv_split (Q z : ℂ) (hQ : ‖Q‖ < 1) :
    (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z⁻¹ k) =
      (1 + z⁻¹ * Q) *
        (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z⁻¹ (k + 1)) := by
  have h := tprod_eq_zero_mul'
    (multipliable_jacobiProductOddFactor_zinv_shifted Q z hQ)
  rw [jacobiProductOddFactor_zinv_zero_qs13] at h
  exact h

 
theorem jacobiInfiniteProduct_eq_triple_tprod (Q z : ℂ) (hQ : ‖Q‖ < 1) :
    Ch02.jacobiInfiniteProduct Q z =
      (∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) *
      (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z k) *
      (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z⁻¹ k) := by
  have h_even := Ch02.multipliable_jacobiProductEvenFactor Q hQ
  have h_z := Ch02.multipliable_jacobiProductOddFactor Q z hQ
  have h_zinv := Ch02.multipliable_jacobiProductOddFactor Q z⁻¹ hQ
  have hP_triple : HasProd
      (fun k : ℕ => Ch02.jacobiProductEvenFactor Q k *
                    Ch02.jacobiProductOddFactor Q z k *
                    Ch02.jacobiProductOddFactor Q z⁻¹ k)
      ((∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) *
       (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z k) *
       (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z⁻¹ k)) :=
    (h_even.hasProd.mul h_z.hasProd).mul h_zinv.hasProd
  rw [Ch02.jacobiInfiniteProduct_eq_tprod_natFactor]
  exact hP_triple.tprod_eq

 
theorem jacobiInfiniteProduct_factor_at_zeroOdd (Q z : ℂ) (hQ : ‖Q‖ < 1) :
    Ch02.jacobiInfiniteProduct Q z = (1 + z⁻¹ * Q) *
      ((∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) *
       (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z k) *
       (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z⁻¹ (k + 1))) := by
  rw [jacobiInfiniteProduct_eq_triple_tprod Q z hQ,
      tprod_jacobiProductOddFactor_zinv_split Q z hQ]
  ring

 

 
private theorem jacobiProductOddFactor_negQ_eq_even_qs13 (Q : ℂ) (k : ℕ) :
    Ch02.jacobiProductOddFactor Q (-Q) k = Ch02.jacobiProductEvenFactor Q k := by
  show 1 + -Q * Q ^ (2 * (k + 1) - 1) = 1 - Q ^ (2 * (k + 1))
  have hexp : 2 * (k + 1) = (2 * (k + 1) - 1) + 1 := by omega
  rw [show Q ^ (2 * (k + 1)) = Q ^ (2 * (k + 1) - 1) * Q by rw [← pow_succ, ← hexp]]
  ring

 
private theorem jacobiProductOddFactor_invNegQ_succ_eq_even_qs13
    (Q : ℂ) (hQ : Q ≠ 0) (k : ℕ) :
    Ch02.jacobiProductOddFactor Q (-Q)⁻¹ (k + 1) = Ch02.jacobiProductEvenFactor Q k := by
  simp only [Ch02.jacobiProductOddFactor, Ch02.jacobiProductEvenFactor]
  
  have hinv : (-Q : ℂ)⁻¹ = -Q⁻¹ := by
    rw [neg_inv]
  rw [hinv]
  
  have hexp : 2 * (k + 1 + 1) - 1 = 2 * (k + 1) + 1 := by omega
  rw [hexp, pow_add, pow_one]
  have hQ_pow : Q⁻¹ * (Q ^ (2 * (k + 1)) * Q) = Q ^ (2 * (k + 1)) := by
    field_simp
  linear_combination -hQ_pow

 
theorem tprod_jacobiProductOddFactor_negQ
    (Q : ℂ) :
    (∏' k : ℕ, Ch02.jacobiProductOddFactor Q (-Q) k) =
      ∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k := by
  refine tprod_congr fun k => ?_
  exact jacobiProductOddFactor_negQ_eq_even_qs13 Q k

 
theorem tprod_jacobiProductOddFactor_invNegQ_shifted
    (Q : ℂ) (hQ : Q ≠ 0) :
    (∏' k : ℕ, Ch02.jacobiProductOddFactor Q (-Q)⁻¹ (k + 1)) =
      ∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k := by
  refine tprod_congr fun k => ?_
  exact jacobiProductOddFactor_invNegQ_succ_eq_even_qs13 Q hQ k

 
theorem jacobiProductMod_at_negQ (Q : ℂ) (hQ : Q ≠ 0) :
    ((∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) *
     (∏' k : ℕ, Ch02.jacobiProductOddFactor Q (-Q) k) *
     (∏' k : ℕ, Ch02.jacobiProductOddFactor Q (-Q)⁻¹ (k + 1))) =
      (∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) ^ 3 := by
  rw [tprod_jacobiProductOddFactor_negQ Q,
      tprod_jacobiProductOddFactor_invNegQ_shifted Q hQ]
  ring

 





 
theorem jacobiSeriesT'_at_negQ (Q : ℂ) (hQ : Q ≠ 0) (n : ℤ) :
    jacobiSeriesT' Q n (-Q) =
      (n : ℂ) * (-1) ^ (n - 1) * Q ^ (n ^ 2 + n - 1) := by
  simp only [jacobiSeriesT']
  have h1 : (-Q : ℂ) ^ (n - 1) = (-1) ^ (n - 1) * Q ^ (n - 1) := by
    rw [show (-Q : ℂ) = (-1 : ℂ) * Q from by ring]
    rw [mul_zpow]
  have hQ_mul : Q ^ (n - 1) * Q ^ (n ^ 2) = Q ^ (n ^ 2 + n - 1) := by
    rw [← zpow_add₀ hQ]
    congr 1; ring
  rw [h1]
  rw [show (n : ℂ) * ((-1) ^ (n - 1) * Q ^ (n - 1)) * Q ^ (n ^ 2) =
          (n : ℂ) * (-1) ^ (n - 1) * (Q ^ (n - 1) * Q ^ (n ^ 2)) from by ring]
  rw [hQ_mul]

 
theorem jacobiSeriesT'_pair_at_negQ (Q : ℂ) (hQ : Q ≠ 0) (n : ℕ) :
    jacobiSeriesT' Q n (-Q) + jacobiSeriesT' Q (-(1 + (n : ℤ))) (-Q) =
      -Q⁻¹ * ((-1) ^ n * (2 * (n : ℂ) + 1) * Q ^ ((n : ℕ) * (n + 1))) := by
  
  
  
  
  
  rw [jacobiSeriesT'_at_negQ Q hQ n,
      jacobiSeriesT'_at_negQ Q hQ (-(1 + n))]
  
  have h_n_exp : ((n : ℤ) ^ 2 + (n : ℤ) - 1 : ℤ) = ((n * (n + 1) : ℕ) : ℤ) - 1 := by
    push_cast; ring
  have h_neg1n : (-1 : ℂ) ^ ((n : ℤ) - 1) = -((-1) ^ n : ℂ) := by
    have : ((n : ℤ) - 1 : ℤ) = (n : ℤ) + (-1 : ℤ) := by ring
    rw [this, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg, zpow_one]
    have hn_nat : ((-1 : ℂ)) ^ ((n : ℤ)) = (-1 : ℂ) ^ n := by
      rw [zpow_natCast]
    rw [hn_nat]; ring
  
  
  have h_neg_n_exp : ((-(1 + (n : ℤ))) ^ 2 + (-(1 + (n : ℤ))) - 1 : ℤ) =
      ((n * (n + 1) : ℕ) : ℤ) - 1 := by
    push_cast; ring
  
  have h_neg1_paired : (-1 : ℂ) ^ (-(1 + (n : ℤ)) - 1) = ((-1) ^ n : ℂ) := by
    have : (-(1 + (n : ℤ)) - 1 : ℤ) = -((n : ℤ) + 2) := by ring
    rw [this, zpow_neg]
    have heq : (-1 : ℂ) ^ ((n : ℤ) + 2) = (-1 : ℂ) ^ n := by
      have : ((n : ℤ) + 2 : ℤ) = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_natCast]
      rw [show (n + 2 : ℕ) = n + 1 + 1 from rfl, pow_succ, pow_succ]
      ring
    rw [heq]
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow]; simp
    · rw [ho.neg_one_pow]; simp
  
  have h_neg_n_cast : ((-(1 + (n : ℤ)) : ℤ) : ℂ) = -(1 + (n : ℂ)) := by push_cast; ring
  rw [h_n_exp, h_neg_n_exp, h_neg1n, h_neg1_paired, h_neg_n_cast]
  
  have h_Q_split : Q ^ (((n * (n + 1) : ℕ) : ℤ) - 1) = Q ^ ((n * (n + 1) : ℕ)) * Q⁻¹ := by
    rw [zpow_sub₀ hQ, zpow_one, zpow_natCast, div_eq_mul_inv]
  rw [h_Q_split]
  push_cast
  ring

 
theorem summable_jacobiSeriesT'_at (Q : ℂ) (hQ : ‖Q‖ < 1) {y : ℂ} (hy : y ≠ 0) :
    Summable fun n : ℤ => jacobiSeriesT' Q n y := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set R : ℝ := max ‖y‖ ‖y‖⁻¹ + 1 with hR_def
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ max ‖y‖ ‖y‖⁻¹ := le_max_iff.mpr (Or.inl hy_pos.le)
    linarith
  have hyR : ‖y‖ ≤ R := by
    have h1 : ‖y‖ ≤ max ‖y‖ ‖y‖⁻¹ := le_max_left _ _
    linarith
  have hyR' : ‖y‖⁻¹ ≤ R := by
    have h1 : ‖y‖⁻¹ ≤ max ‖y‖ ‖y‖⁻¹ := le_max_right _ _
    linarith
  refine (summable_jacobiSeriesT'_boundInt Q hQ R).of_norm_bounded ?_
  intro n
  exact norm_jacobiSeriesT'_le Q n hy hyR hyR'

 
theorem summable_jacobiSeriesT'_negQ_nat (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ_ne : Q ≠ 0) :
    Summable fun n : ℕ => jacobiSeriesT' Q n (-Q) := by
  have hnegQ_ne : (-Q : ℂ) ≠ 0 := neg_ne_zero.mpr hQ_ne
  have h := summable_jacobiSeriesT'_at Q hQ hnegQ_ne
  rw [summable_int_iff_summable_nat_and_neg] at h
  exact h.1

 
theorem summable_jacobiSeriesT'_negQ_neg (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ_ne : Q ≠ 0) :
    Summable fun n : ℕ => jacobiSeriesT' Q (-((n : ℤ) + 1)) (-Q) := by
  have hnegQ_ne : (-Q : ℂ) ≠ 0 := neg_ne_zero.mpr hQ_ne
  have h := summable_jacobiSeriesT'_at Q hQ hnegQ_ne
  
  
  have h_comp : Summable fun n : ℕ => jacobiSeriesT' Q (Int.negSucc n) (-Q) :=
    h.comp_injective (i := Int.negSucc) (@Int.negSucc.inj)
  refine h_comp.congr fun n => ?_
  rfl

 
theorem tsum_jacobiSeriesT'_negQ_paired (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ_ne : Q ≠ 0) :
    (∑' n : ℤ, jacobiSeriesT' Q n (-Q)) =
      ∑' n : ℕ, (jacobiSeriesT' Q n (-Q) + jacobiSeriesT' Q (-((n : ℤ) + 1)) (-Q)) := by
  have h_nat := summable_jacobiSeriesT'_negQ_nat Q hQ hQ_ne
  have h_neg := summable_jacobiSeriesT'_negQ_neg Q hQ hQ_ne
  have hs_nat : HasSum (fun n : ℕ => jacobiSeriesT' Q n (-Q))
      (∑' n : ℕ, jacobiSeriesT' Q n (-Q)) := h_nat.hasSum
  have hs_neg : HasSum (fun n : ℕ => jacobiSeriesT' Q (-((n : ℤ) + 1)) (-Q))
      (∑' n : ℕ, jacobiSeriesT' Q (-((n : ℤ) + 1)) (-Q)) := h_neg.hasSum
  have hs_int : HasSum (fun n : ℤ => jacobiSeriesT' Q n (-Q))
      ((∑' n : ℕ, jacobiSeriesT' Q n (-Q)) +
       ∑' n : ℕ, jacobiSeriesT' Q (-((n : ℤ) + 1)) (-Q)) :=
    HasSum.of_nat_of_neg_add_one hs_nat hs_neg
  rw [hs_int.tsum_eq, ← h_nat.tsum_add h_neg]

 
theorem tsum_jacobiSeriesT'_negQ_closed (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ_ne : Q ≠ 0) :
    (∑' n : ℤ, jacobiSeriesT' Q n (-Q)) =
      -Q⁻¹ * ∑' n : ℕ,
        ((-1) ^ n * (2 * (n : ℂ) + 1) * Q ^ (n * (n + 1))) := by
  rw [tsum_jacobiSeriesT'_negQ_paired Q hQ hQ_ne]
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h := jacobiSeriesT'_pair_at_negQ Q hQ_ne n
  rw [show (-((n : ℤ) + 1) : ℤ) = -(1 + (n : ℤ)) from by ring]
  exact h

 

 
theorem hasDerivAt_jacobiInfiniteProduct (Q : ℂ) (hQ : ‖Q‖ < 1) {y : ℂ} (hy : y ≠ 0) :
    HasDerivAt (fun z => Ch02.jacobiInfiniteProduct Q z)
      (∑' n : ℤ, jacobiSeriesT' Q n y) y := by
  have h_series := hasDerivAt_jacobiInfiniteSeries Q hQ hy
  refine h_series.congr_of_eventuallyEq ?_
  have h_mem : y ∈ ({0} : Set ℂ)ᶜ := hy
  have h_open : IsOpen (({0} : Set ℂ)ᶜ) := isOpen_compl_singleton
  filter_upwards [h_open.mem_nhds h_mem] with z hz
  have hz_ne : z ≠ 0 := hz
  exact Ch02.jacobiTripleProduct Q z hQ hz_ne

 



 
theorem continuousAt_jacobiProductOddFactor_z_tprod (Q : ℂ) (hQ : ‖Q‖ < 1) :
    ContinuousAt (fun z : ℂ => ∏' k : ℕ, Ch02.jacobiProductOddFactor Q z k) (-Q) := by
  
  set K : Set ℂ := Metric.closedBall (-Q) 1
  have hK_compact : IsCompact K := isCompact_closedBall _ _
  have hK_mem : (-Q : ℂ) ∈ K := Metric.mem_closedBall_self zero_le_one
  
  set u : ℕ → ℝ := fun k => (‖Q‖ + 2) * ‖Q‖ ^ (2 * k + 1)
  have hQnn : 0 ≤ ‖Q‖ := norm_nonneg _
  have hu_summable : Summable u := by
    have h_sq : Summable fun k : ℕ => (‖Q‖ ^ 2) ^ k := by
      refine summable_geometric_of_lt_one (by positivity) ?_
      calc ‖Q‖ ^ 2 = ‖Q‖ * ‖Q‖ := by ring
        _ < 1 * 1 := mul_lt_mul' hQ.le hQ hQnn one_pos
        _ = 1 := one_mul 1
    have h_scaled : Summable fun k : ℕ => ‖Q‖ * (‖Q‖ ^ 2) ^ k := h_sq.mul_left _
    have h_pow_eq : ∀ k : ℕ, ‖Q‖ ^ (2 * k + 1) = ‖Q‖ * (‖Q‖ ^ 2) ^ k := by
      intro k; rw [show 2 * k + 1 = 1 + 2 * k from by ring, pow_add, pow_one, pow_mul]
    refine ((h_scaled.mul_left (‖Q‖ + 2)).congr fun k => ?_)
    simp only [u]
    rw [h_pow_eq k]
  
  have h_bound : ∀ᶠ k in atTop, ∀ z ∈ K, ‖z * Q ^ (2 * (k + 1) - 1)‖ ≤ u k := by
    refine Filter.eventually_atTop.mpr ⟨0, fun k _ z hz => ?_⟩
    have hz_norm : ‖z‖ ≤ ‖Q‖ + 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have h := norm_sub_norm_le z (-Q)
      have : ‖-Q‖ = ‖Q‖ := norm_neg Q
      linarith
    have h_exp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [norm_mul, norm_pow, h_exp]
    have hQ_pow : ‖Q‖ ^ (2 * k + 1) = ‖Q‖ ^ (2 * k + 1) := rfl
    calc ‖z‖ * ‖Q‖ ^ (2 * k + 1)
        ≤ (‖Q‖ + 1) * ‖Q‖ ^ (2 * k + 1) :=
          mul_le_mul_of_nonneg_right hz_norm (pow_nonneg hQnn _)
      _ ≤ (‖Q‖ + 2) * ‖Q‖ ^ (2 * k + 1) := by
          apply mul_le_mul_of_nonneg_right
          · linarith
          · exact pow_nonneg hQnn _
  
  have h_cts : ∀ k : ℕ, ContinuousOn (fun z : ℂ => z * Q ^ (2 * (k + 1) - 1)) K := by
    intro k
    fun_prop
  
  have h_uniform := Summable.hasProdUniformlyOn_nat_one_add (R := ℂ) hK_compact
    hu_summable h_bound h_cts
  
  have h_continuousOn : ContinuousOn
      (fun z => ∏' k : ℕ, (1 + z * Q ^ (2 * (k + 1) - 1))) K := by
    have h_uniformly := h_uniform.tendstoUniformlyOn
    refine h_uniformly.continuousOn (Filter.Frequently.of_forall fun s => ?_)
    exact continuousOn_finsetProd _ fun i _ => by fun_prop
  
  have hK_nhds : K ∈ 𝓝 (-Q : ℂ) := by
    apply Metric.closedBall_mem_nhds
    exact one_pos
  
  have h_continuousAt : ContinuousAt
      (fun z => ∏' k : ℕ, (1 + z * Q ^ (2 * (k + 1) - 1))) (-Q) :=
    h_continuousOn.continuousAt hK_nhds
  
  have h_eq : (fun z : ℂ => ∏' k : ℕ, Ch02.jacobiProductOddFactor Q z k) =
      fun z => ∏' k : ℕ, (1 + z * Q ^ (2 * (k + 1) - 1)) := by
    funext z
    refine tprod_congr fun k => ?_
    simp [Ch02.jacobiProductOddFactor]
  rw [h_eq]
  exact h_continuousAt

 
theorem continuousAt_jacobiProductOddFactor_zinv_shifted_tprod
    (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ_ne : Q ≠ 0) :
    ContinuousAt
      (fun z : ℂ => ∏' k : ℕ, Ch02.jacobiProductOddFactor Q z⁻¹ (k + 1)) (-Q) := by
  have hQnn : 0 ≤ ‖Q‖ := norm_nonneg _
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ_ne
  
  set r : ℝ := ‖Q‖ / 2 with hr_def
  have hr_pos : 0 < r := half_pos hQ_pos
  set K : Set ℂ := Metric.closedBall (-Q) r
  have hK_compact : IsCompact K := isCompact_closedBall _ _
  
  set u : ℕ → ℝ := fun k => 2 * ‖Q‖ ^ (2 * k + 2)
  have hu_summable : Summable u := by
    have h_sq : Summable fun k : ℕ => (‖Q‖ ^ 2) ^ k := by
      refine summable_geometric_of_lt_one (by positivity) ?_
      calc ‖Q‖ ^ 2 = ‖Q‖ * ‖Q‖ := by ring
        _ < 1 * 1 := mul_lt_mul' hQ.le hQ hQnn one_pos
        _ = 1 := one_mul 1
    have h_scaled : Summable fun k : ℕ => ‖Q‖ ^ 2 * (‖Q‖ ^ 2) ^ k := h_sq.mul_left _
    have h_pow_eq : ∀ k : ℕ, ‖Q‖ ^ (2 * k + 2) = ‖Q‖ ^ 2 * (‖Q‖ ^ 2) ^ k := by
      intro k; rw [show 2 * k + 2 = 2 + 2 * k from by ring, pow_add, pow_mul]
    refine ((h_scaled.mul_left 2).congr fun k => ?_)
    simp only [u]
    rw [h_pow_eq k]
  
  have hK_ne_zero : ∀ z ∈ K, z ≠ 0 := by
    intro z hz hz_zero
    rw [Metric.mem_closedBall, dist_eq_norm, hz_zero, zero_sub, neg_neg] at hz
    linarith
  have hK_inv_bound : ∀ z ∈ K, ‖z⁻¹‖ ≤ 2 / ‖Q‖ := by
    intro z hz
    have hz_ne := hK_ne_zero z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h_lower : ‖Q‖ / 2 ≤ ‖z‖ := by
      have h := norm_sub_norm_le (-Q) z
      have h' : ‖-Q‖ = ‖Q‖ := norm_neg Q
      have hsub : ‖-Q - z‖ = ‖z - (-Q)‖ := norm_sub_rev (-Q) z
      rw [hsub] at h
      rw [h'] at h
      linarith
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos hQ_pos) h_lower
    rw [norm_inv]
    rw [show (2 : ℝ) / ‖Q‖ = (‖Q‖ / 2)⁻¹ from by rw [inv_div]]
    exact inv_anti₀ (half_pos hQ_pos) h_lower
  
  have h_bound : ∀ᶠ k in atTop, ∀ z ∈ K,
      ‖z⁻¹ * Q ^ (2 * (k + 2) - 1)‖ ≤ u k := by
    refine Filter.eventually_atTop.mpr ⟨0, fun k _ z hz => ?_⟩
    have hz_inv_bound : ‖z⁻¹‖ ≤ 2 / ‖Q‖ := hK_inv_bound z hz
    have h_exp : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
    rw [norm_mul, norm_pow, h_exp]
    calc ‖z⁻¹‖ * ‖Q‖ ^ (2 * k + 3)
        ≤ (2 / ‖Q‖) * ‖Q‖ ^ (2 * k + 3) :=
          mul_le_mul_of_nonneg_right hz_inv_bound (pow_nonneg hQnn _)
      _ = 2 * (‖Q‖ ^ (2 * k + 3) / ‖Q‖) := by ring
      _ = 2 * ‖Q‖ ^ (2 * k + 2) := by
          congr 1
          rw [show 2 * k + 3 = (2 * k + 2) + 1 from rfl, pow_succ]
          field_simp
  
  have h_cts : ∀ k : ℕ, ContinuousOn (fun z : ℂ => z⁻¹ * Q ^ (2 * (k + 2) - 1)) K := by
    intro k
    refine ContinuousOn.mul ?_ continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hK_ne_zero z hz)
  
  have h_uniform := Summable.hasProdUniformlyOn_nat_one_add (R := ℂ) hK_compact
    hu_summable h_bound h_cts
  have h_continuousOn : ContinuousOn
      (fun z => ∏' k : ℕ, (1 + z⁻¹ * Q ^ (2 * (k + 2) - 1))) K := by
    refine h_uniform.tendstoUniformlyOn.continuousOn (Filter.Frequently.of_forall fun s => ?_)
    refine continuousOn_finsetProd _ fun i _ => ?_
    refine ContinuousOn.add continuousOn_const ?_
    exact h_cts i
  have hK_nhds : K ∈ 𝓝 (-Q : ℂ) := Metric.closedBall_mem_nhds _ hr_pos
  have h_continuousAt : ContinuousAt
      (fun z => ∏' k : ℕ, (1 + z⁻¹ * Q ^ (2 * (k + 2) - 1))) (-Q) :=
    h_continuousOn.continuousAt hK_nhds
  
  have h_eq : (fun z : ℂ => ∏' k : ℕ, Ch02.jacobiProductOddFactor Q z⁻¹ (k + 1)) =
      fun z => ∏' k : ℕ, (1 + z⁻¹ * Q ^ (2 * (k + 2) - 1)) := by
    funext z
    refine tprod_congr fun k => ?_
    simp [Ch02.jacobiProductOddFactor]
  rw [h_eq]
  exact h_continuousAt

 
theorem continuousAt_jacobiProductMod (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ_ne : Q ≠ 0) :
    ContinuousAt (fun z : ℂ =>
      (∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) *
      (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z k) *
      (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z⁻¹ (k + 1))) (-Q) := by
  have h1 : ContinuousAt (fun _ : ℂ => ∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) (-Q) :=
    continuousAt_const
  have h2 := continuousAt_jacobiProductOddFactor_z_tprod Q hQ
  have h3 := continuousAt_jacobiProductOddFactor_zinv_shifted_tprod Q hQ hQ_ne
  exact (h1.mul h2).mul h3

 

 
theorem hasDerivAt_jacobiInfiniteProduct_at_negQ_product
    (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ_ne : Q ≠ 0) :
    HasDerivAt (fun z : ℂ => Ch02.jacobiInfiniteProduct Q z)
      (-Q⁻¹ * (∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) ^ 3) (-Q) := by
  
  set R : ℂ → ℂ := fun z =>
    (∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) *
    (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z k) *
    (∏' k : ℕ, Ch02.jacobiProductOddFactor Q z⁻¹ (k + 1)) with hR_def
  have h_R_at : R (-Q) = (∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) ^ 3 := by
    simp only [R]
    exact jacobiProductMod_at_negQ Q hQ_ne
  have h_R_cont : ContinuousAt R (-Q) :=
    continuousAt_jacobiProductMod Q hQ hQ_ne
  have h_g_deriv : HasDerivAt (fun z : ℂ => 1 + z⁻¹ * Q) (-Q⁻¹) (-Q) :=
    hasDerivAt_oneAddInvMul_negQ hQ_ne
  have h_g_zero : (fun z : ℂ => 1 + z⁻¹ * Q) (-Q) = 0 := by
    show 1 + (-Q : ℂ)⁻¹ * Q = 0
    field_simp
    ring
  have h_factored_deriv :
      HasDerivAt (fun z => (1 + z⁻¹ * Q) * R z) (-Q⁻¹ * R (-Q)) (-Q) :=
    hasDerivAt_mul_of_left_vanish h_g_deriv h_g_zero h_R_cont
  rw [h_R_at] at h_factored_deriv
  
  have h_eq_on : (fun z : ℂ => Ch02.jacobiInfiniteProduct Q z) =ᶠ[𝓝 (-Q)]
      (fun z => (1 + z⁻¹ * Q) * R z) := by
    have h_open : IsOpen (({0} : Set ℂ)ᶜ) := isOpen_compl_singleton
    have h_mem : (-Q : ℂ) ∈ ({0} : Set ℂ)ᶜ := neg_ne_zero.mpr hQ_ne
    filter_upwards [h_open.mem_nhds h_mem] with z hz
    have hz_ne : z ≠ 0 := hz
    simp only [R]
    rw [jacobiInfiniteProduct_factor_at_zeroOdd Q z hQ]
  
  exact h_factored_deriv.congr_of_eventuallyEq h_eq_on

 

 

theorem jacobiIdentity_Q (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ_ne : Q ≠ 0) :
    (∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) ^ 3 =
      ∑' n : ℕ, ((-1) ^ n * (2 * (n : ℂ) + 1) * Q ^ (n * (n + 1))) := by
  have hnegQ_ne : (-Q : ℂ) ≠ 0 := neg_ne_zero.mpr hQ_ne
  
  have h_deriv_series :
      HasDerivAt (fun z => Ch02.jacobiInfiniteProduct Q z)
        (∑' n : ℤ, jacobiSeriesT' Q n (-Q)) (-Q) :=
    hasDerivAt_jacobiInfiniteProduct Q hQ hnegQ_ne
  
  have h_deriv_product :
      HasDerivAt (fun z => Ch02.jacobiInfiniteProduct Q z)
        (-Q⁻¹ * (∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k) ^ 3) (-Q) :=
    hasDerivAt_jacobiInfiniteProduct_at_negQ_product Q hQ hQ_ne
  
  have h_eq := h_deriv_series.unique h_deriv_product
  
  rw [tsum_jacobiSeriesT'_negQ_closed Q hQ hQ_ne] at h_eq
  
  
  have hnegQ_inv_ne : (-Q⁻¹ : ℂ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hQ_ne)
  have h := mul_left_cancel₀ hnegQ_inv_ne h_eq
  exact h.symm

 

 
private theorem Q_pow_eq_q_pow_halved_qs13 (Q q : ℂ) (hQ_sq : Q ^ 2 = q) (n : ℕ) :
    Q ^ (n * (n + 1)) = q ^ (n * (n + 1) / 2) := by
  have h_even : Even (n * (n + 1)) := Nat.even_mul_succ_self n
  obtain ⟨m, hm⟩ := h_even
  have hm_eq : n * (n + 1) = 2 * m := by linarith
  have h_div : n * (n + 1) / 2 = m := by omega
  rw [h_div, hm_eq, pow_mul, hQ_sq]

 

theorem jacobiIdentity (q : ℂ) (hq : ‖q‖ < 1) :
    (∏' k : ℕ, (1 - q ^ (k + 1))) ^ 3 =
      ∑' n : ℕ, ((-1) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2)) := by
  by_cases hq_ne : q = 0
  · 
    subst hq_ne
    
    have hL : (∏' k : ℕ, (1 - (0 : ℂ) ^ (k + 1))) ^ 3 = 1 := by
      have h_each : ∀ k : ℕ, (1 - (0 : ℂ) ^ (k + 1)) = 1 := by
        intro k; rw [zero_pow (Nat.succ_ne_zero k)]; ring
      rw [tprod_congr h_each, tprod_one]
      ring
    rw [hL]
    
    have h_sum : (∑' n : ℕ, ((-1) ^ n * (2 * (n : ℂ) + 1) * (0 : ℂ) ^ (n * (n + 1) / 2))) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        have h_div_pos : 0 < n * (n + 1) / 2 := by
          have : 1 * 2 ≤ n * (n + 1) := by
            apply Nat.mul_le_mul
            · exact hn_pos
            · omega
          omega
        rw [zero_pow (Nat.pos_iff_ne_zero.mp h_div_pos)]
        ring
    rw [h_sum]
  · 
    obtain ⟨Q, hQ_sq⟩ := IsAlgClosed.exists_pow_nat_eq q (n := 2) (by norm_num)
    have hQ_ne : Q ≠ 0 := by
      intro hQ_zero
      apply hq_ne
      rw [← hQ_sq, hQ_zero]; ring
    have hQ_norm : ‖Q‖ < 1 := by
      have : ‖Q‖ ^ 2 = ‖q‖ := by
        rw [← norm_pow, hQ_sq]
      nlinarith [norm_nonneg Q, sq_nonneg ‖Q‖]
    
    have h_Q := jacobiIdentity_Q Q hQ_norm hQ_ne
    
    have h_LHS_eq : ∏' k : ℕ, Ch02.jacobiProductEvenFactor Q k =
        ∏' k : ℕ, (1 - q ^ (k + 1)) := by
      refine tprod_congr fun k => ?_
      simp only [Ch02.jacobiProductEvenFactor]
      have hpow : Q ^ (2 * (k + 1)) = q ^ (k + 1) := by
        rw [pow_mul, hQ_sq]
      rw [hpow]
    
    have h_RHS_eq :
        (∑' n : ℕ, ((-1) ^ n * (2 * (n : ℂ) + 1) * Q ^ (n * (n + 1)))) =
        ∑' n : ℕ, ((-1) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2)) := by
      refine tsum_congr fun n => ?_
      rw [Q_pow_eq_q_pow_halved_qs13 Q q hQ_sq n]
    rw [← h_LHS_eq, ← h_RHS_eq]
    exact h_Q

 

theorem jacobiIdentity_pochhammer (q : ℂ) (hq : ‖q‖ < 1) :
    (eulerPentagonalInfiniteProduct q) ^ 3 =
      ∑' n : ℕ, ((-1) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2)) := by
  rw [show eulerPentagonalInfiniteProduct q = ∏' k : ℕ, (1 - q ^ (k + 1)) from rfl]
  exact jacobiIdentity q hq

 

end Theorem43

end Ch04
end PartI
end QseriesFormalization
end

/- QseriesFormalization.Chapter19_JacobiTripleSignChar -/
section
namespace QseriesFormalization
namespace PartIV
namespace Ch19

 
theorem two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, hm⟩ := he
    exact ⟨m * (n + 1), by rw [hm]; ring⟩
  · obtain ⟨m, hm⟩ := ho
    refine ⟨n * (m + 1), ?_⟩
    rw [hm]; ring

 
theorem two_mul_triangular (n : ℕ) :
    2 * (n * (n + 1) / 2) = n * (n + 1) := by
  rw [Nat.mul_div_cancel' (two_dvd_mul_succ n)]

 
theorem triangular_strictMono :
    StrictMono (fun k : ℕ => k * (k + 1) / 2) := by
  intro a b hab
  show a * (a + 1) / 2 < b * (b + 1) / 2
  have h1 : a * (a + 1) < b * (b + 1) := by nlinarith
  have ha := two_mul_triangular a
  have hb := two_mul_triangular b
  omega

 
theorem k_le_triangular (k : ℕ) :
    k ≤ k * (k + 1) / 2 := by
  rcases k with _ | k
  · simp
  · have h1 : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
    have h2 := two_mul_triangular (k + 1)
    omega

 

theorem jacobiTripleSign_triangular (k : ℕ) :
    jacobiTripleSign (k * (k + 1) / 2) = (-1 : ℤ) ^ k * (2 * k + 1) := by
  set n := k * (k + 1) / 2 with hn_def
  unfold jacobiTripleSign
  have hk_le : k ≤ n := k_le_triangular k
  have hfind :
      (List.range (n + 1)).find? (fun k' => n = k' * (k' + 1) / 2) = some k := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨?_, k, ?_, ?_, ?_⟩
    · show decide (n = k * (k + 1) / 2) = true
      rw [hn_def]; simp
    · simp [List.length_range]; exact hk_le
    · rw [List.getElem_range]
    · intro j hj
      have hj_lt : j < n + 1 := by omega
      rw [List.getElem_range]
      show (!decide (n = j * (j + 1) / 2)) = true
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq
      have hjk : j * (j + 1) / 2 < k * (k + 1) / 2 := triangular_strictMono hj
      omega
  rw [hfind]

 

theorem jacobiTripleSign_of_not_triangular (n : ℕ)
    (hno : ∀ k ≤ n, n ≠ k * (k + 1) / 2) :
    jacobiTripleSign n = 0 := by
  unfold jacobiTripleSign
  have hfind :
      (List.range (n + 1)).find? (fun k' => n = k' * (k' + 1) / 2) = none := by
    rw [List.find?_eq_none]
    intro k' hk'
    simp at hk'
    intro hpred
    have hk_eq : n = k' * (k' + 1) / 2 := of_decide_eq_true hpred
    exact hno k' (by omega) hk_eq
  rw [hfind]

 
theorem natAbs_jacobiTripleSign_le (n : ℕ) :
    (jacobiTripleSign n).natAbs ≤ 2 * n + 1 := by
  by_cases htri : ∃ k ≤ n, n = k * (k + 1) / 2
  · obtain ⟨k, _hkle, hk_eq⟩ := htri
    rw [hk_eq, jacobiTripleSign_triangular k]
    have h_natAbs : ((-1 : ℤ) ^ k * (2 * k + 1)).natAbs = 2 * k + 1 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      simp
      omega
    rw [h_natAbs]
    have hk_le := k_le_triangular k
    omega
  · push_neg at htri
    rw [jacobiTripleSign_of_not_triangular n htri]
    simp

 

theorem norm_jacobiTripleSign_cast (n : ℕ) :
    ‖((jacobiTripleSign n : ℤ) : ℂ)‖ = ((jacobiTripleSign n).natAbs : ℝ) := by
  rw [Complex.norm_intCast, Nat.cast_natAbs]
  push_cast
  rfl

 






theorem summable_jacobiTripleSign_mul_pow (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((jacobiTripleSign n : ℤ) : ℂ) * q ^ n) := by
  apply Summable.of_norm_bounded
    (g := fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ) * ‖q‖ ^ n)
  · have hnorm : ‖(‖q‖ : ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hq
    have h1 : Summable (fun n : ℕ => (n : ℝ) * ‖q‖ ^ n) := by
      have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
      simpa using this
    have h2 : Summable (fun n : ℕ => ‖q‖ ^ n) :=
      summable_geometric_of_norm_lt_one hnorm
    have hsum := (h1.mul_left 2).add h2
    convert hsum using 1
    ext n
    push_cast
    ring
  · intro n
    rw [norm_mul, norm_jacobiTripleSign_cast, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast natAbs_jacobiTripleSign_le n)
      (pow_nonneg (norm_nonneg _) _)

 














theorem tsum_jacobiTripleSign_eq_jacobi_series (q : ℂ) :
    ∑' k : ℕ, ((jacobiTripleSign k : ℤ) : ℂ) * q ^ k =
      ∑' n : ℕ, ((-1) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2)) := by
  symm
  have h_inj : Function.Injective (fun n : ℕ => n * (n + 1) / 2) :=
    triangular_strictMono.injective
  have h_supp : Function.support
      (fun k : ℕ => ((jacobiTripleSign k : ℤ) : ℂ) * q ^ k) ⊆
      Set.range (fun n : ℕ => n * (n + 1) / 2) := by
    intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    by_contra h_not_range
    apply hk
    have h_zero : jacobiTripleSign k = 0 := by
      apply jacobiTripleSign_of_not_triangular
      intro k' _hkle hk_eq
      apply h_not_range
      exact ⟨k', hk_eq.symm⟩
    rw [h_zero]; simp
  have h_reindex := h_inj.tsum_eq
    (f := fun k : ℕ => ((jacobiTripleSign k : ℤ) : ℂ) * q ^ k) h_supp
  rw [← h_reindex]
  congr 1
  ext n
  show (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2) =
       ((jacobiTripleSign (n * (n + 1) / 2) : ℤ) : ℂ) * q ^ (n * (n + 1) / 2)
  rw [jacobiTripleSign_triangular n]
  push_cast
  ring

 





theorem coeff_qPochInfPS_pow_three_int_eq_cubeConvolution (n : ℕ) :
    ((qPochInfPS ℤ)^3).coeff n =
      ∑ pq ∈ Finset.antidiagonal n,
        (∑ ab ∈ Finset.antidiagonal pq.1,
          (QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) *
          (QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ)) *
        (QseriesFormalization.PartI.Ch04Franklin.pentagonalSign pq.2 : ℤ) := by
  rw [show (qPochInfPS ℤ) ^ 3 = qPochInfPS ℤ * qPochInfPS ℤ * qPochInfPS ℤ from by ring]
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro pq _
  rw [PowerSeries.coeff_mul]
  rw [coeff_qPochInfPS_int_eq_pentagonalSign]
  congr 1
  apply Finset.sum_congr rfl
  intro ab _
  rw [coeff_qPochInfPS_int_eq_pentagonalSign, coeff_qPochInfPS_int_eq_pentagonalSign]

 




open QseriesFormalization.PartI.Ch04Franklin (pentagonalSign)

 
theorem pentagonalSign_mem (n : ℕ) :
    pentagonalSign n = -1 ∨ pentagonalSign n = 0 ∨ pentagonalSign n = 1 := by
  unfold pentagonalSign
  split
  · rename_i k _
    rcases Nat.even_or_odd k with he | ho
    · right; right; exact he.neg_one_pow
    · left; exact ho.neg_one_pow
  · split
    · rename_i k _
      rcases Nat.even_or_odd k with he | ho
      · right; right; exact he.neg_one_pow
      · left; exact ho.neg_one_pow
    · right; left; rfl

 
theorem norm_pentagonalSign_cast_le (n : ℕ) :
    ‖((pentagonalSign n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  rcases pentagonalSign_mem n with h | h | h <;> rw [h] <;> simp

 


theorem summable_pentagonalSign_mul_pow (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((pentagonalSign n : ℤ) : ℂ) * q^n) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ => ‖q‖^n)
  · have hnorm : ‖(‖q‖ : ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hq
    exact summable_geometric_of_norm_lt_one hnorm
  · intro n
    rw [norm_mul, norm_pow]
    calc ‖((pentagonalSign n : ℤ) : ℂ)‖ * ‖q‖^n
        ≤ 1 * ‖q‖^n := by
          apply mul_le_mul_of_nonneg_right (norm_pentagonalSign_cast_le n)
          exact pow_nonneg (norm_nonneg _) _
      _ = ‖q‖^n := one_mul _

 








 
noncomputable def pentagonalIndex (j : ℤ) : ℕ := (j * (3 * j + 1) / 2).toNat

theorem int_j_three_j_plus_one_nonneg (j : ℤ) : 0 ≤ j * (3 * j + 1) := by
  by_cases hj : 0 ≤ j
  · have h1 : 0 ≤ 3 * j + 1 := by linarith
    exact mul_nonneg hj h1
  · push_neg at hj
    have h1 : 3 * j + 1 ≤ -2 := by linarith
    nlinarith

 
theorem int_two_dvd_j_three_j_plus_one (j : ℤ) : (2 : ℤ) ∣ j * (3 * j + 1) := by
  rcases Int.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (3 * j + 1), by rw [hm]; ring⟩
  · refine ⟨j * (3 * m + 2), ?_⟩
    rw [hm]; ring

 




theorem pentagonalIndex_injective : Function.Injective pentagonalIndex := by
  intro j1 j2 h
  unfold pentagonalIndex at h
  have h1_nn : 0 ≤ j1 * (3 * j1 + 1) / 2 :=
    Int.ediv_nonneg (int_j_three_j_plus_one_nonneg j1) (by norm_num)
  have h2_nn : 0 ≤ j2 * (3 * j2 + 1) / 2 :=
    Int.ediv_nonneg (int_j_three_j_plus_one_nonneg j2) (by norm_num)
  have h_eq : j1 * (3 * j1 + 1) / 2 = j2 * (3 * j2 + 1) / 2 := by
    have hcast : ((j1 * (3 * j1 + 1) / 2 : ℤ).toNat : ℤ) =
        ((j2 * (3 * j2 + 1) / 2 : ℤ).toNat : ℤ) := by
      rw [h]
    rw [Int.toNat_of_nonneg h1_nn, Int.toNat_of_nonneg h2_nn] at hcast
    exact hcast
  have hd1 := int_two_dvd_j_three_j_plus_one j1
  have hd2 := int_two_dvd_j_three_j_plus_one j2
  have h_full : j1 * (3 * j1 + 1) = j2 * (3 * j2 + 1) := by
    have h2mul := congrArg (fun x => 2 * x) h_eq

    rw [show (2 : ℤ) * (j1 * (3 * j1 + 1) / 2) = j1 * (3 * j1 + 1) by
        rw [mul_comm, Int.ediv_mul_cancel hd1]] at h2mul
    rw [show (2 : ℤ) * (j2 * (3 * j2 + 1) / 2) = j2 * (3 * j2 + 1) by
        rw [mul_comm, Int.ediv_mul_cancel hd2]] at h2mul
    exact h2mul
  have h_factor : (j1 - j2) * (3 * (j1 + j2) + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h_factor with h_diff | h_sum
  · linarith
  · omega

 
theorem pentagonalIndex_cast (j : ℤ) :
    (pentagonalIndex j : ℤ) = j * (3 * j + 1) / 2 := by
  unfold pentagonalIndex
  rw [Int.toNat_of_nonneg]
  exact Int.ediv_nonneg (int_j_three_j_plus_one_nonneg j) (by norm_num)

 
theorem pentagonalIndex_of_nonneg (j : ℤ) (hj : 0 ≤ j) :
    pentagonalIndex j = j.toNat * (3 * j.toNat + 1) / 2 := by
  unfold pentagonalIndex
  have hj_eq : j = j.toNat := (Int.toNat_of_nonneg hj).symm
  conv_lhs => rw [hj_eq]
  push_cast
  rfl

 

theorem pentagonalIndex_of_neg (j : ℤ) (hj : j < 0) :
    pentagonalIndex j = (-j).toNat * (3 * (-j).toNat - 1) / 2 := by
  unfold pentagonalIndex
  have hneg_pos : 0 ≤ -j := by linarith
  have hneg_eq : -j = (-j).toNat := (Int.toNat_of_nonneg hneg_pos).symm
  have h_id : j * (3 * j + 1) = (-j) * (3 * (-j) - 1) := by ring
  rw [h_id]
  conv_lhs => rw [hneg_eq]
  have hm_pos : 1 ≤ (-j).toNat := by
    have h1 : 1 ≤ -j := by linarith
    have : ((1 : ℕ) : ℤ) ≤ -j := by exact_mod_cast h1
    omega
  have h3m1 : (3 * (-j).toNat - 1 : ℤ) = (3 * (-j).toNat - 1 : ℕ) := by
    push_cast
    omega
  rw [h3m1]
  rfl

 
theorem plus_pentagonal_strict_mono :
    StrictMono (fun k : ℕ => k * (3 * k + 1) / 2) := by
  intro a b hab
  show a * (3*a+1)/2 < b * (3*b+1)/2
  have h1 : a * (3*a+1) < b * (3*b+1) := by nlinarith
  have hda : 2 ∣ a * (3 * a + 1) := by
    rcases Nat.even_or_odd a with he | ho
    · obtain ⟨m, hm⟩ := he
      exact ⟨m * (3 * a + 1), by rw [hm]; ring⟩
    · obtain ⟨m, hm⟩ := ho
      refine ⟨a * (3 * m + 2), ?_⟩
      rw [hm]; ring
  have hdb : 2 ∣ b * (3 * b + 1) := by
    rcases Nat.even_or_odd b with he | ho
    · obtain ⟨m, hm⟩ := he
      exact ⟨m * (3 * b + 1), by rw [hm]; ring⟩
    · obtain ⟨m, hm⟩ := ho
      refine ⟨b * (3 * m + 2), ?_⟩
      rw [hm]; ring
  have ha : 2 * (a * (3 * a + 1) / 2) = a * (3 * a + 1) :=
    Nat.mul_div_cancel' hda
  have hb : 2 * (b * (3 * b + 1) / 2) = b * (3 * b + 1) :=
    Nat.mul_div_cancel' hdb
  omega

 
private theorem minus_pentagonal_strict_mono_pos_qs14 {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) :
    a * (3*a-1)/2 < b * (3*b-1)/2 := by
  have hb_pos : 1 ≤ b := by omega
  have h3am1_pos : 1 ≤ 3 * a - 1 := by omega
  have h3bm1_pos : 1 ≤ 3 * b - 1 := by omega
  have h_lt : a * (3 * a - 1) < b * (3 * b - 1) := by
    have h1 : 3 * a - 1 ≤ 3 * b - 1 := by omega
    have h2 : a * (3 * a - 1) ≤ a * (3 * b - 1) := Nat.mul_le_mul_left a h1
    have h3 : a * (3 * b - 1) < b * (3 * b - 1) := by
      have hpos : (3 * b - 1) > 0 := by omega
      exact (Nat.mul_lt_mul_right hpos).mpr hab
    omega
  have hda : 2 ∣ a * (3 * a - 1) := by
    rcases Nat.even_or_odd a with he | ho
    · obtain ⟨m, hm⟩ := he
      exact ⟨m * (3 * a - 1), by rw [hm]; ring⟩
    · obtain ⟨m, hm⟩ := ho
      refine ⟨a * (3 * m + 1), ?_⟩
      rw [hm]
      rw [show 3 * (2 * m + 1) - 1 = 6 * m + 2 by omega]
      ring
  have hdb : 2 ∣ b * (3 * b - 1) := by
    rcases Nat.even_or_odd b with he | ho
    · obtain ⟨m, hm⟩ := he
      exact ⟨m * (3 * b - 1), by rw [hm]; ring⟩
    · obtain ⟨m, hm⟩ := ho
      refine ⟨b * (3 * m + 1), ?_⟩
      rw [hm]
      rw [show 3 * (2 * m + 1) - 1 = 6 * m + 2 by omega]
      ring
  have h_eq_a : 2 * (a * (3 * a - 1) / 2) = a * (3 * a - 1) := Nat.mul_div_cancel' hda
  have h_eq_b : 2 * (b * (3 * b - 1) / 2) = b * (3 * b - 1) := Nat.mul_div_cancel' hdb
  omega

 
theorem minus_pentagonal_strict_mono :
    StrictMono (fun k : ℕ => k * (3 * k - 1) / 2) := by
  intro a b hab
  show a * (3*a-1)/2 < b * (3*b-1)/2
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h
    simp
    have : 1 ≤ b := hab
    by_cases hb1 : b = 1
    · rw [hb1]
    · have hb2 : 1 < b := by omega
      have h_inc := minus_pentagonal_strict_mono_pos_qs14
        (show (1 : ℕ) ≤ 1 from le_refl _) hb2
      omega
  · exact minus_pentagonal_strict_mono_pos_qs14 h hab

 







theorem no_minus_pentagonal_eq_plus_pentagonal (j : ℕ) (hj : 0 < j) :
    ∀ k : ℕ, k * (3 * k - 1) / 2 ≠ j * (3 * j + 1) / 2 := by
  intro k heq
  have hdk : 2 ∣ k * (3 * k - 1) := by
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨m, hm⟩ := he
      exact ⟨m * (3 * k - 1), by rw [hm]; ring⟩
    · obtain ⟨m, hm⟩ := ho
      refine ⟨k * (3 * m + 1), ?_⟩
      rw [hm]
      rw [show 3 * (2 * m + 1) - 1 = 6 * m + 2 by omega]
      ring
  have hdj : 2 ∣ j * (3 * j + 1) := by
    rcases Nat.even_or_odd j with he | ho
    · obtain ⟨m, hm⟩ := he
      exact ⟨m * (3 * j + 1), by rw [hm]; ring⟩
    · obtain ⟨m, hm⟩ := ho
      refine ⟨j * (3 * m + 2), ?_⟩
      rw [hm]; ring
  have h_eq_full : k * (3 * k - 1) = j * (3 * j + 1) := by
    have := congrArg (fun x => 2 * x) heq

    rw [show 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) by
      rw [mul_comm]; exact Nat.div_mul_cancel hdk] at this
    rw [show 2 * (j * (3 * j + 1) / 2) = j * (3 * j + 1) by
      rw [mul_comm]; exact Nat.div_mul_cancel hdj] at this
    exact this
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp at h_eq_full
    omega
  · have hk1 : 1 ≤ k := hk
    have h_int_eq : (k : ℤ) * (3 * k - 1) = j * (3 * j + 1) := by
      have h_cast_full : ((k * (3 * k - 1) : ℕ) : ℤ) = ((j * (3 * j + 1) : ℕ) : ℤ) := by
        exact_mod_cast h_eq_full
      have h_3km1 : ((3 * k - 1 : ℕ) : ℤ) = 3 * (k : ℤ) - 1 := by push_cast; omega
      have h_lhs : ((k * (3 * k - 1) : ℕ) : ℤ) = (k : ℤ) * (3 * k - 1) := by
        push_cast
        rw [h_3km1]
      have h_rhs : ((j * (3 * j + 1) : ℕ) : ℤ) = (j : ℤ) * (3 * j + 1) := by
        push_cast; ring
      linarith [h_cast_full, h_lhs.symm, h_rhs.symm]
    have h_factor : ((k : ℤ) + j) * (3 * ((k : ℤ) - j) - 1) = 0 := by
      have : (k : ℤ) * (3 * k - 1) - (j : ℤ) * (3 * j + 1) = 0 := by
        rw [h_int_eq]; ring
      nlinarith [this]
    rcases mul_eq_zero.mp h_factor with h_sum | h_diff
    · have hk_pos : (k : ℤ) ≥ 1 := by exact_mod_cast hk1
      have hj_pos : (j : ℤ) ≥ 1 := by exact_mod_cast hj
      omega
    · omega

 



theorem pentagonalSign_plus_pentagonal (j : ℕ) (hj : 0 < j) :
    pentagonalSign (j * (3 * j + 1) / 2) = (-1 : ℤ)^j := by
  set n := j * (3 * j + 1) / 2 with hn
  unfold pentagonalSign
  have h_first : (List.range (n + 1)).find? (fun k => n = k * (3 * k - 1) / 2) = none := by
    rw [List.find?_eq_none]
    intro k' _ hpred
    have heq : n = k' * (3 * k' - 1) / 2 := of_decide_eq_true hpred
    exact no_minus_pentagonal_eq_plus_pentagonal j hj k' heq.symm
  rw [h_first]
  have hj_le : j ≤ n := by
    rw [hn]
    have h1 : 2 * j ≤ j * (3 * j + 1) := by nlinarith
    have h2 : 2 ∣ j * (3 * j + 1) := by
      rcases Nat.even_or_odd j with he | ho
      · obtain ⟨m, hm⟩ := he
        exact ⟨m * (3 * j + 1), by rw [hm]; ring⟩
      · obtain ⟨m, hm⟩ := ho
        refine ⟨j * (3 * m + 2), ?_⟩
        rw [hm]; ring
    have h_eq : 2 * (j * (3 * j + 1) / 2) = j * (3 * j + 1) := Nat.mul_div_cancel' h2
    omega
  have h_second : (List.range (n + 1)).find?
      (fun k => 0 < k ∧ n = k * (3 * k + 1) / 2) = some j := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨?_, j, ?_, ?_, ?_⟩
    · show decide (0 < j ∧ n = j * (3 * j + 1) / 2) = true
      simp [hj, hn]
    · simp [List.length_range]; omega
    · rw [List.getElem_range]
    · intro k' hk'
      have hk'_lt : k' < n + 1 := by omega
      rw [List.getElem_range]
      show (!decide (0 < k' ∧ n = k' * (3 * k' + 1) / 2)) = true
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      intro ⟨hk'_pos, heq⟩
      have h_mono : k' * (3 * k' + 1) / 2 < j * (3 * j + 1) / 2 :=
        plus_pentagonal_strict_mono hk'
      rw [hn] at heq
      omega
  rw [h_second]

 


theorem pentagonalSign_minus_pentagonal (m : ℕ) (hm : 1 ≤ m) :
    pentagonalSign (m * (3 * m - 1) / 2) = (-1 : ℤ)^m := by
  set n := m * (3 * m - 1) / 2 with hn
  unfold pentagonalSign
  have hm_le : m ≤ n := by
    rw [hn]
    have h1 : 2 * m ≤ m * (3 * m - 1) := by
      have h_ge2 : 3 * m - 1 ≥ 2 := by omega
      have : m * 2 ≤ m * (3 * m - 1) := Nat.mul_le_mul_left m h_ge2
      omega
    have h2 : 2 ∣ m * (3 * m - 1) := by
      rcases Nat.even_or_odd m with he | ho
      · obtain ⟨l, hl⟩ := he
        exact ⟨l * (3 * m - 1), by rw [hl]; ring⟩
      · obtain ⟨l, hl⟩ := ho
        refine ⟨m * (3 * l + 1), ?_⟩
        rw [hl]
        rw [show 3 * (2 * l + 1) - 1 = 6 * l + 2 by omega]
        ring
    have h_eq : 2 * (m * (3 * m - 1) / 2) = m * (3 * m - 1) := Nat.mul_div_cancel' h2
    omega
  have h_first : (List.range (n + 1)).find?
      (fun k => n = k * (3 * k - 1) / 2) = some m := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨?_, m, ?_, ?_, ?_⟩
    · show decide (n = m * (3 * m - 1) / 2) = true
      simp [hn]
    · simp [List.length_range]; omega
    · rw [List.getElem_range]
    · intro k' hk'
      have hk'_lt : k' < n + 1 := by omega
      rw [List.getElem_range]
      show (!decide (n = k' * (3 * k' - 1) / 2)) = true
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq
      have h_mono : k' * (3 * k' - 1) / 2 < m * (3 * m - 1) / 2 :=
        minus_pentagonal_strict_mono hk'
      rw [hn] at heq
      omega
  rw [h_first]

 
theorem toNat_eq_natAbs_of_nonneg (j : ℤ) (hj : 0 ≤ j) :
    j.toNat = j.natAbs := by
  have h_eq : (j.toNat : ℤ) = (j.natAbs : ℤ) := by
    rw [Int.toNat_of_nonneg hj, Int.natAbs_of_nonneg hj]
  exact_mod_cast h_eq

 
theorem neg_toNat_eq_natAbs_of_nonpos (j : ℤ) (hj : j ≤ 0) :
    (-j).toNat = j.natAbs := by
  have h_nn : 0 ≤ -j := by linarith
  rw [Int.natAbs_neg j |>.symm]
  exact toNat_eq_natAbs_of_nonneg (-j) h_nn

 





theorem pentagonalSign_pentagonalIndex_eq (j : ℤ) :
    pentagonalSign (pentagonalIndex j) = (-1 : ℤ)^j.natAbs := by
  rcases lt_trichotomy j 0 with hj_neg | hj_zero | hj_pos
  · rw [pentagonalIndex_of_neg j hj_neg]
    have h_pos : 1 ≤ (-j).toNat := by
      have h1 : 1 ≤ -j := by linarith
      have : ((1 : ℕ) : ℤ) ≤ -j := by exact_mod_cast h1
      omega
    rw [pentagonalSign_minus_pentagonal (-j).toNat h_pos]
    congr 1
    exact neg_toNat_eq_natAbs_of_nonpos j (le_of_lt hj_neg)
  · subst hj_zero
    decide
  · rw [pentagonalIndex_of_nonneg j (le_of_lt hj_pos)]
    have h_pos : 0 < j.toNat := by
      rw [toNat_eq_natAbs_of_nonneg j (le_of_lt hj_pos)]
      have : (0 : ℤ) < j := hj_pos
      omega
    rw [pentagonalSign_plus_pentagonal j.toNat h_pos]
    congr 1
    exact toNat_eq_natAbs_of_nonneg j (le_of_lt hj_pos)

 
theorem neg_one_zpow_complex_eq_npow_natAbs (j : ℤ) :
    (-1 : ℂ)^j = (-1)^j.natAbs := by
  by_cases hev : Even j
  · rw [hev.neg_one_zpow]
    have : Even j.natAbs := by exact_mod_cast Int.natAbs_even.mpr hev
    rw [this.neg_one_pow]
  · have hodd : Odd j := Int.not_even_iff_odd.mp hev
    have h_int : (-1 : ℂ)^j = -1 := by
      rw [neg_one_zpow_eq_ite]
      simp [hev]
    rw [h_int]
    have : Odd j.natAbs := by exact_mod_cast Int.natAbs_odd.mpr hodd
    rw [this.neg_one_pow]

 
theorem pentagonalIndex_neg_natCast (k : ℕ) :
    pentagonalIndex (-(k : ℤ)) = k * (3 * k - 1) / 2 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; decide
  · have hkz : (-(k : ℤ)) < 0 := by
      have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      linarith
    rw [pentagonalIndex_of_neg _ hkz]
    have : -(-(k : ℤ)) = k := by ring
    rw [this, Int.toNat_natCast]

 
theorem pentagonalIndex_natCast (k : ℕ) :
    pentagonalIndex (k : ℤ) = k * (3 * k + 1) / 2 := by
  rw [pentagonalIndex_of_nonneg _ (Int.natCast_nonneg k)]
  rw [Int.toNat_natCast]

 

theorem pentagonalSign_ne_zero_imp_mem_range (n : ℕ) (hn : pentagonalSign n ≠ 0) :
    n ∈ Set.range pentagonalIndex := by
  unfold pentagonalSign at hn
  generalize h_find1 : (List.range (n + 1)).find?
      (fun k => n = k * (3 * k - 1) / 2) = res1
  cases res1 with
  | some k =>
    rw [h_find1] at hn
    have h_pred := List.find?_some h_find1
    simp at h_pred
    refine ⟨-(k : ℤ), ?_⟩
    rw [pentagonalIndex_neg_natCast]
    exact h_pred.symm
  | none =>
    rw [h_find1] at hn
    generalize h_find2 : (List.range (n + 1)).find?
        (fun k => 0 < k ∧ n = k * (3 * k + 1) / 2) = res2
    cases res2 with
    | some k =>
      rw [h_find2] at hn
      have h_pred := List.find?_some h_find2
      simp at h_pred
      obtain ⟨_, h_eq⟩ := h_pred
      refine ⟨(k : ℤ), ?_⟩
      rw [pentagonalIndex_natCast]
      exact h_eq.symm
    | none =>
      rw [h_find2] at hn
      simp at hn

 








theorem eulerPentagonalInfiniteProduct_eq_tsum_pentagonalSign
    (q : ℂ) (hqnorm : ‖q‖ < 1) :
    QseriesFormalization.PartI.Ch04.eulerPentagonalInfiniteProduct q =
      ∑' n : ℕ, ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign n : ℤ) : ℂ) * q^n := by
  rw [QseriesFormalization.PartI.Ch04.eulerPentagonalInfiniteProduct_eq_tsum' q hqnorm]
  symm
  have h_inj : Function.Injective pentagonalIndex := pentagonalIndex_injective
  have h_supp : Function.support
      (fun n : ℕ => ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign n : ℤ) : ℂ) * q^n) ⊆
      Set.range pentagonalIndex := by
    intro n hn
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hn
    obtain ⟨hsig, _⟩ := hn
    have h_sig_ne : QseriesFormalization.PartI.Ch04Franklin.pentagonalSign n ≠ 0 := by
      intro h; apply hsig
      rw [h]; simp
    exact pentagonalSign_ne_zero_imp_mem_range n h_sig_ne
  have h_reindex := h_inj.tsum_eq
    (f := fun n : ℕ =>
      ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign n : ℤ) : ℂ) * q^n) h_supp
  rw [← h_reindex]
  congr 1
  ext j
  show ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign (pentagonalIndex j) : ℤ) : ℂ)
        * q^(pentagonalIndex j) =
       (-1 : ℂ)^j * q^(j * (3 * j + 1) / 2)
  rw [pentagonalSign_pentagonalIndex_eq j]
  have h_qpow : q^(pentagonalIndex j) = q^(j * (3 * j + 1) / 2) := by
    rw [show (j * (3 * j + 1) / 2 : ℤ) = ((pentagonalIndex j : ℕ) : ℤ) from
      (pentagonalIndex_cast j).symm]
    rw [zpow_natCast]
  rw [h_qpow]
  have h_cast : (((-1 : ℤ)^j.natAbs : ℤ) : ℂ) = (-1 : ℂ)^j := by
    push_cast
    rw [← neg_one_zpow_complex_eq_npow_natAbs]
  rw [h_cast]

 

open QseriesFormalization.PartI.Ch04 (eulerPentagonalInfiniteProduct)

 
theorem summable_norm_pentagonalSign_mul_pow (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      ‖((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign n : ℤ) : ℂ) * q^n‖) :=
  (summable_pentagonalSign_mul_pow q hq).norm

 
noncomputable def sigmaQConv (q : ℂ) (n : ℕ) : ℂ :=
  ∑ ab ∈ Finset.antidiagonal n,
    ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) : ℂ) * q^ab.1 *
    (((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ) : ℂ) * q^ab.2)

theorem summable_norm_sigmaQConv (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖sigmaQConv q n‖) := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (summable_norm_pentagonalSign_mul_pow q hq)
    (summable_norm_pentagonalSign_mul_pow q hq)
  exact h

theorem eulerPentagonalInfiniteProduct_sq_eq_tsum_sigmaQConv
    (q : ℂ) (hqnorm : ‖q‖ < 1) :
    (eulerPentagonalInfiniteProduct q)^2 = ∑' n : ℕ, sigmaQConv q n := by
  rw [sq, eulerPentagonalInfiniteProduct_eq_tsum_pentagonalSign q hqnorm]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_pentagonalSign_mul_pow q hqnorm)
    (summable_norm_pentagonalSign_mul_pow q hqnorm)]
  rfl

 

theorem eulerPentagonalInfiniteProduct_cube_eq_tsum
    (q : ℂ) (hqnorm : ‖q‖ < 1) :
    (eulerPentagonalInfiniteProduct q)^3 =
      ∑' n : ℕ, ∑ mk ∈ Finset.antidiagonal n,
        sigmaQConv q mk.1 *
        (((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign mk.2 : ℤ) : ℂ) * q^mk.2) := by
  rw [show (eulerPentagonalInfiniteProduct q)^3 =
      (eulerPentagonalInfiniteProduct q)^2 * eulerPentagonalInfiniteProduct q from by ring]
  rw [eulerPentagonalInfiniteProduct_sq_eq_tsum_sigmaQConv q hqnorm]
  rw [eulerPentagonalInfiniteProduct_eq_tsum_pentagonalSign q hqnorm]
  exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_sigmaQConv q hqnorm)
    (summable_norm_pentagonalSign_mul_pow q hqnorm)

 

noncomputable def cubeConvolution (n : ℕ) : ℤ :=
  ∑ pq ∈ Finset.antidiagonal n,
    (∑ ab ∈ Finset.antidiagonal pq.1,
      (QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) *
      (QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ)) *
    (QseriesFormalization.PartI.Ch04Franklin.pentagonalSign pq.2 : ℤ)

 
theorem sigmaQConv_eq_qpow_mul (q : ℂ) (m : ℕ) :
    sigmaQConv q m = q^m *
      (∑ ab ∈ Finset.antidiagonal m,
        ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) : ℂ) *
        ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ) : ℂ)) := by
  unfold sigmaQConv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [Finset.mem_antidiagonal] at hab
  have h_pow : q^ab.1 * q^ab.2 = q^m := by
    rw [← pow_add, hab]
  calc ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) : ℂ) * q^ab.1 *
        (((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ) : ℂ) * q^ab.2)
      = ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) : ℂ) *
        ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ) : ℂ) *
        (q^ab.1 * q^ab.2) := by ring
    _ = ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) : ℂ) *
        ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ) : ℂ) * q^m := by
        rw [h_pow]
    _ = q^m * (((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) : ℂ) *
        ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ) : ℂ)) := by ring

 
theorem double_antidiagonal_eq_qpow_mul_cube (q : ℂ) (n : ℕ) :
    (∑ mk ∈ Finset.antidiagonal n,
      sigmaQConv q mk.1 *
      (((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign mk.2 : ℤ) : ℂ) * q^mk.2))
    = q^n * ((cubeConvolution n : ℤ) : ℂ) := by
  unfold cubeConvolution
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mk hmk
  rw [Finset.mem_antidiagonal] at hmk
  rw [sigmaQConv_eq_qpow_mul]
  have h_pow : q^mk.1 * q^mk.2 = q^n := by
    rw [← pow_add, hmk]
  calc q^mk.1 * (∑ ab ∈ Finset.antidiagonal mk.1,
          ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) : ℂ) *
          ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ) : ℂ)) *
        (((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign mk.2 : ℤ) : ℂ) * q^mk.2)
      = (q^mk.1 * q^mk.2) *
        ((∑ ab ∈ Finset.antidiagonal mk.1,
          ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) : ℂ) *
          ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ) : ℂ)) *
        ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign mk.2 : ℤ) : ℂ)) := by ring
    _ = q^n * ((∑ ab ∈ Finset.antidiagonal mk.1,
          ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.1 : ℤ) : ℂ) *
          ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign ab.2 : ℤ) : ℂ)) *
        ((QseriesFormalization.PartI.Ch04Franklin.pentagonalSign mk.2 : ℤ) : ℂ)) := by rw [h_pow]

 



theorem eulerPentagonalInfiniteProduct_cube_eq_tsum_qpow_cubeConvolution
    (q : ℂ) (hqnorm : ‖q‖ < 1) :
    (eulerPentagonalInfiniteProduct q)^3 =
      ∑' n : ℕ, q^n * ((cubeConvolution n : ℤ) : ℂ) := by
  rw [eulerPentagonalInfiniteProduct_cube_eq_tsum q hqnorm]
  apply tsum_congr
  intro n
  exact double_antidiagonal_eq_qpow_mul_cube q n

 


theorem summable_norm_qpow_cubeConvolution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖q^n * ((cubeConvolution n : ℤ) : ℂ)‖) := by
  have h_summable := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (summable_norm_sigmaQConv q hq)
    (summable_norm_pentagonalSign_mul_pow q hq)
  apply h_summable.congr
  intro n
  congr 1
  exact double_antidiagonal_eq_qpow_mul_cube q n

 
theorem summable_qpow_cubeConvolution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^n * ((cubeConvolution n : ℤ) : ℂ)) :=
  (summable_norm_qpow_cubeConvolution q hq).of_norm

end Ch19
end PartIV
end QseriesFormalization
end

/- QseriesFormalization.Pending.JacobiCubeAnalyticToFormal -/
section
namespace QseriesFormalization
namespace Pending
namespace JacobiCubeAnalyticToFormal

open QseriesFormalization.PartI.Ch04 (eulerPentagonalInfiniteProduct
  jacobiIdentity_pochhammer)
open QseriesFormalization.PartIV.Ch19 (qPochInfPS jacobiThetaPS jacobiTripleSign
  coeff_jacobiThetaPS coeff_qPochInfPS_pow_eq_coeff_finite_product_pow
  map_qPochInfPS)

 
noncomputable def fAnalytic (q : ℂ) : ℂ :=
  (eulerPentagonalInfiniteProduct q) ^ 3

 
noncomputable def gAnalytic (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((-1) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2))

 

theorem fAnalytic_eq_gAnalytic (q : ℂ) (hq : ‖q‖ < 1) :
    fAnalytic q = gAnalytic q := by
  unfold fAnalytic gAnalytic
  exact jacobiIdentity_pochhammer q hq

 








 









 







 




 





 
theorem gAnalytic_eq_tsum_jacobiTripleSign (q : ℂ) :
    gAnalytic q = ∑' k : ℕ, ((jacobiTripleSign k : ℤ) : ℂ) * q ^ k := by
  unfold gAnalytic
  rw [QseriesFormalization.PartIV.Ch19.tsum_jacobiTripleSign_eq_jacobi_series]

 

theorem fAnalytic_eq_tsum_jacobiTripleSign (q : ℂ) (hq : ‖q‖ < 1) :
    fAnalytic q = ∑' k : ℕ, ((jacobiTripleSign k : ℤ) : ℂ) * q ^ k := by
  rw [fAnalytic_eq_gAnalytic q hq, gAnalytic_eq_tsum_jacobiTripleSign]

 



theorem hasSum_jacobiTripleSign_fAnalytic (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => ((jacobiTripleSign k : ℤ) : ℂ) * q ^ k)
      (fAnalytic q) := by
  have hsum := QseriesFormalization.PartIV.Ch19.summable_jacobiTripleSign_mul_pow q hq
  have hval := fAnalytic_eq_tsum_jacobiTripleSign q hq
  rw [hval]
  exact hsum.hasSum

 












 


noncomputable def jacobiThetaSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => ((jacobiTripleSign n : ℤ) : ℂ))

 

theorem one_le_jacobiThetaSeries_radius :
    (1 : ENNReal) ≤ jacobiThetaSeries.radius := by
  rw [show (1 : ENNReal) = ((1 : NNReal) : ENNReal) by simp]
  apply ENNReal.le_of_forall_nnreal_lt
  intro s hs
  rw [ENNReal.coe_lt_coe] at hs
  have hq_norm : ‖((s : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
    exact_mod_cast hs
  have h_sum := QseriesFormalization.PartIV.Ch19.summable_jacobiTripleSign_mul_pow
    ((s : ℝ) : ℂ) hq_norm
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  have h_sum_norm := h_sum.norm
  have h_eq : (fun n : ℕ => ‖jacobiThetaSeries n‖ * (s : ℝ)^n) =
      (fun n : ℕ => ‖((jacobiTripleSign n : ℤ) : ℂ) * (((s : ℝ) : ℂ))^n‖) := by
    funext n
    rw [jacobiThetaSeries, FormalMultilinearSeries.ofScalars_norm]
    rw [norm_mul, norm_pow]
    congr 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
  rw [h_eq]
  exact h_sum_norm

 






theorem hasFPowerSeriesOnBall_fAnalytic :
    HasFPowerSeriesOnBall fAnalytic jacobiThetaSeries 0 1 := by
  refine ⟨one_le_jacobiThetaSeries_radius, by positivity, ?_⟩
  intro y hy
  rw [zero_add]
  have hy_norm : ‖y‖ < 1 := by
    have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := by simp
    have h_ball : y ∈ Metric.ball (0 : ℂ) 1 := by
      rw [h1, Metric.eball_ofReal] at hy
      exact hy
    have h2 : dist y (0 : ℂ) < 1 := Metric.mem_ball.mp h_ball
    rwa [dist_zero_right] at h2
  have h := hasSum_jacobiTripleSign_fAnalytic y hy_norm
  convert h using 1
  funext n
  rw [jacobiThetaSeries, FormalMultilinearSeries.ofScalars_apply_eq]
  rw [smul_eq_mul]

 
theorem hasFPowerSeriesAt_fAnalytic :
    HasFPowerSeriesAt fAnalytic jacobiThetaSeries 0 :=
  ⟨1, hasFPowerSeriesOnBall_fAnalytic⟩

 

noncomputable def cubeConvolutionSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ
    (fun n => ((QseriesFormalization.PartIV.Ch19.cubeConvolution n : ℤ) : ℂ))

 
theorem one_le_cubeConvolutionSeries_radius :
    (1 : ENNReal) ≤ cubeConvolutionSeries.radius := by
  rw [show (1 : ENNReal) = ((1 : NNReal) : ENNReal) by simp]
  apply ENNReal.le_of_forall_nnreal_lt
  intro s hs
  rw [ENNReal.coe_lt_coe] at hs
  have hq_norm : ‖((s : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
    exact_mod_cast hs
  have h_sum := QseriesFormalization.PartIV.Ch19.summable_norm_qpow_cubeConvolution
    ((s : ℝ) : ℂ) hq_norm
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  have h_eq : (fun n : ℕ => ‖cubeConvolutionSeries n‖ * (s : ℝ)^n) =
      (fun n : ℕ =>
        ‖((s : ℝ) : ℂ)^n *
          ((QseriesFormalization.PartIV.Ch19.cubeConvolution n : ℤ) : ℂ)‖) := by
    funext n
    rw [cubeConvolutionSeries, FormalMultilinearSeries.ofScalars_norm]
    rw [norm_mul, norm_pow]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
    ring
  rw [h_eq]
  exact h_sum

 
theorem hasFPowerSeriesOnBall_fAnalytic_cubeConvolution :
    HasFPowerSeriesOnBall fAnalytic cubeConvolutionSeries 0 1 := by
  refine ⟨one_le_cubeConvolutionSeries_radius, by positivity, ?_⟩
  intro y hy
  rw [zero_add]
  have hy_norm : ‖y‖ < 1 := by
    have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := by simp
    have h_ball : y ∈ Metric.ball (0 : ℂ) 1 := by
      rw [h1, Metric.eball_ofReal] at hy
      exact hy
    have h2 : dist y (0 : ℂ) < 1 := Metric.mem_ball.mp h_ball
    rwa [dist_zero_right] at h2
  
  have h_summable :=
    QseriesFormalization.PartIV.Ch19.summable_qpow_cubeConvolution y hy_norm
  have h_tsum :=
    QseriesFormalization.PartIV.Ch19.eulerPentagonalInfiniteProduct_cube_eq_tsum_qpow_cubeConvolution
      y hy_norm
  have h_fAnalytic_eq : fAnalytic y = ∑' n : ℕ, y^n *
      ((QseriesFormalization.PartIV.Ch19.cubeConvolution n : ℤ) : ℂ) := by
    show (eulerPentagonalInfiniteProduct y)^3 = _
    exact h_tsum
  rw [h_fAnalytic_eq]
  have h_hassum := h_summable.hasSum
  convert h_hassum using 1
  funext n
  rw [cubeConvolutionSeries, FormalMultilinearSeries.ofScalars_apply_eq]
  rw [smul_eq_mul]
  ring

 









theorem qPochInfPS_pow_three_eq_jacobiThetaPS_complex :
    (qPochInfPS ℂ) ^ 3 = jacobiThetaPS ℂ := by
  
  have h_fps_cube : HasFPowerSeriesAt fAnalytic cubeConvolutionSeries 0 :=
    ⟨1, hasFPowerSeriesOnBall_fAnalytic_cubeConvolution⟩
  have h_fps_jts : HasFPowerSeriesAt fAnalytic jacobiThetaSeries 0 :=
    hasFPowerSeriesAt_fAnalytic
  have h_unique : cubeConvolutionSeries = jacobiThetaSeries :=
    h_fps_cube.eq_formalMultilinearSeries h_fps_jts
  
  have h_coeff : ∀ n : ℕ,
      ((QseriesFormalization.PartIV.Ch19.cubeConvolution n : ℤ) : ℂ) =
      ((jacobiTripleSign n : ℤ) : ℂ) := by
    intro n
    have h_cube_coeff : cubeConvolutionSeries.coeff n =
        ((QseriesFormalization.PartIV.Ch19.cubeConvolution n : ℤ) : ℂ) := by
      simp [cubeConvolutionSeries]
    have h_jts_coeff : jacobiThetaSeries.coeff n =
        ((jacobiTripleSign n : ℤ) : ℂ) := by
      simp [jacobiThetaSeries]
    rw [← h_cube_coeff, ← h_jts_coeff, h_unique]
  
  have h_int : ∀ n : ℕ,
      QseriesFormalization.PartIV.Ch19.cubeConvolution n = jacobiTripleSign n := by
    intro n
    have := h_coeff n
    exact_mod_cast this
  
  ext n
  rw [QseriesFormalization.PartIV.Ch19.coeff_jacobiThetaPS]
  
  have h_int_eq : ((QseriesFormalization.PartIV.Ch19.qPochInfPS ℤ)^3).coeff n =
      QseriesFormalization.PartIV.Ch19.cubeConvolution n := by
    have := QseriesFormalization.PartIV.Ch19.coeff_qPochInfPS_pow_three_int_eq_cubeConvolution n
    unfold QseriesFormalization.PartIV.Ch19.cubeConvolution
    exact this
  
  have h_map : PowerSeries.map (Int.castRingHom ℂ) ((qPochInfPS ℤ)^3) =
      (qPochInfPS ℂ)^3 := by
    rw [map_pow, map_qPochInfPS]
  have h_cast : ((qPochInfPS ℂ)^3).coeff n =
      (((qPochInfPS ℤ)^3).coeff n : ℂ) := by
    rw [← h_map, PowerSeries.coeff_map]; rfl
  rw [h_cast, h_int_eq, h_int n]

 





theorem qPochInfPS_pow_three_eq_jacobiThetaPS_int :
    (qPochInfPS ℤ) ^ 3 = jacobiThetaPS ℤ := by
  
  
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [map_pow, map_qPochInfPS]
  
  rw [qPochInfPS_pow_three_eq_jacobiThetaPS_complex]
  
  ext n
  rw [PowerSeries.coeff_map, coeff_jacobiThetaPS, coeff_jacobiThetaPS]
  simp

 




theorem qPochInfPS_pow_three_eq_jacobiThetaPS (R : Type*) [CommRing R] :
    (qPochInfPS R) ^ 3 = jacobiThetaPS R := by
  have h_int := qPochInfPS_pow_three_eq_jacobiThetaPS_int
  have h_map_lift := congrArg (PowerSeries.map (Int.castRingHom R)) h_int
  rw [map_pow] at h_map_lift
  rw [map_qPochInfPS] at h_map_lift
  have h_jacobi_map : PowerSeries.map (Int.castRingHom R) (jacobiThetaPS ℤ) =
      jacobiThetaPS R := by
    ext n
    rw [PowerSeries.coeff_map, coeff_jacobiThetaPS, coeff_jacobiThetaPS]
    simp
  rw [h_jacobi_map] at h_map_lift
  exact h_map_lift

 

theorem qPochInfPS_pow_six_eq_jacobiThetaPS_pow_two (R : Type*) [CommRing R] :
    (qPochInfPS R) ^ 6 = (jacobiThetaPS R) ^ 2 := by
  have h_b2 := qPochInfPS_pow_three_eq_jacobiThetaPS R
  calc (qPochInfPS R) ^ 6
      = ((qPochInfPS R) ^ 3) ^ 2 := by ring
    _ = (jacobiThetaPS R) ^ 2 := by rw [h_b2]

end JacobiCubeAnalyticToFormal
end Pending
end QseriesFormalization
end

/- QseriesFormalization.Pending.Chapter17_Ramanujan5Conditional -/
section
namespace QseriesFormalization
namespace PartIV
namespace Ch17

open QseriesFormalization.PartIV.Ch19

 




























theorem ramanujan_5_dvd_p_5n_plus_4_from_b2
    (h_b2 : (qPochInfPS (ZMod 5)) ^ 3 = jacobiThetaPS (ZMod 5)) :
    ∀ n, 5 ∣ QseriesFormalization.Ch01.partitionCount (5 * n + 4) := by
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro n
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  
  
  
  refine ramanujan_from_pochInf_vanishes 5 (by decide) 4 (by decide) ?_ n
  
  intro m
  
  
  have h_pow4 : (qPochInfPS (ZMod 5)) ^ 4 =
      jacobiThetaPS (ZMod 5) * qPochInfPS (ZMod 5) := by
    have : (qPochInfPS (ZMod 5)) ^ 4 = (qPochInfPS (ZMod 5)) ^ 3 * qPochInfPS (ZMod 5) := by
      ring
    rw [this, h_b2]
  rw [show (5 - 1 : ℕ) = 4 from rfl, h_pow4]
  
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  rw [coeff_jacobiThetaPS, coeff_qPochInfPS_eq_pentagonalSign]
  exact QseriesFormalization.PartIV.Ch17.jacobiPentagonal_per_term_zero_mod_5
    i j m hij

 







theorem ramanujan_5_dvd_p_5n_plus_4 :
    ∀ n, 5 ∣ QseriesFormalization.Ch01.partitionCount (5 * n + 4) :=
  ramanujan_5_dvd_p_5n_plus_4_from_b2
    (QseriesFormalization.Pending.JacobiCubeAnalyticToFormal.qPochInfPS_pow_three_eq_jacobiThetaPS (ZMod 5))

 
end Ch17
end PartIV
end QseriesFormalization
end

/- QseriesFormalization.Chapter17_Mod7PerTermAnalysis -/
section
namespace QseriesFormalization
namespace PartIV
namespace Ch17

open QseriesFormalization.PartIV.Ch19

 
theorem triangular_mod_7_in (n : ℕ) :
    (((n * (n + 1) / 2 : ℕ) : ZMod 7)) = 0 ∨
    (((n * (n + 1) / 2 : ℕ) : ZMod 7)) = 1 ∨
    (((n * (n + 1) / 2 : ℕ) : ZMod 7)) = 3 ∨
    (((n * (n + 1) / 2 : ℕ) : ZMod 7)) = 6 := by
  have h2T : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_triangular n
  have h_cast : (2 : ZMod 7) * ((n * (n + 1) / 2 : ℕ) : ZMod 7) =
                ((n : ZMod 7)) * ((n : ZMod 7) + 1) := by
    have h1 : ((2 * (n * (n + 1) / 2) : ℕ) : ZMod 7) =
              ((n * (n + 1) : ℕ) : ZMod 7) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 7) h2T
    push_cast at h1
    exact h1
  have hT_eq : ((n * (n + 1) / 2 : ℕ) : ZMod 7) =
      4 * (((n : ZMod 7)) * ((n : ZMod 7) + 1)) := by
    have h2_inv : (4 : ZMod 7) * 2 = 1 := by decide
    calc ((n * (n + 1) / 2 : ℕ) : ZMod 7)
        = 1 * ((n * (n + 1) / 2 : ℕ) : ZMod 7) := (one_mul _).symm
      _ = (4 * 2) * ((n * (n + 1) / 2 : ℕ) : ZMod 7) := by rw [h2_inv]
      _ = 4 * (2 * ((n * (n + 1) / 2 : ℕ) : ZMod 7)) := by ring
      _ = 4 * ((n : ZMod 7) * ((n : ZMod 7) + 1)) := by rw [h_cast]
  rw [hT_eq]
  obtain ⟨k, hk⟩ : ∃ k : ZMod 7, (n : ZMod 7) = k := ⟨(n : ZMod 7), rfl⟩
  rw [hk]
  fin_cases k <;> decide

 
theorem triangular_index_mod_7_eq_3_of_n_mod_7_eq_6 (n k : ℕ)
    (heq : n = k * (k + 1) / 2) (hn : (n : ZMod 7) = 6) :
    (k : ZMod 7) = 3 := by
  have h2T : 2 * (k * (k + 1) / 2) = k * (k + 1) := two_mul_triangular k
  have h_cast : (2 : ZMod 7) * ((k * (k + 1) / 2 : ℕ) : ZMod 7) =
                ((k : ZMod 7)) * ((k : ZMod 7) + 1) := by
    have h1 : ((2 * (k * (k + 1) / 2) : ℕ) : ZMod 7) =
              ((k * (k + 1) : ℕ) : ZMod 7) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 7) h2T
    push_cast at h1
    exact h1
  rw [← heq] at h_cast
  rw [hn] at h_cast
  have h_kk1 : ((k : ZMod 7)) * ((k : ZMod 7) + 1) = 5 := by
    rw [← h_cast]; decide
  
  have h_check : ∀ k' : ZMod 7, k' * (k' + 1) = 5 → k' = 3 := by decide
  exact h_check (k : ZMod 7) h_kk1

 
theorem jacobiTripleSign_nonzero_mod_7_residue (n : ℕ)
    (h : ((jacobiTripleSign n : ℤ) : ZMod 7) ≠ 0) :
    (n : ZMod 7) = 0 ∨ (n : ZMod 7) = 1 ∨ (n : ZMod 7) = 3 := by
  
  by_cases h_tri : ∃ k ≤ n, n = k * (k + 1) / 2
  · obtain ⟨k, _hkle, hk_eq⟩ := h_tri
    
    have h_T := triangular_mod_7_in k
    rw [← hk_eq] at h_T
    rcases h_T with h0 | h1 | h3 | h6
    · left; exact h0
    · right; left; exact h1
    · right; right; exact h3
    · 
      exfalso
      apply h
      rw [hk_eq, jacobiTripleSign_triangular]
      have hk3 : (k : ZMod 7) = 3 :=
        triangular_index_mod_7_eq_3_of_n_mod_7_eq_6 n k hk_eq h6
      have h_2k1 : ((2 * (k : ZMod 7) + 1)) = 0 := by rw [hk3]; decide
      push_cast
      rw [h_2k1]; ring
  · 
    exfalso
    apply h
    push_neg at h_tri
    rw [jacobiTripleSign_of_not_triangular n h_tri]
    simp

 

theorem jacobiTripleSign_squared_per_term_zero_mod_7 (i j n : ℕ)
    (h_sum : i + j = 7 * n + 5) :
    ((jacobiTripleSign i : ℤ) : ZMod 7) *
      ((jacobiTripleSign j : ℤ) : ZMod 7) = 0 := by
  
  by_contra h_ne
  push_neg at h_ne
  have h_i_ne : ((jacobiTripleSign i : ℤ) : ZMod 7) ≠ 0 := by
    intro h0; apply h_ne; rw [h0]; ring
  have h_j_ne : ((jacobiTripleSign j : ℤ) : ZMod 7) ≠ 0 := by
    intro h0; apply h_ne; rw [h0]; ring
  have h_i_res := jacobiTripleSign_nonzero_mod_7_residue i h_i_ne
  have h_j_res := jacobiTripleSign_nonzero_mod_7_residue j h_j_ne
  
  have h_sum_mod7 : (i : ZMod 7) + (j : ZMod 7) = 5 := by
    have : ((i + j : ℕ) : ZMod 7) = ((7 * n + 5 : ℕ) : ZMod 7) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 7) h_sum
    push_cast at this
    have h7 : ((7 : ℕ) : ZMod 7) = 0 := by decide
    have : (i : ZMod 7) + (j : ZMod 7) = 7 * (n : ZMod 7) + 5 := this
    rw [show ((7 : ZMod 7) * (n : ZMod 7) = 0) from by
      rw [show (7 : ZMod 7) = 0 from by decide]; ring] at this
    rw [zero_add] at this
    exact this
  
  rcases h_i_res with hi | hi | hi <;>
    rcases h_j_res with hj | hj | hj <;>
      (rw [hi, hj] at h_sum_mod7; exact absurd h_sum_mod7 (by decide))


end Ch17
end PartIV
end QseriesFormalization
end

/- QseriesFormalization.Pending.Chapter17_Ramanujan7 -/
section
namespace QseriesFormalization
namespace Pending
namespace Ch17p7

open QseriesFormalization.PartIV.Ch19

 
theorem ramanujan_7_dvd_p_7n_plus_5 :
    ∀ n, 7 ∣ QseriesFormalization.Ch01.partitionCount (7 * n + 5) := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro n
  apply (ZMod.natCast_eq_zero_iff _ 7).mp
  refine ramanujan_from_pochInf_vanishes 7 (by decide) 5 (by decide) ?_ n
  intro m
  rw [show (7 - 1 : ℕ) = 6 from rfl]
  have h_pow6 : (qPochInfPS (ZMod 7)) ^ 6 = (jacobiThetaPS (ZMod 7)) ^ 2 :=
    QseriesFormalization.Pending.JacobiCubeAnalyticToFormal.qPochInfPS_pow_six_eq_jacobiThetaPS_pow_two
      (ZMod 7)
  rw [h_pow6]
  rw [sq, PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  rw [coeff_jacobiThetaPS, coeff_jacobiThetaPS]
  exact QseriesFormalization.PartIV.Ch17.jacobiTripleSign_squared_per_term_zero_mod_7
    i j m hij

 
end Ch17p7
end Pending
end QseriesFormalization
end

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Ramanujan's Partition Congruence mod `7`:
    for all `n : ℕ`, `7 ∣ p(7 n + 5)` (`C ≤ 7`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (7 : ℝ) ∧ ∀ n : ℕ, 7 ∣ Fintype.card (Nat.Partition (7 * n + 5))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (7 : ℝ) := by
  exact ⟨le_rfl, QseriesFormalization.Pending.Ch17p7.ramanujan_7_dvd_p_7n_plus_5⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
