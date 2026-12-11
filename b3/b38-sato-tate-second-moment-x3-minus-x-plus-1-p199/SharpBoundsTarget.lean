/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/b38-sato-tate-second-moment-x3-minus-x-plus-1-p199/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Empirical Sato–Tate Second Moment (1/44) ∑_{5≤p≤199} a_p(E)² / p ≤ C on E : y² = x³ − x + 1 (`(1 / #{5<=p<=199 prime}) * sum_{5<=p<=199 prime} a_p(y^2=x^3-x+1)^2 / p <= C  (0.951175... vs asymptotic 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 5 199).filter Nat.Prime).sum (fun p => (((((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2 ^ 2 + xy.1) % p = (xy.1 ^ 3 + 1) % p)).card : ℝ) - (p : ℝ)) ^ 2) / (p : ℝ)))) ≤ C * ((((Finset.Icc 5 199).filter Nat.Prime).card : ℕ) : ℝ)

private theorem sum_range_list (p : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.range p, f x) = ((List.range p).map f).sum := rfl

private def listCount (p : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] : ℕ :=
  ((List.range p).map (fun x => ((List.range p).map (fun y => if P x y then 1 else 0)).sum)).sum

private theorem card_product_filter (p : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (((Finset.range p ×ˢ Finset.range p).filter (fun xy => P xy.1 xy.2)).card) =
      listCount p P := by
  refine (Finset.sum_boole (R := ℕ) (fun xy : ℕ × ℕ => P xy.1 xy.2) _).symm.trans ?_
  simp only [Finset.sum_product, sum_range_list, listCount]

private theorem range_eq_Icc (p : ℕ) (hp : 0 < p) : Finset.range p = Finset.Icc 0 (p - 1) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
  omega

private def pointCount (p : ℕ) : ℕ := listCount p (fun x y => (y ^ 2 + x) % p = (x ^ 3 + 1) % p)

private theorem pointCount_eq (p : ℕ) :
    pointCount p =
      ((Finset.range p ×ˢ Finset.range p).filter
        (fun pt => (pt.2 ^ 2 + pt.1) % p = (pt.1 ^ 3 + 1) % p)).card := by
  exact (card_product_filter p _).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem target_bound : target_pred (138880807935038374535163622633995856374599750655634554024875265862102396233/146009730904742611058180960138798633342692624571700185979155580705024914015) := by
  have hp : (Finset.Icc 5 199).filter Nat.Prime =
      ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by decide
  have hp5 : pointCount 5 = 7 := by decide
  have hp7 : pointCount 7 = 11 := by decide
  have hp11 : pointCount 11 = 9 := by decide
  have hp13 : pointCount 13 = 18 := by decide
  have hp17 : pointCount 17 = 13 := by decide
  have hp19 : pointCount 19 = 21 := by decide
  have hp23 : pointCount 23 = 22 := by decide
  have hp29 : pointCount 29 = 36 := by decide
  have hp31 : pointCount 31 = 34 := by decide
  have hp37 : pointCount 37 = 35 := by decide
  have hp41 : pointCount 41 = 50 := by decide
  have hp43 : pointCount 43 = 51 := by decide
  have hp47 : pointCount 47 = 38 := by decide
  have hp53 : pointCount 53 = 51 := by decide
  have hp59 : pointCount 59 = 59 := by decide
  have hp61 : pointCount 61 = 63 := by decide
  have hp67 : pointCount 67 = 53 := by decide
  have hp71 : pointCount 71 = 74 := by decide
  have hp73 : pointCount 73 = 76 := by decide
  have hp79 : pointCount 79 = 85 := by decide
  have hp83 : pointCount 83 = 75 := by decide
  have hp89 : pointCount 89 = 77 := by decide
  have hp97 : pointCount 97 = 97 := by decide
  have hp101 : pointCount 101 = 99 := by decide
  have hp103 : pointCount 103 = 111 := by decide
  have hp107 : pointCount 107 = 105 := by decide
  have hp109 : pointCount 109 = 109 := by decide
  have hp113 : pointCount 113 = 133 := by decide
  have hp127 : pointCount 127 = 144 := by decide
  have hp131 : pointCount 131 = 146 := by decide
  have hp137 : pointCount 137 = 149 := by decide
  have hp139 : pointCount 139 = 140 := by decide
  have hp149 : pointCount 149 = 135 := by decide
  have hp151 : pointCount 151 = 138 := by decide
  have hp157 : pointCount 157 = 157 := by decide
  have hp163 : pointCount 163 = 168 := by decide
  have hp167 : pointCount 167 = 175 := by decide
  have hp173 : pointCount 173 = 191 := by decide
  have hp179 : pointCount 179 = 204 := by decide
  have hp181 : pointCount 181 = 163 := by decide
  have hp191 : pointCount 191 = 189 := by decide
  have hp193 : pointCount 193 = 176 := by decide
  have hp197 : pointCount 197 = 188 := by decide
  have hp199 : pointCount 199 = 209 := by decide
  unfold target_pred
  rw [hp]
  simp only [← pointCount_eq]
  norm_num [Finset.sum_insert, Finset.card_insert_of_notMem, hp5, hp7, hp11, hp13, hp17, hp19, hp23, hp29, hp31, hp37, hp41, hp43, hp47, hp53, hp59, hp61, hp67, hp71, hp73, hp79, hp83, hp89, hp97, hp101, hp103, hp107, hp109, hp113, hp127, hp131, hp137, hp139, hp149, hp151, hp157, hp163, hp167, hp173, hp179, hp181, hp191, hp193, hp197, hp199]

#print axioms target_bound

end SharpBounds
