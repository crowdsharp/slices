import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.GCD

set_option maxHeartbeats 400000

/- Witness triples from the classical Fermat–Catalan list, checked over the naturals below. Source: https://mathworld.wolfram.com/Fermat-CatalanConjecture.html -/

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24BealFermatCatalan10SolutionsBound (K : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24BealFermatCatalan10SolutionsBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b24-beal-fermat-catalan-10-solutions/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least `K` distinct coprime ordered power triples `(A, B, C)`
    (`1 ≤ A ≤ B`, `A + B = C`, `Nat.Coprime A B`) representable as `a^x + b^y = c^z` in the
    hyperbolic regime `1/x + 1/y + 1/z < 1` (`K = 10` known solutions; counting distinct triples
    `(A, B, C)` prevents repeating `1^x + 2^3 = 3^2` across `x ≥ 7` or swapping `A` and `B`). -/
def B24BealFermatCatalan10SolutionsBound (K : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ × ℕ),
    K ≤ (S.card : ℝ) ∧
    ∀ t ∈ S, let (A, B, C) := t
      1 ≤ A ∧ A ≤ B ∧ A + B = C ∧ Nat.Coprime A B ∧
      ∃ (a b c x y z : ℕ),
        1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧
        a ^ x = A ∧ b ^ y = B ∧ c ^ z = C ∧
        (1 : ℚ) / x + 1 / y + 1 / z < 1

theorem target_bound : B24BealFermatCatalan10SolutionsBound (10) := by
  let S : Finset (ℕ × ℕ × ℕ) :=
    {(1,8,9), (32,49,81), (169,343,512), (128,4913,5041), (243,14641,14884), (410338673,443688652450511,443689062789184), (2827145944,4899400744681,4902227890625), (794537372728,234466010672089,235260548044817), (11688200277601,890888060733048,902576261010649), (1406408618241,2399506333156,3805914951397)}
  refine ⟨S, ?_, ?_⟩
  · have h : S.card = 10 := by decide
    rw [h]
    norm_num
  · intro t ht
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime],
        1,2,3,7,3,2,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime],
        2,7,3,5,2,4,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime],
        13,7,2,2,3,9,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime],
        2,17,71,7,3,2,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime],
        3,11,122,5,4,2,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime],
        17,76271,21063928,7,3,2,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime],
        1414,2213459,65,3,2,7,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime],
        9262,15312283,113,3,2,7,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime],
        43,96222,30042907,8,3,2,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime],
        33,1549034,15613,8,2,3,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
