/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22CarmichaelSmallest561Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22CarmichaelSmallest561Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b22-carmichael-smallest-561/ (exclude .lake/) -/

import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Airtight Mathlib-bound spec: `n = 561` is the smallest Carmichael number (composite,
    squarefree, `∀ p prime, p ∣ n → p - 1 ∣ n - 1`), bounded by `n ≤ C` (`C = 561`). -/
def B22CarmichaelSmallest561Bound (C : ℝ) : Prop :=
  let isCarm : ℕ → Prop := fun n =>
    2 ≤ n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1)
  ∃ n : ℕ, isCarm n ∧ (∀ m < n, ¬ isCarm m) ∧ (n : ℝ) ≤ C



private theorem witness_561 :
    ¬ Nat.Prime 561 ∧ Squarefree (561 : ℕ) ∧
      ∀ p : ℕ, p.Prime → p ∣ 561 → (p - 1) ∣ (560 : ℕ) := by
  refine ⟨Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [show (561 : ℕ) = 3*(11*17) by norm_num]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 (11*17))).mpr
      ⟨(show Nat.Prime 3 by norm_num).squarefree,
       (Nat.squarefree_mul (by decide : Nat.Coprime 11 17)).mpr
         ⟨(show Nat.Prime 11 by norm_num).squarefree,(show Nat.Prime 17 by norm_num).squarefree⟩⟩
  · intro p hp hdiv
    have hmem : p ∈ Nat.primeFactors 561 := Nat.mem_primeFactors.mpr ⟨hp,hdiv,by norm_num⟩
    have hf : Nat.primeFactors 561 = {3,11,17} := by
      rw [show (561 : ℕ) = 3*(11*17) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        (show Nat.Prime 3 by norm_num).primeFactors, (show Nat.Prime 11 by norm_num).primeFactors,
        (show Nat.Prime 17 by norm_num).primeFactors]
      decide
    rw [hf] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> norm_num


private def korselt (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p-1) ∣ (n-1)

private theorem reject_2 (n : ℕ) (hlo : 2 ≤ n) (hhi : n < 30) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact hn (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (6-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (10-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (14-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (15-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (21-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (11-1 : ℕ) ∣ (22-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (show ¬ (13-1 : ℕ) ∣ (26-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
private theorem reject_30 (n : ℕ) (hlo : 30 ≤ n) (hhi : n < 58) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (3-1 : ℕ) ∣ (30-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (11-1 : ℕ) ∣ (33-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (show ¬ (17-1 : ℕ) ∣ (34-1) by norm_num) (hdiv 17 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (35-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (19-1 : ℕ) ∣ (38-1) by norm_num) (hdiv 19 (by norm_num) (by norm_num))
  · exact (show ¬ (13-1 : ℕ) ∣ (39-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (42-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (23-1 : ℕ) ∣ (46-1) by norm_num) (hdiv 23 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 7 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (show ¬ (17-1 : ℕ) ∣ (51-1) by norm_num) (hdiv 17 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (55-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (19-1 : ℕ) ∣ (57-1) by norm_num) (hdiv 19 (by norm_num) (by norm_num))
private theorem reject_58 (n : ℕ) (hlo : 58 ≤ n) (hhi : n < 86) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (29-1 : ℕ) ∣ (58-1) by norm_num) (hdiv 29 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (31-1 : ℕ) ∣ (62-1) by norm_num) (hdiv 31 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (13-1 : ℕ) ∣ (65-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (show ¬ (3-1 : ℕ) ∣ (66-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (23-1 : ℕ) ∣ (69-1) by norm_num) (hdiv 23 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (70-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (37-1 : ℕ) ∣ (74-1) by norm_num) (hdiv 37 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (77-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (3-1 : ℕ) ∣ (78-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (41-1 : ℕ) ∣ (82-1) by norm_num) (hdiv 41 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (17-1 : ℕ) ∣ (85-1) by norm_num) (hdiv 17 (by norm_num) (by norm_num))
private theorem reject_86 (n : ℕ) (hlo : 86 ≤ n) (hhi : n < 114) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (43-1 : ℕ) ∣ (86-1) by norm_num) (hdiv 43 (by norm_num) (by norm_num))
  · exact (show ¬ (29-1 : ℕ) ∣ (87-1) by norm_num) (hdiv 29 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (13-1 : ℕ) ∣ (91-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (31-1 : ℕ) ∣ (93-1) by norm_num) (hdiv 31 (by norm_num) (by norm_num))
  · exact (show ¬ (47-1 : ℕ) ∣ (94-1) by norm_num) (hdiv 47 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (95-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 7 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (102-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (105-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (53-1 : ℕ) ∣ (106-1) by norm_num) (hdiv 53 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (110-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (show ¬ (37-1 : ℕ) ∣ (111-1) by norm_num) (hdiv 37 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
private theorem reject_114 (n : ℕ) (hlo : 114 ≤ n) (hhi : n < 142) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (3-1 : ℕ) ∣ (114-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (115-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (59-1 : ℕ) ∣ (118-1) by norm_num) (hdiv 59 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (119-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 11 (by norm_num) (by norm_num)
  · exact (show ¬ (61-1 : ℕ) ∣ (122-1) by norm_num) (hdiv 61 (by norm_num) (by norm_num))
  · exact (show ¬ (41-1 : ℕ) ∣ (123-1) by norm_num) (hdiv 41 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (43-1 : ℕ) ∣ (129-1) by norm_num) (hdiv 43 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (130-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (19-1 : ℕ) ∣ (133-1) by norm_num) (hdiv 19 (by norm_num) (by norm_num))
  · exact (show ¬ (67-1 : ℕ) ∣ (134-1) by norm_num) (hdiv 67 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (138-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (47-1 : ℕ) ∣ (141-1) by norm_num) (hdiv 47 (by norm_num) (by norm_num))
private theorem reject_142 (n : ℕ) (hlo : 142 ≤ n) (hhi : n < 170) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (71-1 : ℕ) ∣ (142-1) by norm_num) (hdiv 71 (by norm_num) (by norm_num))
  · exact (show ¬ (11-1 : ℕ) ∣ (143-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (29-1 : ℕ) ∣ (145-1) by norm_num) (hdiv 29 (by norm_num) (by norm_num))
  · exact (show ¬ (73-1 : ℕ) ∣ (146-1) by norm_num) (hdiv 73 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 7 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (154-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (155-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (79-1 : ℕ) ∣ (158-1) by norm_num) (hdiv 79 (by norm_num) (by norm_num))
  · exact (show ¬ (53-1 : ℕ) ∣ (159-1) by norm_num) (hdiv 53 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (161-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (11-1 : ℕ) ∣ (165-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (show ¬ (83-1 : ℕ) ∣ (166-1) by norm_num) (hdiv 83 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 13 (by norm_num) (by norm_num)
private theorem reject_170 (n : ℕ) (hlo : 170 ≤ n) (hhi : n < 198) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (5-1 : ℕ) ∣ (170-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (174-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (59-1 : ℕ) ∣ (177-1) by norm_num) (hdiv 59 (by norm_num) (by norm_num))
  · exact (show ¬ (89-1 : ℕ) ∣ (178-1) by norm_num) (hdiv 89 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (182-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (61-1 : ℕ) ∣ (183-1) by norm_num) (hdiv 61 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (37-1 : ℕ) ∣ (185-1) by norm_num) (hdiv 37 (by norm_num) (by norm_num))
  · exact (show ¬ (3-1 : ℕ) ∣ (186-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (11-1 : ℕ) ∣ (187-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (190-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (97-1 : ℕ) ∣ (194-1) by norm_num) (hdiv 97 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (195-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
private theorem reject_198 (n : ℕ) (hlo : 198 ≤ n) (hhi : n < 226) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (67-1 : ℕ) ∣ (201-1) by norm_num) (hdiv 67 (by norm_num) (by norm_num))
  · exact (show ¬ (101-1 : ℕ) ∣ (202-1) by norm_num) (hdiv 101 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (203-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (41-1 : ℕ) ∣ (205-1) by norm_num) (hdiv 41 (by norm_num) (by norm_num))
  · exact (show ¬ (103-1 : ℕ) ∣ (206-1) by norm_num) (hdiv 103 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (11-1 : ℕ) ∣ (209-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (show ¬ (3-1 : ℕ) ∣ (210-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (71-1 : ℕ) ∣ (213-1) by norm_num) (hdiv 71 (by norm_num) (by norm_num))
  · exact (show ¬ (107-1 : ℕ) ∣ (214-1) by norm_num) (hdiv 107 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (215-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (31-1 : ℕ) ∣ (217-1) by norm_num) (hdiv 31 (by norm_num) (by norm_num))
  · exact (show ¬ (109-1 : ℕ) ∣ (218-1) by norm_num) (hdiv 109 (by norm_num) (by norm_num))
  · exact (show ¬ (73-1 : ℕ) ∣ (219-1) by norm_num) (hdiv 73 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (13-1 : ℕ) ∣ (221-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (show ¬ (3-1 : ℕ) ∣ (222-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
private theorem reject_226 (n : ℕ) (hlo : 226 ≤ n) (hhi : n < 254) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (113-1 : ℕ) ∣ (226-1) by norm_num) (hdiv 113 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (230-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (231-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (235-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (79-1 : ℕ) ∣ (237-1) by norm_num) (hdiv 79 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (238-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 11 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 7 (by norm_num) (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (246-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (13-1 : ℕ) ∣ (247-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (83-1 : ℕ) ∣ (249-1) by norm_num) (hdiv 83 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (11-1 : ℕ) ∣ (253-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
private theorem reject_254 (n : ℕ) (hlo : 254 ≤ n) (hhi : n < 282) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (127-1 : ℕ) ∣ (254-1) by norm_num) (hdiv 127 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (255-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (258-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (37-1 : ℕ) ∣ (259-1) by norm_num) (hdiv 37 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (131-1 : ℕ) ∣ (262-1) by norm_num) (hdiv 131 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (53-1 : ℕ) ∣ (265-1) by norm_num) (hdiv 53 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (266-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (89-1 : ℕ) ∣ (267-1) by norm_num) (hdiv 89 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (273-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (137-1 : ℕ) ∣ (274-1) by norm_num) (hdiv 137 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (139-1 : ℕ) ∣ (278-1) by norm_num) (hdiv 139 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
private theorem reject_282 (n : ℕ) (hlo : 282 ≤ n) (hhi : n < 310) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (3-1 : ℕ) ∣ (282-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (19-1 : ℕ) ∣ (285-1) by norm_num) (hdiv 19 (by norm_num) (by norm_num))
  · exact (show ¬ (11-1 : ℕ) ∣ (286-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (287-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 17 (by norm_num) (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (290-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (show ¬ (97-1 : ℕ) ∣ (291-1) by norm_num) (hdiv 97 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 7 (by norm_num) (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (295-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (149-1 : ℕ) ∣ (298-1) by norm_num) (hdiv 149 (by norm_num) (by norm_num))
  · exact (show ¬ (13-1 : ℕ) ∣ (299-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (43-1 : ℕ) ∣ (301-1) by norm_num) (hdiv 43 (by norm_num) (by norm_num))
  · exact (show ¬ (151-1 : ℕ) ∣ (302-1) by norm_num) (hdiv 151 (by norm_num) (by norm_num))
  · exact (show ¬ (101-1 : ℕ) ∣ (303-1) by norm_num) (hdiv 101 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (61-1 : ℕ) ∣ (305-1) by norm_num) (hdiv 61 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (103-1 : ℕ) ∣ (309-1) by norm_num) (hdiv 103 (by norm_num) (by norm_num))
private theorem reject_310 (n : ℕ) (hlo : 310 ≤ n) (hhi : n < 338) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (5-1 : ℕ) ∣ (310-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (157-1 : ℕ) ∣ (314-1) by norm_num) (hdiv 157 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (318-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (11-1 : ℕ) ∣ (319-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (107-1 : ℕ) ∣ (321-1) by norm_num) (hdiv 107 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (322-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (17-1 : ℕ) ∣ (323-1) by norm_num) (hdiv 17 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (show ¬ (163-1 : ℕ) ∣ (326-1) by norm_num) (hdiv 163 (by norm_num) (by norm_num))
  · exact (show ¬ (109-1 : ℕ) ∣ (327-1) by norm_num) (hdiv 109 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (329-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (3-1 : ℕ) ∣ (330-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (167-1 : ℕ) ∣ (334-1) by norm_num) (hdiv 167 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (335-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
private theorem reject_338 (n : ℕ) (hlo : 338 ≤ n) (hhi : n < 366) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 13 (by norm_num) (by norm_num)
  · exact (show ¬ (113-1 : ℕ) ∣ (339-1) by norm_num) (hdiv 113 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (31-1 : ℕ) ∣ (341-1) by norm_num) (hdiv 31 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 7 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (23-1 : ℕ) ∣ (345-1) by norm_num) (hdiv 23 (by norm_num) (by norm_num))
  · exact (show ¬ (173-1 : ℕ) ∣ (346-1) by norm_num) (hdiv 173 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (354-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (355-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (357-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (179-1 : ℕ) ∣ (358-1) by norm_num) (hdiv 179 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 19 (by norm_num) (by norm_num)
  · exact (show ¬ (181-1 : ℕ) ∣ (362-1) by norm_num) (hdiv 181 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 11 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (73-1 : ℕ) ∣ (365-1) by norm_num) (hdiv 73 (by norm_num) (by norm_num))
private theorem reject_366 (n : ℕ) (hlo : 366 ≤ n) (hhi : n < 394) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (3-1 : ℕ) ∣ (366-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (370-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (371-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (11-1 : ℕ) ∣ (374-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (13-1 : ℕ) ∣ (377-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (127-1 : ℕ) ∣ (381-1) by norm_num) (hdiv 127 (by norm_num) (by norm_num))
  · exact (show ¬ (191-1 : ℕ) ∣ (382-1) by norm_num) (hdiv 191 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (11-1 : ℕ) ∣ (385-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (show ¬ (193-1 : ℕ) ∣ (386-1) by norm_num) (hdiv 193 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (390-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (17-1 : ℕ) ∣ (391-1) by norm_num) (hdiv 17 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (131-1 : ℕ) ∣ (393-1) by norm_num) (hdiv 131 (by norm_num) (by norm_num))
private theorem reject_394 (n : ℕ) (hlo : 394 ≤ n) (hhi : n < 422) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (197-1 : ℕ) ∣ (394-1) by norm_num) (hdiv 197 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (395-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (199-1 : ℕ) ∣ (398-1) by norm_num) (hdiv 199 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (399-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (402-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (13-1 : ℕ) ∣ (403-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (406-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (11-1 : ℕ) ∣ (407-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (410-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (show ¬ (137-1 : ℕ) ∣ (411-1) by norm_num) (hdiv 137 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (413-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (415-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (139-1 : ℕ) ∣ (417-1) by norm_num) (hdiv 139 (by norm_num) (by norm_num))
  · exact (show ¬ (11-1 : ℕ) ∣ (418-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
private theorem reject_422 (n : ℕ) (hlo : 422 ≤ n) (hhi : n < 450) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (211-1 : ℕ) ∣ (422-1) by norm_num) (hdiv 211 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (426-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (61-1 : ℕ) ∣ (427-1) by norm_num) (hdiv 61 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (11-1 : ℕ) ∣ (429-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (430-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (434-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (435-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (19-1 : ℕ) ∣ (437-1) by norm_num) (hdiv 19 (by norm_num) (by norm_num))
  · exact (show ¬ (3-1 : ℕ) ∣ (438-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (13-1 : ℕ) ∣ (442-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (89-1 : ℕ) ∣ (445-1) by norm_num) (hdiv 89 (by norm_num) (by norm_num))
  · exact (show ¬ (223-1 : ℕ) ∣ (446-1) by norm_num) (hdiv 223 (by norm_num) (by norm_num))
  · exact (show ¬ (149-1 : ℕ) ∣ (447-1) by norm_num) (hdiv 149 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
private theorem reject_450 (n : ℕ) (hlo : 450 ≤ n) (hhi : n < 478) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (41-1 : ℕ) ∣ (451-1) by norm_num) (hdiv 41 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (151-1 : ℕ) ∣ (453-1) by norm_num) (hdiv 151 (by norm_num) (by norm_num))
  · exact (show ¬ (227-1 : ℕ) ∣ (454-1) by norm_num) (hdiv 227 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (455-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (229-1 : ℕ) ∣ (458-1) by norm_num) (hdiv 229 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (462-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (31-1 : ℕ) ∣ (465-1) by norm_num) (hdiv 31 (by norm_num) (by norm_num))
  · exact (show ¬ (233-1 : ℕ) ∣ (466-1) by norm_num) (hdiv 233 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (67-1 : ℕ) ∣ (469-1) by norm_num) (hdiv 67 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (470-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (show ¬ (157-1 : ℕ) ∣ (471-1) by norm_num) (hdiv 157 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (11-1 : ℕ) ∣ (473-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (show ¬ (3-1 : ℕ) ∣ (474-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
private theorem reject_478 (n : ℕ) (hlo : 478 ≤ n) (hhi : n < 506) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (239-1 : ℕ) ∣ (478-1) by norm_num) (hdiv 239 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (37-1 : ℕ) ∣ (481-1) by norm_num) (hdiv 37 (by norm_num) (by norm_num))
  · exact (show ¬ (241-1 : ℕ) ∣ (482-1) by norm_num) (hdiv 241 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (483-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (97-1 : ℕ) ∣ (485-1) by norm_num) (hdiv 97 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (163-1 : ℕ) ∣ (489-1) by norm_num) (hdiv 163 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 7 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (17-1 : ℕ) ∣ (493-1) by norm_num) (hdiv 17 (by norm_num) (by norm_num))
  · exact (show ¬ (13-1 : ℕ) ∣ (494-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (7-1 : ℕ) ∣ (497-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (3-1 : ℕ) ∣ (498-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (167-1 : ℕ) ∣ (501-1) by norm_num) (hdiv 167 (by norm_num) (by norm_num))
  · exact (show ¬ (251-1 : ℕ) ∣ (502-1) by norm_num) (hdiv 251 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (101-1 : ℕ) ∣ (505-1) by norm_num) (hdiv 101 (by norm_num) (by norm_num))
private theorem reject_506 (n : ℕ) (hlo : 506 ≤ n) (hhi : n < 534) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (11-1 : ℕ) ∣ (506-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 13 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (3-1 : ℕ) ∣ (510-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (73-1 : ℕ) ∣ (511-1) by norm_num) (hdiv 73 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (257-1 : ℕ) ∣ (514-1) by norm_num) (hdiv 257 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (515-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (11-1 : ℕ) ∣ (517-1) by norm_num) (hdiv 11 (by norm_num) (by norm_num))
  · exact (show ¬ (7-1 : ℕ) ∣ (518-1) by norm_num) (hdiv 7 (by norm_num) (by norm_num))
  · exact (show ¬ (173-1 : ℕ) ∣ (519-1) by norm_num) (hdiv 173 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (show ¬ (263-1 : ℕ) ∣ (526-1) by norm_num) (hdiv 263 (by norm_num) (by norm_num))
  · exact (show ¬ (17-1 : ℕ) ∣ (527-1) by norm_num) (hdiv 17 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 23 (by norm_num) (by norm_num)
  · exact (show ¬ (5-1 : ℕ) ∣ (530-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (13-1 : ℕ) ∣ (533-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
private theorem reject_534 (n : ℕ) (hlo : 534 ≤ n) (hhi : n < 561) :
    ¬korselt n := by
  rintro ⟨_,hn,hfree,hdiv⟩
  interval_cases n
  · exact (show ¬ (3-1 : ℕ) ∣ (534-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (535-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (179-1 : ℕ) ∣ (537-1) by norm_num) (hdiv 179 (by norm_num) (by norm_num))
  · exact (show ¬ (269-1 : ℕ) ∣ (538-1) by norm_num) (hdiv 269 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 7 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (show ¬ (271-1 : ℕ) ∣ (542-1) by norm_num) (hdiv 271 (by norm_num) (by norm_num))
  · exact (show ¬ (181-1 : ℕ) ∣ (543-1) by norm_num) (hdiv 181 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (109-1 : ℕ) ∣ (545-1) by norm_num) (hdiv 109 (by norm_num) (by norm_num))
  · exact (show ¬ (3-1 : ℕ) ∣ (546-1) by norm_num) (hdiv 3 (by norm_num) (by norm_num))
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 5 (by norm_num) (by norm_num)
  · exact (show ¬ (19-1 : ℕ) ∣ (551-1) by norm_num) (hdiv 19 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact (show ¬ (79-1 : ℕ) ∣ (553-1) by norm_num) (hdiv 79 (by norm_num) (by norm_num))
  · exact (show ¬ (277-1 : ℕ) ∣ (554-1) by norm_num) (hdiv 277 (by norm_num) (by norm_num))
  · exact (show ¬ (5-1 : ℕ) ∣ (555-1) by norm_num) (hdiv 5 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)
  · exact hn (by norm_num)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 3 (by norm_num) (by norm_num)
  · exact (show ¬ (13-1 : ℕ) ∣ (559-1) by norm_num) (hdiv 13 (by norm_num) (by norm_num))
  · exact (Nat.squarefree_iff_prime_squarefree.mp hfree) 2 (by norm_num) (by norm_num)

theorem target_bound : B22CarmichaelSmallest561Bound 561 := by
  refine ⟨561,⟨by norm_num,witness_561.1,witness_561.2.1,witness_561.2.2⟩,?_,by norm_num⟩
  intro m hm
  change ¬korselt m
  by_cases h0 : m < 2
  · exact fun h => by have := h.1; omega

  by_cases h2 : m < 30
  · exact reject_2 m (by omega) h2
  by_cases h30 : m < 58
  · exact reject_30 m (by omega) h30
  by_cases h58 : m < 86
  · exact reject_58 m (by omega) h58
  by_cases h86 : m < 114
  · exact reject_86 m (by omega) h86
  by_cases h114 : m < 142
  · exact reject_114 m (by omega) h114
  by_cases h142 : m < 170
  · exact reject_142 m (by omega) h142
  by_cases h170 : m < 198
  · exact reject_170 m (by omega) h170
  by_cases h198 : m < 226
  · exact reject_198 m (by omega) h198
  by_cases h226 : m < 254
  · exact reject_226 m (by omega) h226
  by_cases h254 : m < 282
  · exact reject_254 m (by omega) h254
  by_cases h282 : m < 310
  · exact reject_282 m (by omega) h282
  by_cases h310 : m < 338
  · exact reject_310 m (by omega) h310
  by_cases h338 : m < 366
  · exact reject_338 m (by omega) h338
  by_cases h366 : m < 394
  · exact reject_366 m (by omega) h366
  by_cases h394 : m < 422
  · exact reject_394 m (by omega) h394
  by_cases h422 : m < 450
  · exact reject_422 m (by omega) h422
  by_cases h450 : m < 478
  · exact reject_450 m (by omega) h450
  by_cases h478 : m < 506
  · exact reject_478 m (by omega) h478
  by_cases h506 : m < 534
  · exact reject_506 m (by omega) h506
  exact reject_534 m (by omega) hm
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
