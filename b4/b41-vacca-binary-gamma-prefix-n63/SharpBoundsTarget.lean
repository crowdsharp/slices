/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/va/b41-vacca-binary-gamma-prefix-n63/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Vacca's Binary Rational Series Prefix ∑_{n=1}^{63} (−1)^n ⌊log₂ n⌋ / n ≥ C for γ (`sum_{n=1..63} (-1)^n * floor(log_2(n)) / n >= C  (1/2 = 0.50 -> sharp 0.52214165...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 63).sum (fun n => ((-1 : ℝ) ^ n) * ((Nat.log 2 n : ℕ) : ℝ) / (n : ℝ))))

private theorem vacInterval : Finset.Icc (1:ℕ) 63 = Finset.Ico 1 64 := by
  ext n
  simp only [Finset.mem_Icc,Finset.mem_Ico]
  omega

theorem target_bound : target_pred (5415006898610558271900391/10370762141252826907994400) := by
  have log1 : Nat.log 2 1 = 0 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log2 : Nat.log 2 2 = 1 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log3 : Nat.log 2 3 = 1 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log4 : Nat.log 2 4 = 2 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log5 : Nat.log 2 5 = 2 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log6 : Nat.log 2 6 = 2 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log7 : Nat.log 2 7 = 2 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log8 : Nat.log 2 8 = 3 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log9 : Nat.log 2 9 = 3 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log10 : Nat.log 2 10 = 3 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log11 : Nat.log 2 11 = 3 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log12 : Nat.log 2 12 = 3 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log13 : Nat.log 2 13 = 3 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log14 : Nat.log 2 14 = 3 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log15 : Nat.log 2 15 = 3 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log16 : Nat.log 2 16 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log17 : Nat.log 2 17 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log18 : Nat.log 2 18 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log19 : Nat.log 2 19 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log20 : Nat.log 2 20 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log21 : Nat.log 2 21 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log22 : Nat.log 2 22 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log23 : Nat.log 2 23 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log24 : Nat.log 2 24 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log25 : Nat.log 2 25 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log26 : Nat.log 2 26 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log27 : Nat.log 2 27 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log28 : Nat.log 2 28 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log29 : Nat.log 2 29 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log30 : Nat.log 2 30 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log31 : Nat.log 2 31 = 4 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log32 : Nat.log 2 32 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log33 : Nat.log 2 33 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log34 : Nat.log 2 34 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log35 : Nat.log 2 35 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log36 : Nat.log 2 36 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log37 : Nat.log 2 37 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log38 : Nat.log 2 38 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log39 : Nat.log 2 39 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log40 : Nat.log 2 40 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log41 : Nat.log 2 41 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log42 : Nat.log 2 42 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log43 : Nat.log 2 43 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log44 : Nat.log 2 44 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log45 : Nat.log 2 45 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log46 : Nat.log 2 46 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log47 : Nat.log 2 47 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log48 : Nat.log 2 48 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log49 : Nat.log 2 49 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log50 : Nat.log 2 50 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log51 : Nat.log 2 51 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log52 : Nat.log 2 52 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log53 : Nat.log 2 53 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log54 : Nat.log 2 54 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log55 : Nat.log 2 55 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log56 : Nat.log 2 56 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log57 : Nat.log 2 57 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log58 : Nat.log 2 58 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log59 : Nat.log 2 59 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log60 : Nat.log 2 60 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log61 : Nat.log 2 61 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log62 : Nat.log 2 62 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  have log63 : Nat.log 2 63 = 5 := (Nat.log_eq_iff (Or.inr ⟨by decide,by decide⟩)).2 ⟨by decide,by decide⟩
  unfold target_pred
  rw [vacInterval,Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ,log1,log2,log3,log4,log5,log6,log7,log8,log9,log10,log11,log12,log13,log14,log15,log16,log17,log18,log19,log20,log21,log22,log23,log24,log25,log26,log27,log28,log29,log30,log31,log32,log33,log34,log35,log36,log37,log38,log39,log40,log41,log42,log43,log44,log45,log46,log47,log48,log49,log50,log51,log52,log53,log54,log55,log56,log57,log58,log59,log60,log61,log62,log63]

#print axioms target_bound

end SharpBounds
