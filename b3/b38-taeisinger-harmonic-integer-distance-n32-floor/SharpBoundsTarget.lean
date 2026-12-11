/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ta/b38-taeisinger-harmonic-integer-distance-n32-floor/ (exclude .lake/) -/

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Taeisinger–Kürschák Non-Integrality Margin min_{2≤n≤32, m∈ℕ} |H_n − m| ≥ C (`min_{2 <= n <= 32, m in N} |sum_{k=1}^n 1/k - m| >= C  (0.00501287... at n = 30: |H_30 - 4|)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n m : ℕ, 2 ≤ n ∧ n ≤ 32 → C ≤ |(((Finset.Icc 1 n).sum (fun k => (1 : ℝ) / (k : ℝ))) - (m : ℝ))|

private theorem harmonicReal (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k:ℝ)) = (harmonic n:ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

private theorem gapWindow (r C : ℝ) (k : ℕ)
    (hl : C ≤ r - (k:ℝ)) (hu : C ≤ (k:ℝ)+1-r) (m : ℕ) : C ≤ |r-(m:ℝ)| := by
  by_cases hm : m ≤ k
  · have h : (m:ℝ) ≤ (k:ℝ) := by exact_mod_cast hm
    exact (show C ≤ r-(m:ℝ) by linarith only [hl,h]).trans (le_abs_self _)
  · have h : (k:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (by omega : k+1 ≤ m)
    exact (show C ≤ -(r-(m:ℝ)) by linarith only [hu,h]).trans (neg_le_abs _)

theorem target_bound : target_pred (11675421053/2329089562800) := by
  intro n m hn
  rcases hn with ⟨hlo,hhi⟩
  interval_cases n
  · have hh : (harmonic 2:ℝ) = 3/2 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 1 (by norm_num) (by norm_num) m
  · have hh : (harmonic 3:ℝ) = 11/6 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 1 (by norm_num) (by norm_num) m
  · have hh : (harmonic 4:ℝ) = 25/12 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 2 (by norm_num) (by norm_num) m
  · have hh : (harmonic 5:ℝ) = 137/60 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 2 (by norm_num) (by norm_num) m
  · have hh : (harmonic 6:ℝ) = 49/20 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 2 (by norm_num) (by norm_num) m
  · have hh : (harmonic 7:ℝ) = 363/140 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 2 (by norm_num) (by norm_num) m
  · have hh : (harmonic 8:ℝ) = 761/280 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 2 (by norm_num) (by norm_num) m
  · have hh : (harmonic 9:ℝ) = 7129/2520 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 2 (by norm_num) (by norm_num) m
  · have hh : (harmonic 10:ℝ) = 7381/2520 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 2 (by norm_num) (by norm_num) m
  · have hh : (harmonic 11:ℝ) = 83711/27720 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 12:ℝ) = 86021/27720 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 13:ℝ) = 1145993/360360 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 14:ℝ) = 1171733/360360 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 15:ℝ) = 1195757/360360 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 16:ℝ) = 2436559/720720 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 17:ℝ) = 42142223/12252240 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 18:ℝ) = 14274301/4084080 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 19:ℝ) = 275295799/77597520 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 20:ℝ) = 55835135/15519504 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 21:ℝ) = 18858053/5173168 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 22:ℝ) = 19093197/5173168 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 23:ℝ) = 444316699/118982864 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 24:ℝ) = 1347822955/356948592 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 25:ℝ) = 34052522467/8923714800 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 26:ℝ) = 34395742267/8923714800 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 27:ℝ) = 312536252003/80313433200 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 28:ℝ) = 315404588903/80313433200 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 29:ℝ) = 9227046511387/2329089562800 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 30:ℝ) = 9304682830147/2329089562800 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 3 (by norm_num) (by norm_num) m
  · have hh : (harmonic 31:ℝ) = 290774257297357/72201776446800 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 4 (by norm_num) (by norm_num) m
  · have hh : (harmonic 32:ℝ) = 586061125622639/144403552893600 := by norm_num [harmonic, Finset.sum_range_succ]
    rw [harmonicReal, hh]
    exact gapWindow _ _ 4 (by norm_num) (by norm_num) m

#print axioms target_bound

end SharpBounds
