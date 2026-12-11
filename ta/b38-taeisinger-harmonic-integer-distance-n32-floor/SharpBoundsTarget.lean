/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  private theorem distanceAt {n k : ℕ} {r C : ℝ} (h : (harmonic n : ℝ) = r)
    (hl : C ≤ r - (k : ℝ)) (hu : C ≤ (k : ℝ) + 1 - r) (m : ℕ) :
    C ≤ |(∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ)) - (m : ℝ)| := by
  rw [harmonicReal, h]
  exact gapWindow r C k hl hu m

theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ta/b38-taeisinger-harmonic-integer-distance-n32-floor/ (exclude .lake/) -/

import Mathlib.NumberTheory.Harmonic.Bounds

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

private theorem distanceAt {n k : ℕ} {r C : ℝ} (h : (harmonic n : ℝ) = r)
    (hl : C ≤ r - (k : ℝ)) (hu : C ≤ (k : ℝ) + 1 - r) (m : ℕ) :
    C ≤ |(∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ)) - (m : ℝ)| := by
  rw [harmonicReal, h]
  exact gapWindow r C k hl hu m

theorem target_bound : target_pred (11675421053/2329089562800) := by
  intro n m hn
  rcases hn with ⟨hlo,hhi⟩
  interval_cases n
  · exact distanceAt (r := 3/2) (k := 1) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 11/6) (k := 1) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 25/12) (k := 2) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 137/60) (k := 2) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 49/20) (k := 2) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 363/140) (k := 2) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 761/280) (k := 2) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 7129/2520) (k := 2) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 7381/2520) (k := 2) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 83711/27720) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 86021/27720) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 1145993/360360) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 1171733/360360) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 1195757/360360) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 2436559/720720) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 42142223/12252240) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 14274301/4084080) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 275295799/77597520) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 55835135/15519504) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 18858053/5173168) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 19093197/5173168) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 444316699/118982864) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 1347822955/356948592) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 34052522467/8923714800) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 34395742267/8923714800) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 312536252003/80313433200) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 315404588903/80313433200) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 9227046511387/2329089562800) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 9304682830147/2329089562800) (k := 3) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 290774257297357/72201776446800) (k := 4) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m
  · exact distanceAt (r := 586061125622639/144403552893600) (k := 4) 
      (by norm_num [harmonic, Finset.sum_range_succ]) (by norm_num) (by norm_num) m

#print axioms target_bound

end SharpBounds
