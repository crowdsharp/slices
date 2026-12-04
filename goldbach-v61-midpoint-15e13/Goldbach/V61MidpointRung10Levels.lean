import Goldbach.Rung10Level250
import Goldbach.RationalNormalizedJ

/-! Exact normalized Selberg sums for the split Richert prime window. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
noncomputable section

namespace Goldbach.MidpointSift.Rung10Extended
open ArithmeticSupports SelbergCounting LogDP LogGridDP
open SourcePower.Rung10

open scoped BigOperators

private def jListNumerator : List ℕ → ℕ → ℕ
  | [], W => if 1 ≤ W then 1 else 0
  | p :: ps, W => if W = 0 then 0 else
      (p-2) * jListNumerator ps W + 2 * jListNumerator ps (W/p)

private theorem normalizedJ_at_nat_div (P : Finset ℕ) (W p : ℕ) (hp : 0 < p) :
    normalizedJ P ((W : ℝ)/(p : ℝ)) = normalizedJ P ((W/p : ℕ) : ℝ) := by
  unfold normalizedJ supportSum
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  have e : (∏ q ∈ d, (q : ℝ)) ≤ (W : ℝ)/(p : ℝ) ↔
      (∏ q ∈ d, (q : ℝ)) ≤ ((W/p : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ)<p), ← Nat.cast_prod,
      ← Nat.cast_mul, Nat.cast_le, Nat.cast_le, Nat.le_div_iff_mul_le hp]
  by_cases h : (∏ q ∈ d, (q : ℝ)) ≤ (W : ℝ)/(p : ℝ)
  · rw [if_pos h, if_pos (e.mp h)]
  · rw [if_neg h, if_neg (fun hn => h (e.mpr hn))]

private theorem normalizedJ_at_zero (P : Finset ℕ) (hP : ∀ p ∈ P, 3 ≤ p) :
    normalizedJ P 0 = 0 := by
  unfold normalizedJ supportSum
  have h : (∑ d ∈ P.powerset,
      if (∏ p ∈ d, (p : ℝ)) ≤ 0 then ∏ p ∈ d, jWeight p else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have hp : (0 : ℝ) < ∏ p ∈ d, (p : ℝ) := Finset.prod_pos (fun p hp => by
      have h := hP p (Finset.mem_powerset.mp hd hp)
      exact_mod_cast (show 0 < p by omega))
    rw [if_neg (not_le_of_gt hp)]
  rw [h, mul_zero]

private theorem normalizedJ_eq_nat_fraction {ps : List ℕ} (hnd : ps.Nodup)
    (hP : ∀ p ∈ ps, 3 ≤ p) (W : ℕ) :
    normalizedJ ps.toFinset W = (jListNumerator ps W : ℝ) / (ps.prod : ℝ) := by
  induction ps generalizing W with
  | nil =>
    by_cases h : 1 ≤ W
    · have hR : (1 : ℝ) ≤ W := by exact_mod_cast h
      simp [jListNumerator, h, normalizedJ, sieveDensity, supportSum, hR]
    · have hR : ¬ (1 : ℝ) ≤ W := by exact_mod_cast h
      simp [jListNumerator, h, normalizedJ, sieveDensity, supportSum, hR]
  | cons p ps ih =>
    have h3 := hP p (by simp)
    have hp : 0 < p := by omega
    have hpR : (0 : ℝ)<p := by exact_mod_cast hp
    have hpnot : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp hnd).1
    have hps : ∀ q ∈ ps, 3 ≤ q := fun q hq => hP q (List.mem_cons_of_mem p hq)
    have hprod : (ps.prod : ℝ) ≠ 0 := by
      have h : 0 < ∏ q ∈ ps.toFinset, q := Finset.prod_pos (fun q hq => by
        have := hps q (List.mem_toFinset.mp hq)
        omega)
      have h' : 0 < ps.prod := by
        simpa [List.prod_toFinset _ (List.nodup_cons.mp hnd).2] using h
      exact_mod_cast h'.ne'
    by_cases hW : W = 0
    · subst W
      rw [Nat.cast_zero, normalizedJ_at_zero _ (by simpa using hP)]
      simp [jListNumerator]
    · simp only [List.toFinset_cons]
      have hrecur :
          normalizedJ (insert p ps.toFinset) (W : ℝ) =
            (1-2/(p : ℝ))*normalizedJ ps.toFinset W +
              (2/(p : ℝ))*normalizedJ ps.toFinset ((W : ℝ)/(p : ℝ)) := by
        rw [normalizedJ_insert hpnot h3]
        unfold normalizedJ
        ring
      rw [hrecur, normalizedJ_at_nat_div _ _ _ hp,
        ih (List.nodup_cons.mp hnd).2 hps W, ih (List.nodup_cons.mp hnd).2 hps (W/p)]
      simp only [jListNumerator, if_neg hW, List.prod_cons, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub (show 2≤p by omega), Nat.cast_ofNat]
      field_simp [hpR.ne', hprod]

private theorem common_denominator : primes.prod = 102481630431415235 := by
  decide +kernel

private theorem rung10_fraction (W : ℕ) :
    normalizedJ primes.toFinset W = (jListNumerator primes W : ℝ) / 102481630431415235 := by
  rw [normalizedJ_eq_nat_fraction primes_nodup (fun p hp => by
    have hh := (primes_valid p (List.mem_toFinset.mpr hp)).2
    omega), common_denominator]
  rfl

theorem level325 :
    levelRootMass primes.toFinset 325 = 151 ∧
    (733/1000 : ℝ) ≤ normalizedJ primes.toFinset (325 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 325 = 75126398728728375 := by decide +kernel
    rw [rung10_fraction 325, h]
    norm_num

theorem level455 :
    levelRootMass primes.toFinset 455 = 199 ∧
    (765/1000 : ℝ) ≤ normalizedJ primes.toFinset (455 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 455 = 78495517032485175 := by decide +kernel
    rw [rung10_fraction 455, h]
    norm_num

theorem level3000 :
    levelRootMass primes.toFinset 3000 = 755 ∧
    (886/1000 : ℝ) ≤ normalizedJ primes.toFinset (3000 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 3000 = 90882096656415075 := by decide +kernel
    rw [rung10_fraction 3000, h]
    norm_num

theorem level4000 :
    levelRootMass primes.toFinset 4000 = 923 ∧
    (9/10 : ℝ) ≤ normalizedJ primes.toFinset (4000 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 4000 = 92263694153024475 := by decide +kernel
    rw [rung10_fraction 4000, h]
    norm_num

theorem level6000 :
    levelRootMass primes.toFinset 6000 = 1203 ∧
    (915/1000 : ℝ) ≤ normalizedJ primes.toFinset (6000 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 6000 = 93854402985943395 := by decide +kernel
    rw [rung10_fraction 6000, h]
    norm_num

theorem level6545 :
    levelRootMass primes.toFinset 6545 = 1283 ∧
    (91953/100000 : ℝ) ≤ normalizedJ primes.toFinset (6545 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 6545 = 94235597051242995 := by decide +kernel
    rw [rung10_fraction 6545, h]
    norm_num

theorem level_error (N L W m r : ℕ) (hm : 0 < m) (hL : m ≤ L)
    (hW : 1 ≤ W) (hweight : levelRootMass primes.toFinset W ≤ r) :
    (goldbachUpsilon N primes.toFinset W)^2 / ((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      ((r : ℝ)^2) / ((m : ℝ) * (155003625/1013004019)) := by
  exact cutoff_deletion_error_uniform N L W m r primes_valid hm hL hW
    (by norm_num : (0 : ℝ) < 155003625/1013004019) (density_lower N) hweight

theorem level7735 :
    levelRootMass primes.toFinset 7735 = 1451 ∧
    (92617/100000 : ℝ) ≤ normalizedJ primes.toFinset (7735 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 7735 = 94915600730149995 := by decide +kernel
    rw [rung10_fraction 7735, h]
    norm_num

theorem level665 :
    levelRootMass primes.toFinset 665 = 259 ∧
    (79162/100000 : ℝ) ≤ normalizedJ primes.toFinset (665 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 665 = 81127238673053475 := by decide +kernel
    rw [rung10_fraction 665, h]
    norm_num

theorem level8855 :
    levelRootMass primes.toFinset 8855 = 1579 ∧
    (93066/100000 : ℝ) ≤ normalizedJ primes.toFinset (8855 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 8855 = 95375662589195595 := by decide +kernel
    rw [rung10_fraction 8855, h]
    norm_num

theorem level8897 :
    levelRootMass primes.toFinset 8897 = 1587 ∧
    (93087/100000 : ℝ) ≤ normalizedJ primes.toFinset (8897 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 8897 = 95397846294662595 := by decide +kernel
    rw [rung10_fraction 8897, h]
    norm_num

theorem level11305 :
    levelRootMass primes.toFinset 11305 = 1819 ∧
    (93707/100000 : ℝ) ≤ normalizedJ primes.toFinset (11305 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 11305 = 96033302160407595 := by decide +kernel
    rw [rung10_fraction 11305, h]
    norm_num

theorem level805 :
    levelRootMass primes.toFinset 805 = 303 ∧
    (80661/100000 : ℝ) ≤ normalizedJ primes.toFinset (805 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 805 = 82663660030771575 := by decide +kernel
    rw [rung10_fraction 805, h]
    norm_num

theorem level1105 :
    levelRootMass primes.toFinset 1105 = 383 ∧
    (82913/100000 : ℝ) ≤ normalizedJ primes.toFinset (1105 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 1105 = 84971341111780575 := by decide +kernel
    rw [rung10_fraction 1105, h]
    norm_num

theorem level1729 :
    levelRootMass primes.toFinset 1729 = 531 ∧
    (85916/100000 : ℝ) ≤ normalizedJ primes.toFinset (1729 : ℕ) := by
  constructor
  · decide +kernel
  · have h : jListNumerator primes 1729 = 88048396399473675 := by decide +kernel
    rw [rung10_fraction 1729, h]
    norm_num

end Goldbach.MidpointSift.Rung10Extended
