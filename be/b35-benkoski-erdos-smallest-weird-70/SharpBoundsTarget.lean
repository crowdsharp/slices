import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b35-benkoski-erdos-smallest-weird-70/ (exclude .lake/) -/


namespace SharpBounds

/-- Benkoski–Erdős (1974) Exact Smallest Weird Number n = 70 (Abundant Yet No Subset of Proper Divisors Sums to n) (`min {n >= 1 : sigma(n) > 2*n and forall S subset properDivisors(n), sum S != n} = C = 70`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → (n : ℝ) < C → 2 * n < ArithmeticFunction.sigma 1 n → ∃ S ⊆ n.properDivisors, S.sum id = n) ∧ ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ C ∧ 2 * n < ArithmeticFunction.sigma 1 n ∧ ∀ S ⊆ n.properDivisors, S.sum id ≠ n

set_option maxRecDepth 5000

open Finset ArithmeticFunction

private def divisorTotal (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => divisorTotal n k + if n % (k+1)=0 then k+1 else 0

private theorem divisorTotal_sum (n k : ℕ) :
    divisorTotal n k = ∑ d ∈ Icc 1 k, if d ∣ n then d else 0 := by
  induction k with
  | zero => norm_num [divisorTotal]
  | succ k ih =>
    rw [divisorTotal, sum_Icc_succ_top (by omega), ih]
    simp only [Nat.dvd_iff_mod_eq_zero]

private theorem divisorTotal_filter (n : ℕ) :
    divisorTotal n n = ((Icc 1 n).filter (fun d => d ∣ n)).sum id := by
  rw [divisorTotal_sum, sum_filter]
  rfl

private theorem divisors_as_filter {n : ℕ} (hn : 0 < n) :
    n.divisors = (Icc 1 n).filter (fun d => d ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,(Nat.le_of_dvd hn h.1)⟩,h.1⟩,
    fun h => ⟨h.2,hn.ne'⟩⟩

private theorem divisorTotal_divisors {n : ℕ} (hn : 0 < n) :
    divisorTotal n n = n.divisors.sum id := by rw [divisors_as_filter hn, divisorTotal_filter]

private theorem proper_as_filter (n : ℕ) :
    n.properDivisors = (Icc 1 (n-1)).filter (fun d => d ∣ n) := by
  ext d
  simp only [Nat.mem_properDivisors, mem_filter, mem_Icc]
  constructor
  · intro h
    have hn : 0 < n := by omega
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,by omega⟩,h.1⟩
  · intro h
    have hn : n ≠ 0 := by omega
    exact ⟨h.2,by omega⟩

private theorem no_weird_subset {n gap : ℕ}
    (hP : n.properDivisors.sum id = n+gap) (L : Finset ℕ)
    (hL : ∀ d ∈ n.properDivisors, d ≤ gap → d ∈ L)
    (hSmall : L.sum id < gap) :
    ∀ S ⊆ n.properDivisors, S.sum id ≠ n := by
  intro S hS hEq
  have hh := sum_sdiff (f := id) hS
  change (n.properDivisors \ S).sum id + S.sum id = n.properDivisors.sum id at hh
  rw [hP,hEq] at hh
  have hgap : (n.properDivisors \ S).sum id = gap := by omega
  have hsub : n.properDivisors \ S ⊆ L := by
    intro d hd
    apply hL d (mem_sdiff.mp hd).1
    rw [← hgap]
    exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
  have h := sum_le_sum_of_subset_of_nonneg (f := id) hsub (fun _ _ _ => Nat.zero_le _)
  change (n.properDivisors \ S).sum id ≤ L.sum id at h
  rw [hgap] at h
  omega

theorem target_bound : target_pred (70) := by
  constructor
  · intro n hn H hab
    have hlt : n < 70 := by exact_mod_cast H
    rw [sigma_one_apply] at hab
    change 2*n < n.divisors.sum id at hab
    rw [← divisorTotal_divisors hn] at hab
    interval_cases n
    · exact ((by decide +kernel : ¬ 2*1 < divisorTotal 1 1) hab).elim
    · exact ((by decide +kernel : ¬ 2*2 < divisorTotal 2 2) hab).elim
    · exact ((by decide +kernel : ¬ 2*3 < divisorTotal 3 3) hab).elim
    · exact ((by decide +kernel : ¬ 2*4 < divisorTotal 4 4) hab).elim
    · exact ((by decide +kernel : ¬ 2*5 < divisorTotal 5 5) hab).elim
    · exact ((by decide +kernel : ¬ 2*6 < divisorTotal 6 6) hab).elim
    · exact ((by decide +kernel : ¬ 2*7 < divisorTotal 7 7) hab).elim
    · exact ((by decide +kernel : ¬ 2*8 < divisorTotal 8 8) hab).elim
    · exact ((by decide +kernel : ¬ 2*9 < divisorTotal 9 9) hab).elim
    · exact ((by decide +kernel : ¬ 2*10 < divisorTotal 10 10) hab).elim
    · exact ((by decide +kernel : ¬ 2*11 < divisorTotal 11 11) hab).elim
    · refine ⟨{2,4,6}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*13 < divisorTotal 13 13) hab).elim
    · exact ((by decide +kernel : ¬ 2*14 < divisorTotal 14 14) hab).elim
    · exact ((by decide +kernel : ¬ 2*15 < divisorTotal 15 15) hab).elim
    · exact ((by decide +kernel : ¬ 2*16 < divisorTotal 16 16) hab).elim
    · exact ((by decide +kernel : ¬ 2*17 < divisorTotal 17 17) hab).elim
    · refine ⟨{3,6,9}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*19 < divisorTotal 19 19) hab).elim
    · refine ⟨{1,4,5,10}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*21 < divisorTotal 21 21) hab).elim
    · exact ((by decide +kernel : ¬ 2*22 < divisorTotal 22 22) hab).elim
    · exact ((by decide +kernel : ¬ 2*23 < divisorTotal 23 23) hab).elim
    · refine ⟨{4,8,12}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*25 < divisorTotal 25 25) hab).elim
    · exact ((by decide +kernel : ¬ 2*26 < divisorTotal 26 26) hab).elim
    · exact ((by decide +kernel : ¬ 2*27 < divisorTotal 27 27) hab).elim
    · exact ((by decide +kernel : ¬ 2*28 < divisorTotal 28 28) hab).elim
    · exact ((by decide +kernel : ¬ 2*29 < divisorTotal 29 29) hab).elim
    · refine ⟨{5,10,15}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*31 < divisorTotal 31 31) hab).elim
    · exact ((by decide +kernel : ¬ 2*32 < divisorTotal 32 32) hab).elim
    · exact ((by decide +kernel : ¬ 2*33 < divisorTotal 33 33) hab).elim
    · exact ((by decide +kernel : ¬ 2*34 < divisorTotal 34 34) hab).elim
    · exact ((by decide +kernel : ¬ 2*35 < divisorTotal 35 35) hab).elim
    · refine ⟨{6,12,18}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*37 < divisorTotal 37 37) hab).elim
    · exact ((by decide +kernel : ¬ 2*38 < divisorTotal 38 38) hab).elim
    · exact ((by decide +kernel : ¬ 2*39 < divisorTotal 39 39) hab).elim
    · refine ⟨{2,8,10,20}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*41 < divisorTotal 41 41) hab).elim
    · refine ⟨{7,14,21}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*43 < divisorTotal 43 43) hab).elim
    · exact ((by decide +kernel : ¬ 2*44 < divisorTotal 44 44) hab).elim
    · exact ((by decide +kernel : ¬ 2*45 < divisorTotal 45 45) hab).elim
    · exact ((by decide +kernel : ¬ 2*46 < divisorTotal 46 46) hab).elim
    · exact ((by decide +kernel : ¬ 2*47 < divisorTotal 47 47) hab).elim
    · refine ⟨{8,16,24}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*49 < divisorTotal 49 49) hab).elim
    · exact ((by decide +kernel : ¬ 2*50 < divisorTotal 50 50) hab).elim
    · exact ((by decide +kernel : ¬ 2*51 < divisorTotal 51 51) hab).elim
    · exact ((by decide +kernel : ¬ 2*52 < divisorTotal 52 52) hab).elim
    · exact ((by decide +kernel : ¬ 2*53 < divisorTotal 53 53) hab).elim
    · refine ⟨{9,18,27}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*55 < divisorTotal 55 55) hab).elim
    · refine ⟨{2,4,8,14,28}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*57 < divisorTotal 57 57) hab).elim
    · exact ((by decide +kernel : ¬ 2*58 < divisorTotal 58 58) hab).elim
    · exact ((by decide +kernel : ¬ 2*59 < divisorTotal 59 59) hab).elim
    · refine ⟨{10,20,30}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*61 < divisorTotal 61 61) hab).elim
    · exact ((by decide +kernel : ¬ 2*62 < divisorTotal 62 62) hab).elim
    · exact ((by decide +kernel : ¬ 2*63 < divisorTotal 63 63) hab).elim
    · exact ((by decide +kernel : ¬ 2*64 < divisorTotal 64 64) hab).elim
    · exact ((by decide +kernel : ¬ 2*65 < divisorTotal 65 65) hab).elim
    · refine ⟨{11,22,33}, ?_, by decide⟩
      rw [proper_as_filter]
      decide +kernel
    · exact ((by decide +kernel : ¬ 2*67 < divisorTotal 67 67) hab).elim
    · exact ((by decide +kernel : ¬ 2*68 < divisorTotal 68 68) hab).elim
    · exact ((by decide +kernel : ¬ 2*69 < divisorTotal 69 69) hab).elim
  · refine ⟨70,by decide,by norm_num,?_,?_⟩
    · rw [sigma_one_apply]
      change 2*70 < (70:ℕ).divisors.sum id
      rw [← divisorTotal_divisors (by decide : 0 < 70)]
      decide +kernel
    · have hσ : (70:ℕ).properDivisors.sum id = 70+4 := by
        have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 70)
        change (70:ℕ).divisors.sum id = (70:ℕ).properDivisors.sum id+70 at h
        rw [← divisorTotal_divisors (by decide : 0 < 70)] at h
        have hh : divisorTotal 70 70 = 144 := rfl
        omega
      refine no_weird_subset hσ {1,2} ?_ (by decide)
      intro d hd hd4
      obtain ⟨hdiv,hlt⟩ := Nat.mem_properDivisors.mp hd
      have hd0 := Nat.pos_of_dvd_of_pos hdiv (by decide : 0 < 70)
      interval_cases d <;> norm_num at hdiv <;> norm_num [mem_insert,mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
