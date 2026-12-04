import TwinJacobsthal.Pass164HeightBudget
import TwinJacobsthal.Pass163ConcreteSchedule

namespace TwinJacobsthal.Pass164
open Pass163
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem checked_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

private def noSelect0 (t : ℕ) : Bool := !(unpackSelected carry0 (t-2745))

private theorem no_select_0_2745 : Holds noSelect0 2745 2809 :=
  checked_block (a:=2745) (n:=64) (by decide +kernel)

private theorem no_select_0_2809 : Holds noSelect0 2809 2873 :=
  checked_block (a:=2809) (n:=64) (by decide +kernel)

private theorem no_select_0_2873 : Holds noSelect0 2873 2937 :=
  checked_block (a:=2873) (n:=64) (by decide +kernel)

private theorem no_select_0_2937 : Holds noSelect0 2937 3001 :=
  checked_block (a:=2937) (n:=64) (by decide +kernel)

private theorem no_select_0_3001 : Holds noSelect0 3001 3065 :=
  checked_block (a:=3001) (n:=64) (by decide +kernel)

private theorem no_select_0_3065 : Holds noSelect0 3065 3129 :=
  checked_block (a:=3065) (n:=64) (by decide +kernel)

private theorem no_select_0_3129 : Holds noSelect0 3129 3193 :=
  checked_block (a:=3129) (n:=64) (by decide +kernel)

private theorem no_select_0_3193 : Holds noSelect0 3193 3257 :=
  checked_block (a:=3193) (n:=64) (by decide +kernel)

private theorem no_select_0_3257 : Holds noSelect0 3257 3321 :=
  checked_block (a:=3257) (n:=64) (by decide +kernel)

private theorem no_select_0_3321 : Holds noSelect0 3321 3326 :=
  checked_block (a:=3321) (n:=5) (by decide +kernel)

private theorem selection_floor_0 {t : ℕ} (ht : 2745 ≤ t)
    (hu : t < firstActive (0+1)) : candidateSchedule.select 0 t = false := by
  have h : Holds noSelect0 2745 3326 := (joined (joined (joined (joined no_select_0_2745 no_select_0_2809) (joined no_select_0_2873 no_select_0_2937)) (joined (joined no_select_0_3001 no_select_0_3065) (joined no_select_0_3129 no_select_0_3193))) (joined no_select_0_3257 no_select_0_3321))
  change unpackSelected carry0 (t-2745) = false
  exact checked_false (h t ht hu)

private def noSelect1 (t : ℕ) : Bool := !(unpackSelected carry1 (t-2745))

private theorem no_select_1_2745 : Holds noSelect1 2745 2809 :=
  checked_block (a:=2745) (n:=64) (by decide +kernel)

private theorem no_select_1_2809 : Holds noSelect1 2809 2873 :=
  checked_block (a:=2809) (n:=64) (by decide +kernel)

private theorem no_select_1_2873 : Holds noSelect1 2873 2937 :=
  checked_block (a:=2873) (n:=64) (by decide +kernel)

private theorem no_select_1_2937 : Holds noSelect1 2937 3001 :=
  checked_block (a:=2937) (n:=64) (by decide +kernel)

private theorem no_select_1_3001 : Holds noSelect1 3001 3065 :=
  checked_block (a:=3001) (n:=64) (by decide +kernel)

private theorem no_select_1_3065 : Holds noSelect1 3065 3070 :=
  checked_block (a:=3065) (n:=5) (by decide +kernel)

private theorem selection_floor_1 {t : ℕ} (ht : 2745 ≤ t)
    (hu : t < firstActive (1+1)) : candidateSchedule.select 1 t = false := by
  have h : Holds noSelect1 2745 3070 := (joined (joined (joined no_select_1_2745 no_select_1_2809) (joined no_select_1_2873 no_select_1_2937)) (joined no_select_1_3001 no_select_1_3065))
  change unpackSelected carry1 (t-2745) = false
  exact checked_false (h t ht hu)

private def noSelect2 (t : ℕ) : Bool := !(unpackSelected carry2 (t-2745))

private theorem no_select_2_2745 : Holds noSelect2 2745 2809 :=
  checked_block (a:=2745) (n:=64) (by decide +kernel)

private theorem no_select_2_2809 : Holds noSelect2 2809 2873 :=
  checked_block (a:=2809) (n:=64) (by decide +kernel)

private theorem no_select_2_2873 : Holds noSelect2 2873 2937 :=
  checked_block (a:=2873) (n:=64) (by decide +kernel)

private theorem selection_floor_2 {t : ℕ} (ht : 2745 ≤ t)
    (hu : t < firstActive (2+1)) : candidateSchedule.select 2 t = false := by
  have h : Holds noSelect2 2745 2937 := (joined (joined no_select_2_2745 no_select_2_2809) no_select_2_2873)
  change unpackSelected carry2 (t-2745) = false
  exact checked_false (h t ht hu)

private def noSelect3 (t : ℕ) : Bool := !(unpackSelected carry3 (t-2745))

private theorem no_select_3_2745 : Holds noSelect3 2745 2809 :=
  checked_block (a:=2745) (n:=64) (by decide +kernel)

private theorem no_select_3_2809 : Holds noSelect3 2809 2846 :=
  checked_block (a:=2809) (n:=37) (by decide +kernel)

private theorem selection_floor_3 {t : ℕ} (ht : 2745 ≤ t)
    (hu : t < firstActive (3+1)) : candidateSchedule.select 3 t = false := by
  have h : Holds noSelect3 2745 2846 := (joined no_select_3_2745 no_select_3_2809)
  change unpackSelected carry3 (t-2745) = false
  exact checked_false (h t ht hu)

private def noSelect4 (t : ℕ) : Bool := !(unpackSelected carry4 (t-2745))

private theorem no_select_4_2745 : Holds noSelect4 2745 2797 :=
  checked_block (a:=2745) (n:=52) (by decide +kernel)

private theorem selection_floor_4 {t : ℕ} (ht : 2745 ≤ t)
    (hu : t < firstActive (4+1)) : candidateSchedule.select 4 t = false := by
  have h : Holds noSelect4 2745 2797 := no_select_4_2745
  change unpackSelected carry4 (t-2745) = false
  exact checked_false (h t ht hu)

private def noSelect5 (t : ℕ) : Bool := !(unpackSelected carry5 (t-2745))

private theorem no_select_5_2745 : Holds noSelect5 2745 2766 :=
  checked_block (a:=2745) (n:=21) (by decide +kernel)

private theorem selection_floor_5 {t : ℕ} (ht : 2745 ≤ t)
    (hu : t < firstActive (5+1)) : candidateSchedule.select 5 t = false := by
  have h : Holds noSelect5 2745 2766 := no_select_5_2745
  change unpackSelected carry5 (t-2745) = false
  exact checked_false (h t ht hu)

private def noSelect6 (t : ℕ) : Bool := !(unpackSelected carry6 (t-2745))

private theorem no_select_6_2745 : Holds noSelect6 2745 2748 :=
  checked_block (a:=2745) (n:=3) (by decide +kernel)

private theorem selection_floor_6 {t : ℕ} (ht : 2745 ≤ t)
    (hu : t < firstActive (6+1)) : candidateSchedule.select 6 t = false := by
  have h : Holds noSelect6 2745 2748 := no_select_6_2745
  change unpackSelected carry6 (t-2745) = false
  exact checked_false (h t ht hu)

theorem candidate_active_band : ChecksActiveBand candidateSchedule 13 := by
  intro n hn t ht hu
  by_cases h : n < 7
  · interval_cases n
    · exact selection_floor_0 ht hu
    · exact selection_floor_1 ht hu
    · exact selection_floor_2 ht hu
    · exact selection_floor_3 ht hu
    · exact selection_floor_4 ht hu
    · exact selection_floor_5 ht hu
    · exact selection_floor_6 ht hu
  · rw [firstActive, List.getElem?_eq_none (by simp; omega)] at hu
    change t < 2745 at hu
    omega

end TwinJacobsthal.Pass164
