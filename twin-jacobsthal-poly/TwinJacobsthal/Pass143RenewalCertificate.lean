import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace TwinJacobsthal.Pass143
open scoped BigOperators

private def ticksTable : List ℕ := [
  70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70,
  70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70,
  300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300,
  300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300,
  516, 523, 530, 537, 544, 552, 559, 567, 575, 582, 590, 598, 607, 615, 623, 632,
  640, 649, 658, 667, 676, 685, 694, 704, 713, 723, 733, 743, 753, 763, 773, 783,
  793, 799, 805, 811, 817, 822, 828, 833, 838, 843, 848, 853, 858, 863, 868, 872,
  877, 881, 885, 889, 893, 897, 901, 904, 908, 911, 914, 917, 920, 923, 925, 928,
  930, 932, 934, 936, 938, 940, 942, 944, 945, 947, 949, 950, 951, 953, 954, 955,
  957, 958, 959, 960, 961, 962, 963, 963, 964, 965, 966, 966, 967, 968, 968, 969
]

private def ticks (i : ℕ) : ℕ := ticksTable[i]?.getD 0

private def prefTable : List ℕ := [
  0, 70, 140, 210, 280, 350, 420, 490, 560, 630, 700, 770, 840, 910, 980, 1050,
  1120, 1190, 1260, 1330, 1400, 1470, 1540, 1610, 1680, 1750, 1820, 1890, 1960, 2030, 2100, 2170,
  2240, 2540, 2840, 3140, 3440, 3740, 4040, 4340, 4640, 4940, 5240, 5540, 5840, 6140, 6440, 6740,
  7040, 7340, 7640, 7940, 8240, 8540, 8840, 9140, 9440, 9740, 10040, 10340, 10640, 10940, 11240, 11540,
  11840, 12356, 12879, 13409, 13946, 14490, 15042, 15601, 16168, 16743, 17325, 17915, 18513, 19120, 19735, 20358,
  20990, 21630, 22279, 22937, 23604, 24280, 24965, 25659, 26363, 27076, 27799, 28532, 29275, 30028, 30791, 31564,
  32347, 33140, 33939, 34744, 35555, 36372, 37194, 38022, 38855, 39693, 40536, 41384, 42237, 43095, 43958, 44826,
  45698, 46575, 47456, 48341, 49230, 50123, 51020, 51921, 52825, 53733, 54644, 55558, 56475, 57395, 58318, 59243,
  60171, 61101, 62033, 62967, 63903, 64841, 65781, 66723, 67667, 68612, 69559, 70508, 71458, 72409, 73362, 74316,
  75271, 76228, 77186, 78145, 79105, 80066, 81028, 81991, 82954, 83918, 84883, 85849, 86815, 87782, 88750, 89718,
  90687
]

private def pref (i : ℕ) : ℕ := prefTable[i]?.getD 0

noncomputable def allowance (i : ℕ) : ℝ := (ticks i:ℝ)/1000000

set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def checked (i : ℕ) := decide (
    (i<32 → ticks i=70) ∧ (32≤i → i<64 → ticks i=300) ∧ ticks i≤969 ∧
    pref (i+1)=pref i+ticks i ∧
    (64≤i → 32*12+pref i+2*(pref i-pref (i-32))+3*ticks i ≤ i*ticks i))
private theorem allChecked : (List.range 160).all checked=true := by decide +kernel

private theorem row (i : Fin 160) : (i.val<32 → ticks i=70) ∧ (32≤i.val → i.val<64 → ticks i=300) ∧ ticks i≤969 ∧ pref (i.val+1)=pref i+ticks i ∧ (64≤i.val → 32*12+pref i+2*(pref i-pref (i.val-32))+3*ticks i ≤ i.val*ticks i) := of_decide_eq_true
  (show decide _=true from List.all_eq_true.mp allChecked i.val (List.mem_range.mpr i.isLt))

attribute [irreducible] ticks pref

private theorem sums {i : ℕ} (hi : i≤160) : (∑ j ∈ Finset.range i,ticks j)=pref i := by
  induction i with
  | zero => decide +kernel
  | succ i ih => rw [Finset.sum_range_succ,ih (by omega),←(row ⟨i,by omega⟩).2.2.2.1]

private theorem table (i : Fin 160) :
    (i.val<32 → ticks i=70) ∧ (32≤i.val → i.val<64 → ticks i=300) ∧ ticks i≤969 ∧
    (64≤i.val → 32*12+(∑ j ∈ Finset.range i.val,ticks j)+
      2*(∑ j ∈ Finset.range 32,ticks (i.val-32+j))+3*ticks i ≤ i.val*ticks i) := by
  have r := row i
  refine ⟨r.1,r.2.1,r.2.2.1,?_⟩
  intro h
  have e := Finset.sum_range_add ticks (i.val-32) 32
  rw [Nat.sub_add_cancel (by omega : 32≤i.val),sums i.isLt.le,sums (by have := i.isLt; omega)] at e
  rw [sums i.isLt.le,show (∑ j ∈ Finset.range 32,ticks (i.val-32+j))=pref i-pref (i.val-32) by omega]
  exact r.2.2.2.2 h

theorem seed0 {i : ℕ} (hi : i<32) : allowance i=70/1000000 := by
  rw [allowance,(table ⟨i,by omega⟩).1 hi]; norm_num

theorem seed1 {i : ℕ} (hl : 32≤i) (hi : i<64) : allowance i=300/1000000 := by
  rw [allowance,(table ⟨i,by omega⟩).2.1 hl hi]; norm_num

theorem allowance_upper {i : ℕ} (hi : i<160) : allowance i≤969/1000000 := by
  unfold allowance; apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (table ⟨i,hi⟩).2.2.1

theorem allowance_step {i : ℕ} (hl : 64≤i) (hi : i<160) :
    32*(12/1000000)+(∑ j ∈ Finset.range i,allowance j)+
      2*(∑ j ∈ Finset.range 32,allowance (i-32+j))+3*allowance i ≤ (i:ℝ)*allowance i := by
  have h := (table ⟨i,hi⟩).2.2.2 hl
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] at h'
  have H := div_le_div_of_nonneg_right h' (by norm_num : (0:ℝ)≤1000000)
  unfold allowance
  simp only [add_div,Finset.sum_div,mul_div_assoc] at H
  exact H

end TwinJacobsthal.Pass143
