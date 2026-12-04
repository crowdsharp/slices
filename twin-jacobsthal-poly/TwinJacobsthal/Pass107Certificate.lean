import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace TwinJacobsthal.Pass107
open scoped BigOperators

def ticks (i : ℕ) : ℕ := (if i<80 then (if i<40 then (if i<20 then 357 else (if i<30 then 357 else (if i<35 then (if i<32 then 357 else 2251) else 2251))) else (if i<60 then 2251 else (if i<70 then (if i<65 then (if i<62 then 2251 else (if i<63 then 2251 else (if i<64 then 2251 else 4334))) else (if i<67 then (if i<66 then 4401 else 4470) else (if i<68 then 4539 else (if i<69 then 4609 else 4681)))) else (if i<75 then (if i<72 then (if i<71 then 4753 else 4827) else (if i<73 then 4902 else (if i<74 then 4977 else 5054))) else (if i<77 then (if i<76 then 5132 else 5211) else (if i<78 then 5291 else (if i<79 then 5372 else 5454))))))) else (if i<120 then (if i<100 then (if i<90 then (if i<85 then (if i<82 then (if i<81 then 5537 else 5622) else (if i<83 then 5707 else (if i<84 then 5793 else 5881))) else (if i<87 then (if i<86 then 5969 else 6059) else (if i<88 then 6150 else (if i<89 then 6241 else 6334)))) else (if i<95 then (if i<92 then (if i<91 then 6428 else 6523) else (if i<93 then 6619 else (if i<94 then 6716 else 6814))) else (if i<97 then (if i<96 then 6913 else 7014) else (if i<98 then 7071 else (if i<99 then 7127 else 7182))))) else (if i<110 then (if i<105 then (if i<102 then (if i<101 then 7237 else 7290) else (if i<103 then 7343 else (if i<104 then 7395 else 7446))) else (if i<107 then (if i<106 then 7496 else 7545) else (if i<108 then 7593 else (if i<109 then 7639 else 7685)))) else (if i<115 then (if i<112 then (if i<111 then 7730 else 7774) else (if i<113 then 7816 else (if i<114 then 7858 else 7898))) else (if i<117 then (if i<116 then 7937 else 7975) else (if i<118 then 8012 else (if i<119 then 8047 else 8082)))))) else (if i<140 then (if i<130 then (if i<125 then (if i<122 then (if i<121 then 8115 else 8146) else (if i<123 then 8177 else (if i<124 then 8206 else 8234))) else (if i<127 then (if i<126 then 8260 else 8285) else (if i<128 then 8309 else (if i<129 then 8331 else 8352)))) else (if i<135 then (if i<132 then (if i<131 then 8373 else 8392) else (if i<133 then 8411 else (if i<134 then 8429 else 8446))) else (if i<137 then (if i<136 then 8463 else 8479) else (if i<138 then 8494 else (if i<139 then 8509 else 8523))))) else (if i<150 then (if i<145 then (if i<142 then (if i<141 then 8537 else 8550) else (if i<143 then 8562 else (if i<144 then 8574 else 8586))) else (if i<147 then (if i<146 then 8597 else 8607) else (if i<148 then 8617 else (if i<149 then 8626 else 8635)))) else (if i<155 then (if i<152 then (if i<151 then 8644 else 8652) else (if i<153 then 8659 else (if i<154 then 8667 else 8673))) else (if i<157 then (if i<156 then 8680 else 8686) else (if i<158 then 8692 else (if i<159 then 8698 else 8703))))))))
private def pref (i : ℕ) : ℕ := (if i<80 then (if i<40 then (if i<20 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then 0 else 357) else (if i<3 then 714 else (if i<4 then 1071 else 1428))) else (if i<7 then (if i<6 then 1785 else 2142) else (if i<8 then 2499 else (if i<9 then 2856 else 3213)))) else (if i<15 then (if i<12 then (if i<11 then 3570 else 3927) else (if i<13 then 4284 else (if i<14 then 4641 else 4998))) else (if i<17 then (if i<16 then 5355 else 5712) else (if i<18 then 6069 else (if i<19 then 6426 else 6783))))) else (if i<30 then (if i<25 then (if i<22 then (if i<21 then 7140 else 7497) else (if i<23 then 7854 else (if i<24 then 8211 else 8568))) else (if i<27 then (if i<26 then 8925 else 9282) else (if i<28 then 9639 else (if i<29 then 9996 else 10353)))) else (if i<35 then (if i<32 then (if i<31 then 10710 else 11067) else (if i<33 then 11424 else (if i<34 then 13675 else 15926))) else (if i<37 then (if i<36 then 18177 else 20428) else (if i<38 then 22679 else (if i<39 then 24930 else 27181)))))) else (if i<60 then (if i<50 then (if i<45 then (if i<42 then (if i<41 then 29432 else 31683) else (if i<43 then 33934 else (if i<44 then 36185 else 38436))) else (if i<47 then (if i<46 then 40687 else 42938) else (if i<48 then 45189 else (if i<49 then 47440 else 49691)))) else (if i<55 then (if i<52 then (if i<51 then 51942 else 54193) else (if i<53 then 56444 else (if i<54 then 58695 else 60946))) else (if i<57 then (if i<56 then 63197 else 65448) else (if i<58 then 67699 else (if i<59 then 69950 else 72201))))) else (if i<70 then (if i<65 then (if i<62 then (if i<61 then 74452 else 76703) else (if i<63 then 78954 else (if i<64 then 81205 else 83456))) else (if i<67 then (if i<66 then 87790 else 92191) else (if i<68 then 96661 else (if i<69 then 101200 else 105809)))) else (if i<75 then (if i<72 then (if i<71 then 110490 else 115243) else (if i<73 then 120070 else (if i<74 then 124972 else 129949))) else (if i<77 then (if i<76 then 135003 else 140135) else (if i<78 then 145346 else (if i<79 then 150637 else 156009))))))) else (if i<120 then (if i<100 then (if i<90 then (if i<85 then (if i<82 then (if i<81 then 161463 else 167000) else (if i<83 then 172622 else (if i<84 then 178329 else 184122))) else (if i<87 then (if i<86 then 190003 else 195972) else (if i<88 then 202031 else (if i<89 then 208181 else 214422)))) else (if i<95 then (if i<92 then (if i<91 then 220756 else 227184) else (if i<93 then 233707 else (if i<94 then 240326 else 247042))) else (if i<97 then (if i<96 then 253856 else 260769) else (if i<98 then 267783 else (if i<99 then 274854 else 281981))))) else (if i<110 then (if i<105 then (if i<102 then (if i<101 then 289163 else 296400) else (if i<103 then 303690 else (if i<104 then 311033 else 318428))) else (if i<107 then (if i<106 then 325874 else 333370) else (if i<108 then 340915 else (if i<109 then 348508 else 356147)))) else (if i<115 then (if i<112 then (if i<111 then 363832 else 371562) else (if i<113 then 379336 else (if i<114 then 387152 else 395010))) else (if i<117 then (if i<116 then 402908 else 410845) else (if i<118 then 418820 else (if i<119 then 426832 else 434879)))))) else (if i<140 then (if i<130 then (if i<125 then (if i<122 then (if i<121 then 442961 else 451076) else (if i<123 then 459222 else (if i<124 then 467399 else 475605))) else (if i<127 then (if i<126 then 483839 else 492099) else (if i<128 then 500384 else (if i<129 then 508693 else 517024)))) else (if i<135 then (if i<132 then (if i<131 then 525376 else 533749) else (if i<133 then 542141 else (if i<134 then 550552 else 558981))) else (if i<137 then (if i<136 then 567427 else 575890) else (if i<138 then 584369 else (if i<139 then 592863 else 601372))))) else (if i<150 then (if i<145 then (if i<142 then (if i<141 then 609895 else 618432) else (if i<143 then 626982 else (if i<144 then 635544 else 644118))) else (if i<147 then (if i<146 then 652704 else 661301) else (if i<148 then 669908 else (if i<149 then 678525 else 687151)))) else (if i<155 then (if i<152 then (if i<151 then 695786 else 704430) else (if i<153 then 713082 else (if i<154 then 721741 else 730408))) else (if i<158 then (if i<156 then 739081 else (if i<157 then 747761 else 756447)) else (if i<159 then 765139 else (if i<160 then 773837 else 782540))))))))
noncomputable def allowance (i : ℕ) : ℝ := (ticks i:ℝ)/1000000

set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def checked (i : ℕ) := decide (
    (i<32 → ticks i=357) ∧ (32≤i → i<64 → ticks i=2251) ∧ ticks i≤8705 ∧
    pref (i+1)=pref i+ticks i ∧
    (64≤i → 32*1151+pref i+2*(pref i-pref (i-32))+3*ticks i ≤ i*ticks i))
private theorem allChecked : (List.range 160).all checked=true := by decide +kernel

private theorem row (i : Fin 160) : (i.val<32 → ticks i=357) ∧ (32≤i.val → i.val<64 → ticks i=2251) ∧ ticks i≤8705 ∧ pref (i.val+1)=pref i+ticks i ∧ (64≤i.val → 32*1151+pref i+2*(pref i-pref (i.val-32))+3*ticks i ≤ i.val*ticks i) := of_decide_eq_true
  (show decide _=true from List.all_eq_true.mp allChecked i.val (List.mem_range.mpr i.isLt))

attribute [irreducible] ticks pref

private theorem sums {i : ℕ} (hi : i≤160) : (∑ j ∈ Finset.range i,ticks j)=pref i := by
  induction i with
  | zero => norm_num [pref]
  | succ i ih => rw [Finset.sum_range_succ,ih (by omega),←(row ⟨i,by omega⟩).2.2.2.1]

private theorem table (i : Fin 160) :
    (i.val<32 → ticks i=357) ∧ (32≤i.val → i.val<64 → ticks i=2251) ∧ ticks i≤8705 ∧
    (64≤i.val → 32*1151+(∑ j ∈ Finset.range i.val,ticks j)+
      2*(∑ j ∈ Finset.range 32,ticks (i.val-32+j))+3*ticks i ≤ i.val*ticks i) := by
  have r := row i
  refine ⟨r.1,r.2.1,r.2.2.1,?_⟩
  intro h
  have e := Finset.sum_range_add ticks (i.val-32) 32
  rw [Nat.sub_add_cancel (by omega : 32≤i.val),sums i.isLt.le,sums (by have := i.isLt; omega)] at e
  rw [sums i.isLt.le,show (∑ j ∈ Finset.range 32,ticks (i.val-32+j))=pref i-pref (i.val-32) by omega]
  exact r.2.2.2.2 h

theorem seed0 {i : ℕ} (hi : i<32) : allowance i=357/1000000 := by
  rw [allowance,(table ⟨i,by omega⟩).1 hi]; norm_num

theorem seed1 {i : ℕ} (hl : 32≤i) (hi : i<64) : allowance i=2251/1000000 := by
  rw [allowance,(table ⟨i,by omega⟩).2.1 hl hi]; norm_num

theorem allowance_upper {i : ℕ} (hi : i<160) : allowance i≤8705/1000000 := by
  unfold allowance; apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (table ⟨i,hi⟩).2.2.1

theorem allowance_step {i : ℕ} (hl : 64≤i) (hi : i<160) :
    32*(1151/1000000)+(∑ j ∈ Finset.range i,allowance j)+
      2*(∑ j ∈ Finset.range 32,allowance (i-32+j))+3*allowance i ≤ (i:ℝ)*allowance i := by
  have h := (table ⟨i,hi⟩).2.2.2 hl
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] at h'
  have H := div_le_div_of_nonneg_right h' (by norm_num : (0:ℝ)≤1000000)
  unfold allowance
  simp only [add_div,Finset.sum_div,mul_div_assoc] at H
  exact H

end TwinJacobsthal.Pass107
