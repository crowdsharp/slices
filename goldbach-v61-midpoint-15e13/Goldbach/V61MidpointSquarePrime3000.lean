import Goldbach.WheelSquareTail119
import Mathlib.Data.Nat.Prime.Factorial

/-! Exact square-prime sums for the extended finite midpoint ladder. -/
open scoped BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000
namespace Goldbach.PrimeWheel

private def squarePrimeCandidate (p : ℕ) : Prop :=
  p = 53 ∨ p.Coprime 4274883284060025564298013753389399649690343788366813724672000000000000

private instance (p : ℕ) : Decidable (squarePrimeCandidate p) := by
  unfold squarePrimeCandidate
  infer_instance

private theorem squarePrimeCandidate_of_prime {p : ℕ} (hp : p.Prime) (h53 : 53≤p) :
    squarePrimeCandidate p := by
  unfold squarePrimeCandidate
  by_cases h : p=53
  · exact Or.inl h
  · right
    rw [hp.coprime_iff_not_dvd,show (4274883284060025564298013753389399649690343788366813724672000000000000 : ℕ)=Nat.factorial 53 by decide]
    exact fun hdiv => h (Nat.le_antisymm (hp.dvd_factorial.mp hdiv) h53)

private def reciprocalSquareTicks (p : ℕ) : ℕ := (10^9+p^2-1)/p^2

private theorem reciprocal_square_le_ticks {p : ℕ} (hp : 0<p) :
    1/(p : ℝ)^2≤(reciprocalSquareTicks p : ℝ)/10^9 := by
  have hp0 : (0 : ℝ)<p := by exact_mod_cast hp
  apply (div_le_div_iff₀ (sq_pos_of_pos hp0) (by norm_num)).mpr
  have h : 10^9≤reciprocalSquareTicks p*p^2 := by
    unfold reciprocalSquareTicks
    have hmod := Nat.mod_lt (10^9+p^2-1) (pow_pos hp 2)
    have hadd := Nat.mod_add_div (10^9+p^2-1) (p^2)
    rw [Nat.mul_comm] at hadd
    omega
  rw [one_mul,show (10 : ℝ)^9=1000000000 by norm_num]
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_mul] using
    (show (1000000000 : ℝ)≤((reciprocalSquareTicks p*p^2 : ℕ) : ℝ) from by exact_mod_cast h)

private theorem square_prime_interval_le_ticks (a b k : ℕ) (ha : 1≤a)
    (hk : (∑ q ∈ (Finset.Ico a b).filter squarePrimeCandidate, reciprocalSquareTicks q) ≤ k) :
    (∑ q ∈ (Finset.Ico a b).filter squarePrimeCandidate, 1/(q : ℝ)^2) ≤ (k : ℝ)/10^9 := by
  have hs := Finset.sum_le_sum (s := (Finset.Ico a b).filter squarePrimeCandidate)
    (fun q hq => reciprocal_square_le_ticks (ha.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1))
  rw [← Finset.sum_div,← Nat.cast_sum] at hs
  exact hs.trans (div_le_div_of_nonneg_right (by exact_mod_cast hk) (by norm_num))

private theorem prime_interval_union {a b c : ℕ} (hab : a≤b) (hbc : b≤c) :
    (Finset.Ico a b).filter squarePrimeCandidate ∪ (Finset.Ico b c).filter squarePrimeCandidate =
      (Finset.Ico a c).filter squarePrimeCandidate := by
  rw [← Finset.filter_union,Finset.Ico_union_Ico_eq_Ico hab hbc]

private theorem prime_interval_disjoint (a b c : ℕ) :
    Disjoint ((Finset.Ico a b).filter squarePrimeCandidate) ((Finset.Ico b c).filter squarePrimeCandidate) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1)
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2

private theorem prime_interval_tick_split {a b c : ℕ} (hab : a≤b) (hbc : b≤c) :
    (∑ q ∈ (Finset.Ico a c).filter squarePrimeCandidate, reciprocalSquareTicks q) =
      (∑ q ∈ (Finset.Ico a b).filter squarePrimeCandidate, reciprocalSquareTicks q)+
        (∑ q ∈ (Finset.Ico b c).filter squarePrimeCandidate, reciprocalSquareTicks q) := by
  rw [← prime_interval_union hab hbc,Finset.sum_union (prime_interval_disjoint a b c)]

private theorem prime_interval_count_split {a b c : ℕ} (hab : a≤b) (hbc : b≤c) :
    ((Finset.Ico a c).filter squarePrimeCandidate).card =
      ((Finset.Ico a b).filter squarePrimeCandidate).card+((Finset.Ico b c).filter squarePrimeCandidate).card := by
  rw [← prime_interval_union hab hbc,Finset.card_union_of_disjoint (prime_interval_disjoint a b c)]

private theorem ticks_53_115 :
    (∑ q ∈ (Finset.Ico 53 115).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2500848 := by
  decide +kernel

private theorem count_53_115 :
    ((Finset.Ico 53 115).filter squarePrimeCandidate).card = 15 := by
  decide +kernel

private theorem ticks_115_177 :
    (∑ q ∈ (Finset.Ico 115 177).filter squarePrimeCandidate, reciprocalSquareTicks q) = 461691 := by
  decide +kernel

private theorem count_115_177 :
    ((Finset.Ico 115 177).filter squarePrimeCandidate).card = 10 := by
  decide +kernel

private theorem ticks_53_177 :
    (∑ q ∈ (Finset.Ico 53 177).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2962539 := by
  rw [prime_interval_tick_split (b := 115) (by decide) (by decide),ticks_53_115,ticks_115_177]

private theorem count_53_177 :
    ((Finset.Ico 53 177).filter squarePrimeCandidate).card = 25 := by
  rw [prime_interval_count_split (b := 115) (by decide) (by decide),count_53_115,count_115_177]

private theorem ticks_177_239 :
    (∑ q ∈ (Finset.Ico 177 239).filter squarePrimeCandidate, reciprocalSquareTicks q) = 266483 := by
  decide +kernel

private theorem count_177_239 :
    ((Finset.Ico 177 239).filter squarePrimeCandidate).card = 11 := by
  decide +kernel

private theorem ticks_239_302 :
    (∑ q ∈ (Finset.Ico 239 302).filter squarePrimeCandidate, reciprocalSquareTicks q) = 157468 := by
  decide +kernel

private theorem count_239_302 :
    ((Finset.Ico 239 302).filter squarePrimeCandidate).card = 11 := by
  decide +kernel

private theorem ticks_177_302 :
    (∑ q ∈ (Finset.Ico 177 302).filter squarePrimeCandidate, reciprocalSquareTicks q) = 423951 := by
  rw [prime_interval_tick_split (b := 239) (by decide) (by decide),ticks_177_239,ticks_239_302]

private theorem count_177_302 :
    ((Finset.Ico 177 302).filter squarePrimeCandidate).card = 22 := by
  rw [prime_interval_count_split (b := 239) (by decide) (by decide),count_177_239,count_239_302]

private theorem ticks_53_302 :
    (∑ q ∈ (Finset.Ico 53 302).filter squarePrimeCandidate, reciprocalSquareTicks q) = 3386490 := by
  rw [prime_interval_tick_split (b := 177) (by decide) (by decide),ticks_53_177,ticks_177_302]

private theorem count_53_302 :
    ((Finset.Ico 53 302).filter squarePrimeCandidate).card = 47 := by
  rw [prime_interval_count_split (b := 177) (by decide) (by decide),count_53_177,count_177_302]

private theorem ticks_302_364 :
    (∑ q ∈ (Finset.Ico 302 364).filter squarePrimeCandidate, reciprocalSquareTicks q) = 91348 := by
  decide +kernel

private theorem count_302_364 :
    ((Finset.Ico 302 364).filter squarePrimeCandidate).card = 10 := by
  decide +kernel

private theorem ticks_364_426 :
    (∑ q ∈ (Finset.Ico 364 426).filter squarePrimeCandidate, reciprocalSquareTicks q) = 64884 := by
  decide +kernel

private theorem count_364_426 :
    ((Finset.Ico 364 426).filter squarePrimeCandidate).card = 10 := by
  decide +kernel

private theorem ticks_302_426 :
    (∑ q ∈ (Finset.Ico 302 426).filter squarePrimeCandidate, reciprocalSquareTicks q) = 156232 := by
  rw [prime_interval_tick_split (b := 364) (by decide) (by decide),ticks_302_364,ticks_364_426]

private theorem count_302_426 :
    ((Finset.Ico 302 426).filter squarePrimeCandidate).card = 20 := by
  rw [prime_interval_count_split (b := 364) (by decide) (by decide),count_302_364,count_364_426]

private theorem ticks_426_488 :
    (∑ q ∈ (Finset.Ico 426 488).filter squarePrimeCandidate, reciprocalSquareTicks q) = 53286 := by
  decide +kernel

private theorem count_426_488 :
    ((Finset.Ico 426 488).filter squarePrimeCandidate).card = 11 := by
  decide +kernel

private theorem ticks_488_551 :
    (∑ q ∈ (Finset.Ico 488 551).filter squarePrimeCandidate, reciprocalSquareTicks q) = 30079 := by
  decide +kernel

private theorem count_488_551 :
    ((Finset.Ico 488 551).filter squarePrimeCandidate).card = 8 := by
  decide +kernel

private theorem ticks_426_551 :
    (∑ q ∈ (Finset.Ico 426 551).filter squarePrimeCandidate, reciprocalSquareTicks q) = 83365 := by
  rw [prime_interval_tick_split (b := 488) (by decide) (by decide),ticks_426_488,ticks_488_551]

private theorem count_426_551 :
    ((Finset.Ico 426 551).filter squarePrimeCandidate).card = 19 := by
  rw [prime_interval_count_split (b := 488) (by decide) (by decide),count_426_488,count_488_551]

private theorem ticks_302_551 :
    (∑ q ∈ (Finset.Ico 302 551).filter squarePrimeCandidate, reciprocalSquareTicks q) = 239597 := by
  rw [prime_interval_tick_split (b := 426) (by decide) (by decide),ticks_302_426,ticks_426_551]

private theorem count_302_551 :
    ((Finset.Ico 302 551).filter squarePrimeCandidate).card = 39 := by
  rw [prime_interval_count_split (b := 426) (by decide) (by decide),count_302_426,count_426_551]

private theorem ticks_53_551 :
    (∑ q ∈ (Finset.Ico 53 551).filter squarePrimeCandidate, reciprocalSquareTicks q) = 3626087 := by
  rw [prime_interval_tick_split (b := 302) (by decide) (by decide),ticks_53_302,ticks_302_551]

private theorem count_53_551 :
    ((Finset.Ico 53 551).filter squarePrimeCandidate).card = 86 := by
  rw [prime_interval_count_split (b := 302) (by decide) (by decide),count_53_302,count_302_551]

private theorem ticks_551_613 :
    (∑ q ∈ (Finset.Ico 551 613).filter squarePrimeCandidate, reciprocalSquareTicks q) = 29559 := by
  decide +kernel

private theorem count_551_613 :
    ((Finset.Ico 551 613).filter squarePrimeCandidate).card = 10 := by
  decide +kernel

private theorem ticks_613_675 :
    (∑ q ∈ (Finset.Ico 613 675).filter squarePrimeCandidate, reciprocalSquareTicks q) = 26799 := by
  decide +kernel

private theorem count_613_675 :
    ((Finset.Ico 613 675).filter squarePrimeCandidate).card = 11 := by
  decide +kernel

private theorem ticks_551_675 :
    (∑ q ∈ (Finset.Ico 551 675).filter squarePrimeCandidate, reciprocalSquareTicks q) = 56358 := by
  rw [prime_interval_tick_split (b := 613) (by decide) (by decide),ticks_551_613,ticks_613_675]

private theorem count_551_675 :
    ((Finset.Ico 551 675).filter squarePrimeCandidate).card = 21 := by
  rw [prime_interval_count_split (b := 613) (by decide) (by decide),count_551_613,count_613_675]

private theorem ticks_675_737 :
    (∑ q ∈ (Finset.Ico 675 737).filter squarePrimeCandidate, reciprocalSquareTicks q) = 16136 := by
  decide +kernel

private theorem count_675_737 :
    ((Finset.Ico 675 737).filter squarePrimeCandidate).card = 8 := by
  decide +kernel

private theorem ticks_737_800 :
    (∑ q ∈ (Finset.Ico 737 800).filter squarePrimeCandidate, reciprocalSquareTicks q) = 15447 := by
  decide +kernel

private theorem count_737_800 :
    ((Finset.Ico 737 800).filter squarePrimeCandidate).card = 9 := by
  decide +kernel

private theorem ticks_675_800 :
    (∑ q ∈ (Finset.Ico 675 800).filter squarePrimeCandidate, reciprocalSquareTicks q) = 31583 := by
  rw [prime_interval_tick_split (b := 737) (by decide) (by decide),ticks_675_737,ticks_737_800]

private theorem count_675_800 :
    ((Finset.Ico 675 800).filter squarePrimeCandidate).card = 17 := by
  rw [prime_interval_count_split (b := 737) (by decide) (by decide),count_675_737,count_737_800]

private theorem ticks_551_800 :
    (∑ q ∈ (Finset.Ico 551 800).filter squarePrimeCandidate, reciprocalSquareTicks q) = 87941 := by
  rw [prime_interval_tick_split (b := 675) (by decide) (by decide),ticks_551_675,ticks_675_800]

private theorem count_551_800 :
    ((Finset.Ico 551 800).filter squarePrimeCandidate).card = 38 := by
  rw [prime_interval_count_split (b := 675) (by decide) (by decide),count_551_675,count_675_800]

private theorem ticks_800_862 :
    (∑ q ∈ (Finset.Ico 800 862).filter squarePrimeCandidate, reciprocalSquareTicks q) = 14443 := by
  decide +kernel

private theorem count_800_862 :
    ((Finset.Ico 800 862).filter squarePrimeCandidate).card = 10 := by
  decide +kernel

private theorem ticks_862_925 :
    (∑ q ∈ (Finset.Ico 862 925).filter squarePrimeCandidate, reciprocalSquareTicks q) = 10094 := by
  decide +kernel

private theorem count_862_925 :
    ((Finset.Ico 862 925).filter squarePrimeCandidate).card = 8 := by
  decide +kernel

private theorem ticks_800_925 :
    (∑ q ∈ (Finset.Ico 800 925).filter squarePrimeCandidate, reciprocalSquareTicks q) = 24537 := by
  rw [prime_interval_tick_split (b := 862) (by decide) (by decide),ticks_800_862,ticks_862_925]

private theorem count_800_925 :
    ((Finset.Ico 800 925).filter squarePrimeCandidate).card = 18 := by
  rw [prime_interval_count_split (b := 862) (by decide) (by decide),count_800_862,count_862_925]

private theorem ticks_925_987 :
    (∑ q ∈ (Finset.Ico 925 987).filter squarePrimeCandidate, reciprocalSquareTicks q) = 9860 := by
  decide +kernel

private theorem count_925_987 :
    ((Finset.Ico 925 987).filter squarePrimeCandidate).card = 9 := by
  decide +kernel

private theorem ticks_987_1050 :
    (∑ q ∈ (Finset.Ico 987 1050).filter squarePrimeCandidate, reciprocalSquareTicks q) = 9623 := by
  decide +kernel

private theorem count_987_1050 :
    ((Finset.Ico 987 1050).filter squarePrimeCandidate).card = 10 := by
  decide +kernel

private theorem ticks_925_1050 :
    (∑ q ∈ (Finset.Ico 925 1050).filter squarePrimeCandidate, reciprocalSquareTicks q) = 19483 := by
  rw [prime_interval_tick_split (b := 987) (by decide) (by decide),ticks_925_987,ticks_987_1050]

private theorem count_925_1050 :
    ((Finset.Ico 925 1050).filter squarePrimeCandidate).card = 19 := by
  rw [prime_interval_count_split (b := 987) (by decide) (by decide),count_925_987,count_987_1050]

private theorem ticks_800_1050 :
    (∑ q ∈ (Finset.Ico 800 1050).filter squarePrimeCandidate, reciprocalSquareTicks q) = 44020 := by
  rw [prime_interval_tick_split (b := 925) (by decide) (by decide),ticks_800_925,ticks_925_1050]

private theorem count_800_1050 :
    ((Finset.Ico 800 1050).filter squarePrimeCandidate).card = 37 := by
  rw [prime_interval_count_split (b := 925) (by decide) (by decide),count_800_925,count_925_1050]

private theorem ticks_551_1050 :
    (∑ q ∈ (Finset.Ico 551 1050).filter squarePrimeCandidate, reciprocalSquareTicks q) = 131961 := by
  rw [prime_interval_tick_split (b := 800) (by decide) (by decide),ticks_551_800,ticks_800_1050]

private theorem count_551_1050 :
    ((Finset.Ico 551 1050).filter squarePrimeCandidate).card = 75 := by
  rw [prime_interval_count_split (b := 800) (by decide) (by decide),count_551_800,count_800_1050]

private theorem ticks_53_1050 :
    (∑ q ∈ (Finset.Ico 53 1050).filter squarePrimeCandidate, reciprocalSquareTicks q) = 3758048 := by
  rw [prime_interval_tick_split (b := 551) (by decide) (by decide),ticks_53_551,ticks_551_1050]

private theorem count_53_1050 :
    ((Finset.Ico 53 1050).filter squarePrimeCandidate).card = 161 := by
  rw [prime_interval_count_split (b := 551) (by decide) (by decide),count_53_551,count_551_1050]

private theorem ticks_1050_1110 :
    (∑ q ∈ (Finset.Ico 1050 1110).filter squarePrimeCandidate, reciprocalSquareTicks q) = 8549 := by
  decide +kernel

private theorem ticks_1110_1171 :
    (∑ q ∈ (Finset.Ico 1110 1171).filter squarePrimeCandidate, reciprocalSquareTicks q) = 4628 := by
  decide +kernel

private theorem ticks_1050_1171 :
    (∑ q ∈ (Finset.Ico 1050 1171).filter squarePrimeCandidate, reciprocalSquareTicks q) = 13177 := by
  rw [prime_interval_tick_split (b := 1110) (by decide) (by decide),ticks_1050_1110,ticks_1110_1171]

private theorem ticks_1171_1232 :
    (∑ q ∈ (Finset.Ico 1171 1232).filter squarePrimeCandidate, reciprocalSquareTicks q) = 6902 := by
  decide +kernel

private theorem ticks_1232_1293 :
    (∑ q ∈ (Finset.Ico 1232 1293).filter squarePrimeCandidate, reciprocalSquareTicks q) = 4963 := by
  decide +kernel

private theorem ticks_1171_1293 :
    (∑ q ∈ (Finset.Ico 1171 1293).filter squarePrimeCandidate, reciprocalSquareTicks q) = 11865 := by
  rw [prime_interval_tick_split (b := 1232) (by decide) (by decide),ticks_1171_1232,ticks_1232_1293]

private theorem ticks_1050_1293 :
    (∑ q ∈ (Finset.Ico 1050 1293).filter squarePrimeCandidate, reciprocalSquareTicks q) = 25042 := by
  rw [prime_interval_tick_split (b := 1171) (by decide) (by decide),ticks_1050_1171,ticks_1171_1293]

private theorem ticks_1293_1354 :
    (∑ q ∈ (Finset.Ico 1293 1354).filter squarePrimeCandidate, reciprocalSquareTicks q) = 4078 := by
  decide +kernel

private theorem ticks_1354_1415 :
    (∑ q ∈ (Finset.Ico 1354 1415).filter squarePrimeCandidate, reciprocalSquareTicks q) = 3147 := by
  decide +kernel

private theorem ticks_1293_1415 :
    (∑ q ∈ (Finset.Ico 1293 1415).filter squarePrimeCandidate, reciprocalSquareTicks q) = 7225 := by
  rw [prime_interval_tick_split (b := 1354) (by decide) (by decide),ticks_1293_1354,ticks_1354_1415]

private theorem ticks_1415_1476 :
    (∑ q ∈ (Finset.Ico 1415 1476).filter squarePrimeCandidate, reciprocalSquareTicks q) = 4806 := by
  decide +kernel

private theorem ticks_1476_1537 :
    (∑ q ∈ (Finset.Ico 1476 1537).filter squarePrimeCandidate, reciprocalSquareTicks q) = 4008 := by
  decide +kernel

private theorem ticks_1415_1537 :
    (∑ q ∈ (Finset.Ico 1415 1537).filter squarePrimeCandidate, reciprocalSquareTicks q) = 8814 := by
  rw [prime_interval_tick_split (b := 1476) (by decide) (by decide),ticks_1415_1476,ticks_1476_1537]

private theorem ticks_1293_1537 :
    (∑ q ∈ (Finset.Ico 1293 1537).filter squarePrimeCandidate, reciprocalSquareTicks q) = 16039 := by
  rw [prime_interval_tick_split (b := 1415) (by decide) (by decide),ticks_1293_1415,ticks_1415_1537]

private theorem ticks_1050_1537 :
    (∑ q ∈ (Finset.Ico 1050 1537).filter squarePrimeCandidate, reciprocalSquareTicks q) = 41081 := by
  rw [prime_interval_tick_split (b := 1293) (by decide) (by decide),ticks_1050_1293,ticks_1293_1537]

private theorem ticks_1537_1598 :
    (∑ q ∈ (Finset.Ico 1537 1598).filter squarePrimeCandidate, reciprocalSquareTicks q) = 3674 := by
  decide +kernel

private theorem ticks_1598_1659 :
    (∑ q ∈ (Finset.Ico 1598 1659).filter squarePrimeCandidate, reciprocalSquareTicks q) = 3431 := by
  decide +kernel

private theorem ticks_1537_1659 :
    (∑ q ∈ (Finset.Ico 1537 1659).filter squarePrimeCandidate, reciprocalSquareTicks q) = 7105 := by
  rw [prime_interval_tick_split (b := 1598) (by decide) (by decide),ticks_1537_1598,ticks_1598_1659]

private theorem ticks_1659_1720 :
    (∑ q ∈ (Finset.Ico 1659 1720).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2468 := by
  decide +kernel

private theorem ticks_1720_1781 :
    (∑ q ∈ (Finset.Ico 1720 1781).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2633 := by
  decide +kernel

private theorem ticks_1659_1781 :
    (∑ q ∈ (Finset.Ico 1659 1781).filter squarePrimeCandidate, reciprocalSquareTicks q) = 5101 := by
  rw [prime_interval_tick_split (b := 1720) (by decide) (by decide),ticks_1659_1720,ticks_1720_1781]

private theorem ticks_1537_1781 :
    (∑ q ∈ (Finset.Ico 1537 1781).filter squarePrimeCandidate, reciprocalSquareTicks q) = 12206 := by
  rw [prime_interval_tick_split (b := 1659) (by decide) (by decide),ticks_1537_1659,ticks_1659_1781]

private theorem ticks_1781_1842 :
    (∑ q ∈ (Finset.Ico 1781 1842).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2156 := by
  decide +kernel

private theorem ticks_1842_1903 :
    (∑ q ∈ (Finset.Ico 1842 1903).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2568 := by
  decide +kernel

private theorem ticks_1781_1903 :
    (∑ q ∈ (Finset.Ico 1781 1903).filter squarePrimeCandidate, reciprocalSquareTicks q) = 4724 := by
  rw [prime_interval_tick_split (b := 1842) (by decide) (by decide),ticks_1781_1842,ticks_1842_1903]

private theorem ticks_1903_1964 :
    (∑ q ∈ (Finset.Ico 1903 1964).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1613 := by
  decide +kernel

private theorem ticks_1964_2025 :
    (∑ q ∈ (Finset.Ico 1964 2025).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2265 := by
  decide +kernel

private theorem ticks_1903_2025 :
    (∑ q ∈ (Finset.Ico 1903 2025).filter squarePrimeCandidate, reciprocalSquareTicks q) = 3878 := by
  rw [prime_interval_tick_split (b := 1964) (by decide) (by decide),ticks_1903_1964,ticks_1964_2025]

private theorem ticks_1781_2025 :
    (∑ q ∈ (Finset.Ico 1781 2025).filter squarePrimeCandidate, reciprocalSquareTicks q) = 8602 := by
  rw [prime_interval_tick_split (b := 1903) (by decide) (by decide),ticks_1781_1903,ticks_1903_2025]

private theorem ticks_1537_2025 :
    (∑ q ∈ (Finset.Ico 1537 2025).filter squarePrimeCandidate, reciprocalSquareTicks q) = 20808 := by
  rw [prime_interval_tick_split (b := 1781) (by decide) (by decide),ticks_1537_1781,ticks_1781_2025]

private theorem ticks_1050_2025 :
    (∑ q ∈ (Finset.Ico 1050 2025).filter squarePrimeCandidate, reciprocalSquareTicks q) = 61889 := by
  rw [prime_interval_tick_split (b := 1537) (by decide) (by decide),ticks_1050_1537,ticks_1537_2025]

private theorem ticks_2025_2085 :
    (∑ q ∈ (Finset.Ico 2025 2085).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1897 := by
  decide +kernel

private theorem ticks_2085_2146 :
    (∑ q ∈ (Finset.Ico 2085 2146).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2234 := by
  decide +kernel

private theorem ticks_2025_2146 :
    (∑ q ∈ (Finset.Ico 2025 2146).filter squarePrimeCandidate, reciprocalSquareTicks q) = 4131 := by
  rw [prime_interval_tick_split (b := 2085) (by decide) (by decide),ticks_2025_2085,ticks_2085_2146]

private theorem ticks_2146_2207 :
    (∑ q ∈ (Finset.Ico 2146 2207).filter squarePrimeCandidate, reciprocalSquareTicks q) = 849 := by
  decide +kernel

private theorem ticks_2207_2268 :
    (∑ q ∈ (Finset.Ico 2207 2268).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1606 := by
  decide +kernel

private theorem ticks_2146_2268 :
    (∑ q ∈ (Finset.Ico 2146 2268).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2455 := by
  rw [prime_interval_tick_split (b := 2207) (by decide) (by decide),ticks_2146_2207,ticks_2207_2268]

private theorem ticks_2025_2268 :
    (∑ q ∈ (Finset.Ico 2025 2268).filter squarePrimeCandidate, reciprocalSquareTicks q) = 6586 := by
  rw [prime_interval_tick_split (b := 2146) (by decide) (by decide),ticks_2025_2146,ticks_2146_2268]

private theorem ticks_2268_2329 :
    (∑ q ∈ (Finset.Ico 2268 2329).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1531 := by
  decide +kernel

private theorem ticks_2329_2390 :
    (∑ q ∈ (Finset.Ico 2329 2390).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1979 := by
  decide +kernel

private theorem ticks_2268_2390 :
    (∑ q ∈ (Finset.Ico 2268 2390).filter squarePrimeCandidate, reciprocalSquareTicks q) = 3510 := by
  rw [prime_interval_tick_split (b := 2329) (by decide) (by decide),ticks_2268_2329,ticks_2329_2390]

private theorem ticks_2390_2451 :
    (∑ q ∈ (Finset.Ico 2390 2451).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1370 := by
  decide +kernel

private theorem ticks_2451_2512 :
    (∑ q ∈ (Finset.Ico 2451 2512).filter squarePrimeCandidate, reciprocalSquareTicks q) = 818 := by
  decide +kernel

private theorem ticks_2390_2512 :
    (∑ q ∈ (Finset.Ico 2390 2512).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2188 := by
  rw [prime_interval_tick_split (b := 2451) (by decide) (by decide),ticks_2390_2451,ticks_2451_2512]

private theorem ticks_2268_2512 :
    (∑ q ∈ (Finset.Ico 2268 2512).filter squarePrimeCandidate, reciprocalSquareTicks q) = 5698 := by
  rw [prime_interval_tick_split (b := 2390) (by decide) (by decide),ticks_2268_2390,ticks_2390_2512]

private theorem ticks_2025_2512 :
    (∑ q ∈ (Finset.Ico 2025 2512).filter squarePrimeCandidate, reciprocalSquareTicks q) = 12284 := by
  rw [prime_interval_tick_split (b := 2268) (by decide) (by decide),ticks_2025_2268,ticks_2268_2512]

private theorem ticks_2512_2573 :
    (∑ q ∈ (Finset.Ico 2512 2573).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1087 := by
  decide +kernel

private theorem ticks_2573_2634 :
    (∑ q ∈ (Finset.Ico 2573 2634).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1034 := by
  decide +kernel

private theorem ticks_2512_2634 :
    (∑ q ∈ (Finset.Ico 2512 2634).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2121 := by
  rw [prime_interval_tick_split (b := 2573) (by decide) (by decide),ticks_2512_2573,ticks_2573_2634]

private theorem ticks_2634_2695 :
    (∑ q ∈ (Finset.Ico 2634 2695).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1405 := by
  decide +kernel

private theorem ticks_2695_2756 :
    (∑ q ∈ (Finset.Ico 2695 2756).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1353 := by
  decide +kernel

private theorem ticks_2634_2756 :
    (∑ q ∈ (Finset.Ico 2634 2756).filter squarePrimeCandidate, reciprocalSquareTicks q) = 2758 := by
  rw [prime_interval_tick_split (b := 2695) (by decide) (by decide),ticks_2634_2695,ticks_2695_2756]

private theorem ticks_2512_2756 :
    (∑ q ∈ (Finset.Ico 2512 2756).filter squarePrimeCandidate, reciprocalSquareTicks q) = 4879 := by
  rw [prime_interval_tick_split (b := 2634) (by decide) (by decide),ticks_2512_2634,ticks_2634_2756]

private theorem ticks_2756_2817 :
    (∑ q ∈ (Finset.Ico 2756 2817).filter squarePrimeCandidate, reciprocalSquareTicks q) = 903 := by
  decide +kernel

private theorem ticks_2817_2878 :
    (∑ q ∈ (Finset.Ico 2817 2878).filter squarePrimeCandidate, reciprocalSquareTicks q) = 870 := by
  decide +kernel

private theorem ticks_2756_2878 :
    (∑ q ∈ (Finset.Ico 2756 2878).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1773 := by
  rw [prime_interval_tick_split (b := 2817) (by decide) (by decide),ticks_2756_2817,ticks_2817_2878]

private theorem ticks_2878_2939 :
    (∑ q ∈ (Finset.Ico 2878 2939).filter squarePrimeCandidate, reciprocalSquareTicks q) = 834 := by
  decide +kernel

private theorem ticks_2939_3000 :
    (∑ q ∈ (Finset.Ico 2939 3000).filter squarePrimeCandidate, reciprocalSquareTicks q) = 800 := by
  decide +kernel

private theorem ticks_2878_3000 :
    (∑ q ∈ (Finset.Ico 2878 3000).filter squarePrimeCandidate, reciprocalSquareTicks q) = 1634 := by
  rw [prime_interval_tick_split (b := 2939) (by decide) (by decide),ticks_2878_2939,ticks_2939_3000]

private theorem ticks_2756_3000 :
    (∑ q ∈ (Finset.Ico 2756 3000).filter squarePrimeCandidate, reciprocalSquareTicks q) = 3407 := by
  rw [prime_interval_tick_split (b := 2878) (by decide) (by decide),ticks_2756_2878,ticks_2878_3000]

private theorem ticks_2512_3000 :
    (∑ q ∈ (Finset.Ico 2512 3000).filter squarePrimeCandidate, reciprocalSquareTicks q) = 8286 := by
  rw [prime_interval_tick_split (b := 2756) (by decide) (by decide),ticks_2512_2756,ticks_2756_3000]

private theorem ticks_2025_3000 :
    (∑ q ∈ (Finset.Ico 2025 3000).filter squarePrimeCandidate, reciprocalSquareTicks q) = 20570 := by
  rw [prime_interval_tick_split (b := 2512) (by decide) (by decide),ticks_2025_2512,ticks_2512_3000]

private theorem ticks_1050_3000 :
    (∑ q ∈ (Finset.Ico 1050 3000).filter squarePrimeCandidate, reciprocalSquareTicks q) = 82459 := by
  rw [prime_interval_tick_split (b := 2025) (by decide) (by decide),ticks_1050_2025,ticks_2025_3000]

private theorem prime_subset_near_candidates :
    (Finset.Ico 53 1050).filter Nat.Prime ⊆ (Finset.Ico 53 1050).filter squarePrimeCandidate := by
  intro q hq
  obtain ⟨hmem,hp⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hmem,squarePrimeCandidate_of_prime hp (Finset.mem_Ico.mp hmem).1⟩

theorem midpoint_square_prime_count_near :
    ((Finset.Ico 53 1050).filter Nat.Prime).card ≤ 161 :=
  (Finset.card_le_card prime_subset_near_candidates).trans count_53_1050.le

theorem midpoint_square_prime_sum_near :
    (∑ q ∈ (Finset.Ico 53 1050).filter Nat.Prime, 1/(q : ℝ)^2) ≤ 3758048/10^9 :=
  (Finset.sum_le_sum_of_subset_of_nonneg prime_subset_near_candidates (fun _ _ _ => by positivity)).trans
    (square_prime_interval_le_ticks 53 1050 3758048 (by norm_num) ticks_53_1050.le)

theorem midpoint_square_prime_sum_far (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, 1050≤p ∧ p.Prime) :
    (∑ p ∈ Q, 1/(p : ℝ)^2) ≤ 82459/10^9+squareBudget 2999 := by
  let A := Q.filter (fun q => q<3000)
  let B := Q.filter (fun q => ¬q<3000)
  have ha : A⊆(Finset.Ico 1050 3000).filter squarePrimeCandidate := by
    intro q hq
    obtain ⟨hqp,hlt⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(hQ q hqp).1,hlt⟩,
      squarePrimeCandidate_of_prime (hQ q hqp).2 ((by decide : 53≤1050).trans (hQ q hqp).1)⟩
  have hs := (Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)).trans
    (square_prime_interval_le_ticks 1050 3000 82459 (by norm_num) ticks_1050_3000.le)
  have hb := finite_prime_tail (z := 3000) (by norm_num) B (fun q hq => by
    obtain ⟨hqp,hnlt⟩ := Finset.mem_filter.mp hq
    exact ⟨le_of_not_gt hnlt,(hQ q hqp).2⟩)
  rw [← Finset.sum_filter_add_sum_filter_not Q (fun q => q<3000)]
  exact add_le_add hs (hb.trans_eq (congrArg squareBudget (by norm_num)))

end Goldbach.PrimeWheel
