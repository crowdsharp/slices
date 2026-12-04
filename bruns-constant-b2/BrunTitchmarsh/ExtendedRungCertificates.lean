import BrunTitchmarsh.ExtendedPrimeList

/-! Generated integer certificates. Each pair and prime count is checked by
Lean's kernel; the Python witness generator is outside the trusted proof. -/
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
namespace BrunTitchmarsh

theorem extendedRung300_integer_certificate :
    foldedSieveTotals 1000000000000 300 (extendedWheelPrimes 300) 1 1 = (1907163839224, 70011655119617) ∧
    Nat.primeCounting 300 = 62 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 300 ≤ 10000))
      ((extendedBasePrimes_sorted 300).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung300 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 1907163839224 * y + rungError 1907163839224 70011655119617 62 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 300 ≤ 10000))
    (extendedWheelPrimes_sorted 300) (by norm_num) (by norm_num)
    extendedRung300_integer_certificate.1 (le_of_eq extendedRung300_integer_certificate.2) hy

theorem extendedRung400_integer_certificate :
    foldedSieveTotals 1000000000000 400 (extendedWheelPrimes 400) 1 1 = (1969412111987, 92396750510767) ∧
    Nat.primeCounting 400 = 78 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 400 ≤ 10000))
      ((extendedBasePrimes_sorted 400).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung400 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 1969412111987 * y + rungError 1969412111987 92396750510767 78 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 400 ≤ 10000))
    (extendedWheelPrimes_sorted 400) (by norm_num) (by norm_num)
    extendedRung400_integer_certificate.1 (le_of_eq extendedRung400_integer_certificate.2) hy

theorem extendedRung550_integer_certificate :
    foldedSieveTotals 1000000000000 550 (extendedWheelPrimes 550) 1 1 = (2042762282087, 127850139973085) ∧
    Nat.primeCounting 550 = 101 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 550 ≤ 10000))
      ((extendedBasePrimes_sorted 550).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung550 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2042762282087 * y + rungError 2042762282087 127850139973085 101 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 550 ≤ 10000))
    (extendedWheelPrimes_sorted 550) (by norm_num) (by norm_num)
    extendedRung550_integer_certificate.1 (le_of_eq extendedRung550_integer_certificate.2) hy

theorem extendedRung750_integer_certificate :
    foldedSieveTotals 1000000000000 750 (extendedWheelPrimes 750) 1 1 = (2116770257566, 176990431064895) ∧
    Nat.primeCounting 750 = 132 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 750 ≤ 10000))
      ((extendedBasePrimes_sorted 750).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung750 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2116770257566 * y + rungError 2116770257566 176990431064895 132 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 750 ≤ 10000))
    (extendedWheelPrimes_sorted 750) (by norm_num) (by norm_num)
    extendedRung750_integer_certificate.1 (le_of_eq extendedRung750_integer_certificate.2) hy

theorem extendedRung1000_integer_certificate :
    foldedSieveTotals 1000000000000 1000 (extendedWheelPrimes 1000) 1 1 = (2182371653936, 235656997370164) ∧
    Nat.primeCounting 1000 = 168 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 1000 ≤ 10000))
      ((extendedBasePrimes_sorted 1000).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung1000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2182371653936 * y + rungError 2182371653936 235656997370164 168 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 1000 ≤ 10000))
    (extendedWheelPrimes_sorted 1000) (by norm_num) (by norm_num)
    extendedRung1000_integer_certificate.1 (le_of_eq extendedRung1000_integer_certificate.2) hy

theorem extendedRung1200_integer_certificate :
    foldedSieveTotals 1000000000000 1200 (extendedWheelPrimes 1200) 1 1 = (2225818784838, 284867710861700) ∧
    Nat.primeCounting 1200 = 196 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 1200 ≤ 10000))
      ((extendedBasePrimes_sorted 1200).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung1200 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2225818784838 * y + rungError 2225818784838 284867710861700 196 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 1200 ≤ 10000))
    (extendedWheelPrimes_sorted 1200) (by norm_num) (by norm_num)
    extendedRung1200_integer_certificate.1 (le_of_eq extendedRung1200_integer_certificate.2) hy

theorem extendedRung1400_integer_certificate :
    foldedSieveTotals 1000000000000 1400 (extendedWheelPrimes 1400) 1 1 = (2260901289535, 331743970514421) ∧
    Nat.primeCounting 1400 = 222 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 1400 ≤ 10000))
      ((extendedBasePrimes_sorted 1400).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung1400 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2260901289535 * y + rungError 2260901289535 331743970514421 222 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 1400 ≤ 10000))
    (extendedWheelPrimes_sorted 1400) (by norm_num) (by norm_num)
    extendedRung1400_integer_certificate.1 (le_of_eq extendedRung1400_integer_certificate.2) hy

theorem extendedRung1700_integer_certificate :
    foldedSieveTotals 1000000000000 1700 (extendedWheelPrimes 1700) 1 1 = (2305455458196, 402355372306156) ∧
    Nat.primeCounting 1700 = 266 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 1700 ≤ 10000))
      ((extendedBasePrimes_sorted 1700).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung1700 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2305455458196 * y + rungError 2305455458196 402355372306156 266 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 1700 ≤ 10000))
    (extendedWheelPrimes_sorted 1700) (by norm_num) (by norm_num)
    extendedRung1700_integer_certificate.1 (le_of_eq extendedRung1700_integer_certificate.2) hy

theorem extendedRung2000_integer_certificate :
    foldedSieveTotals 1000000000000 2000 (extendedWheelPrimes 2000) 1 1 = (2342924201691, 473884390432543) ∧
    Nat.primeCounting 2000 = 303 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 2000 ≤ 10000))
      ((extendedBasePrimes_sorted 2000).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung2000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2342924201691 * y + rungError 2342924201691 473884390432543 303 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 2000 ≤ 10000))
    (extendedWheelPrimes_sorted 2000) (by norm_num) (by norm_num)
    extendedRung2000_integer_certificate.1 (le_of_eq extendedRung2000_integer_certificate.2) hy

theorem extendedRung2800_integer_certificate :
    foldedSieveTotals 1000000000000 2800 (extendedWheelPrimes 2800) 1 1 = (2419463010432, 661791223332841) ∧
    Nat.primeCounting 2800 = 407 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 2800 ≤ 10000))
      ((extendedBasePrimes_sorted 2800).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung2800 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2419463010432 * y + rungError 2419463010432 661791223332841 407 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 2800 ≤ 10000))
    (extendedWheelPrimes_sorted 2800) (by norm_num) (by norm_num)
    extendedRung2800_integer_certificate.1 (le_of_eq extendedRung2800_integer_certificate.2) hy

theorem extendedRung3500_integer_certificate :
    foldedSieveTotals 1000000000000 3500 (extendedWheelPrimes 3500) 1 1 = (2470408130091, 826672023923565) ∧
    Nat.primeCounting 3500 = 489 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 3500 ≤ 10000))
      ((extendedBasePrimes_sorted 3500).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung3500 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2470408130091 * y + rungError 2470408130091 826672023923565 489 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 3500 ≤ 10000))
    (extendedWheelPrimes_sorted 3500) (by norm_num) (by norm_num)
    extendedRung3500_integer_certificate.1 (le_of_eq extendedRung3500_integer_certificate.2) hy

theorem extendedRung4000_integer_certificate :
    foldedSieveTotals 1000000000000 4000 (extendedWheelPrimes 4000) 1 1 = (2499793850155, 939586861665669) ∧
    Nat.primeCounting 4000 = 550 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 4000 ≤ 10000))
      ((extendedBasePrimes_sorted 4000).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung4000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2499793850155 * y + rungError 2499793850155 939586861665669 550 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 4000 ≤ 10000))
    (extendedWheelPrimes_sorted 4000) (by norm_num) (by norm_num)
    extendedRung4000_integer_certificate.1 (le_of_eq extendedRung4000_integer_certificate.2) hy

theorem extendedRung5600_integer_certificate :
    foldedSieveTotals 1000000000000 5600 (extendedWheelPrimes 5600) 1 1 = (2577152985886, 1318105899265503) ∧
    Nat.primeCounting 5600 = 738 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 5600 ≤ 10000))
      ((extendedBasePrimes_sorted 5600).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung5600 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2577152985886 * y + rungError 2577152985886 1318105899265503 738 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 5600 ≤ 10000))
    (extendedWheelPrimes_sorted 5600) (by norm_num) (by norm_num)
    extendedRung5600_integer_certificate.1 (le_of_eq extendedRung5600_integer_certificate.2) hy

theorem extendedRung7000_integer_certificate :
    foldedSieveTotals 1000000000000 7000 (extendedWheelPrimes 7000) 1 1 = (2627957317897, 1646400579542740) ∧
    Nat.primeCounting 7000 = 900 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 7000 ≤ 10000))
      ((extendedBasePrimes_sorted 7000).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung7000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2627957317897 * y + rungError 2627957317897 1646400579542740 900 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 7000 ≤ 10000))
    (extendedWheelPrimes_sorted 7000) (by norm_num) (by norm_num)
    extendedRung7000_integer_certificate.1 (le_of_eq extendedRung7000_integer_certificate.2) hy

theorem extendedRung8000_integer_certificate :
    foldedSieveTotals 1000000000000 8000 (extendedWheelPrimes 8000) 1 1 = (2658838281527, 1885157119280621) ∧
    Nat.primeCounting 8000 = 1007 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 8000 ≤ 10000))
      ((extendedBasePrimes_sorted 8000).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung8000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2658838281527 * y + rungError 2658838281527 1885157119280621 1007 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 8000 ≤ 10000))
    (extendedWheelPrimes_sorted 8000) (by norm_num) (by norm_num)
    extendedRung8000_integer_certificate.1 (le_of_eq extendedRung8000_integer_certificate.2) hy

theorem extendedRung10000_integer_certificate :
    foldedSieveTotals 1000000000000 10000 (extendedWheelPrimes 10000) 1 1 = (2709906710174, 2357101994976715) ∧
    Nat.primeCounting 10000 = 1229 := by
  constructor
  · decide +kernel
  · rw [primeCounting_eq_length_of_covers (extendedBasePrimes_covers (by norm_num : 10000 ≤ 10000))
      ((extendedBasePrimes_sorted 10000).imp Nat.ne_of_lt)]
    decide +kernel

theorem primeCounting_extendedRung10000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 2709906710174 * y + rungError 2709906710174 2357101994976715 1229 := by
  exact primeCounting_from_folded_certificate (extendedWheelPrimes_covers (by norm_num : 10000 ≤ 10000))
    (extendedWheelPrimes_sorted 10000) (by norm_num) (by norm_num)
    extendedRung10000_integer_certificate.1 (le_of_eq extendedRung10000_integer_certificate.2) hy

end BrunTitchmarsh
