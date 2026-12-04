import Subcubic.EulerFinitePart14
import Subcubic.EulerFinitePart15

/-! Accumulation of independently checked block upper bounds. -/
namespace Subcubic
open EulerFinite

theorem euler_finite_products_upper :
    eulerFiniteBlock eulerPrimeOneTerm 0 1860 ≤ (16396930100/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 0 1860 ≤ (30075882142/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 0
  have h1 := euler_block_pair_join (A:=(16354652373/10000000000:ℝ)) (B:=(28699136577/10000000000:ℝ))
    h0 block_1
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 0 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 0 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := euler_block_pair_join (A:=(16378750380/10000000000:ℝ)) (B:=(29264361572/10000000000:ℝ))
    h1 block_2
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 64 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 64 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := euler_block_pair_join (A:=(16385701096/10000000000:ℝ)) (B:=(29484365816/10000000000:ℝ))
    h2 block_3
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 128 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 128 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := euler_block_pair_join (A:=(16389174726/10000000000:ℝ)) (B:=(29616266831/10000000000:ℝ))
    h3 block_4
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 192 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 192 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := euler_block_pair_join (A:=(16391029878/10000000000:ℝ)) (B:=(29696988007/10000000000:ℝ))
    h4 block_5
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 256 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 256 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := euler_block_pair_join (A:=(16392364843/10000000000:ℝ)) (B:=(29761023712/10000000000:ℝ))
    h5 block_6
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 320 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 320 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := euler_block_pair_join (A:=(16393211235/10000000000:ℝ)) (B:=(29805443514/10000000000:ℝ))
    h6 block_7
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 384 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 384 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := euler_block_pair_join (A:=(16393846786/10000000000:ℝ)) (B:=(29841323167/10000000000:ℝ))
    h7 block_8
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 448 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 448 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := euler_block_pair_join (A:=(16394376565/10000000000:ℝ)) (B:=(29873087683/10000000000:ℝ))
    h8 block_9
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 512 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 512 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := euler_block_pair_join (A:=(16394730550/10000000000:ℝ)) (B:=(29895598074/10000000000:ℝ))
    h9 block_10
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 576 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 576 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := euler_block_pair_join (A:=(16395026852/10000000000:ℝ)) (B:=(29915309504/10000000000:ℝ))
    h10 block_11
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 640 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 640 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := euler_block_pair_join (A:=(16395315816/10000000000:ℝ)) (B:=(29935518858/10000000000:ℝ))
    h11 block_12
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 704 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 704 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 := euler_block_pair_join (A:=(16395560418/10000000000:ℝ)) (B:=(29953364466/10000000000:ℝ))
    h12 block_13
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 768 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 768 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 := euler_block_pair_join (A:=(16395746606/10000000000:ℝ)) (B:=(29967515469/10000000000:ℝ))
    h13 block_14
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 832 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 832 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := euler_block_pair_join (A:=(16395888489/10000000000:ℝ)) (B:=(29978706883/10000000000:ℝ))
    h14 block_15
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 896 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 896 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 := euler_block_pair_join (A:=(16396021350/10000000000:ℝ)) (B:=(29989537372/10000000000:ℝ))
    h15 block_16
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 960 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 960 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 := euler_block_pair_join (A:=(16396146918/10000000000:ℝ)) (B:=(30000080917/10000000000:ℝ))
    h16 block_17
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1024 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1024 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 := euler_block_pair_join (A:=(16396250923/10000000000:ℝ)) (B:=(30009100205/10000000000:ℝ))
    h17 block_18
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1088 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1088 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 := euler_block_pair_join (A:=(16396356276/10000000000:ℝ)) (B:=(30018481713/10000000000:ℝ))
    h18 block_19
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1152 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1152 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 := euler_block_pair_join (A:=(16396435112/10000000000:ℝ)) (B:=(30025695260/10000000000:ℝ))
    h19 block_20
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1216 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1216 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := euler_block_pair_join (A:=(16396510351/10000000000:ℝ)) (B:=(30032775437/10000000000:ℝ))
    h20 block_21
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1280 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1280 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 := euler_block_pair_join (A:=(16396588587/10000000000:ℝ)) (B:=(30040285605/10000000000:ℝ))
    h21 block_22
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1344 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1344 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 := euler_block_pair_join (A:=(16396648068/10000000000:ℝ)) (B:=(30046129141/10000000000:ℝ))
    h22 block_23
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1408 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1408 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 := euler_block_pair_join (A:=(16396702489/10000000000:ℝ)) (B:=(30051596627/10000000000:ℝ))
    h23 block_24
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1472 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1472 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 := euler_block_pair_join (A:=(16396745824/10000000000:ℝ)) (B:=(30056044399/10000000000:ℝ))
    h24 block_25
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1536 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1536 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 := euler_block_pair_join (A:=(16396798069/10000000000:ℝ)) (B:=(30061517518/10000000000:ℝ))
    h25 block_26
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1600 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1600 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h27 := euler_block_pair_join (A:=(16396838120/10000000000:ℝ)) (B:=(30065789471/10000000000:ℝ))
    h26 block_27
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1664 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1664 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 := euler_block_pair_join (A:=(16396888362/10000000000:ℝ)) (B:=(30071255480/10000000000:ℝ))
    h27 block_28
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1728 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1728 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h29 := euler_block_pair_join (A:=(16396927727/10000000000:ℝ)) (B:=(30075616850/10000000000:ℝ))
    h28 block_29
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1792 64)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1792 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 := euler_block_pair_join (A:=(16396930100/10000000000:ℝ)) (B:=(30075882142/10000000000:ℝ))
    h29 block_30
    (eulerFiniteBlock_nonneg eulerPrimeOneTerm_nonneg 1856 4)
    (eulerFiniteBlock_nonneg eulerPrimeSqrtTerm_nonneg 1856 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h30

end Subcubic
