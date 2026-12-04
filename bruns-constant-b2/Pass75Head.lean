import Pass75HeadPart0
import Pass75HeadPart1
import Pass75HeadPart2
import Pass75HeadPart3

namespace TwinBrunSieve.Certificate75
set_option maxRecDepth 524288
set_option maxHeartbeats 4000000

def h6HeadRows1019 : List H6FactorRow := h6HeadChunk00 ++ h6HeadChunk01 ++ h6HeadChunk02 ++ h6HeadChunk03 ++ h6HeadChunk04 ++ h6HeadChunk05 ++ h6HeadChunk06 ++ h6HeadChunk07 ++ h6HeadChunk08 ++ h6HeadChunk09 ++ h6HeadChunk10 ++ h6HeadChunk11 ++ h6HeadChunk12 ++ h6HeadChunk13 ++ h6HeadChunk14 ++ h6HeadChunk15 ++ h6HeadChunk16 ++ h6HeadChunk17 ++ h6HeadChunk18

theorem h6HeadRows1019_primes :
    h6HeadRows1019.map H6FactorRow.p = companionPrimeBlock 0 1019 := by decide +kernel

theorem h6HeadRows1019_checked : h6HeadRows1019.all H6FactorRow.check=true := by
  simp only [h6HeadRows1019,List.all_append,h6HeadChunk00_checked,h6HeadChunk01_checked,h6HeadChunk02_checked,h6HeadChunk03_checked,h6HeadChunk04_checked,h6HeadChunk05_checked,h6HeadChunk06_checked,h6HeadChunk07_checked,h6HeadChunk08_checked,h6HeadChunk09_checked,h6HeadChunk10_checked,h6HeadChunk11_checked,h6HeadChunk12_checked,h6HeadChunk13_checked,h6HeadChunk14_checked,h6HeadChunk15_checked,h6HeadChunk16_checked,h6HeadChunk17_checked,h6HeadChunk18_checked,Bool.true_and]

theorem h6HeadRows1019_product : (h6HeadRows1019.map H6FactorRow.upper).prod ≤ 212 := by
  have hn0 := h6HeadChunk00_product.1
  have h0 := h6HeadChunk00_product.2
  have hn1 := h6HeadChunk01_product.1
  have h1 := h6HeadChunk01_product.2
  have hn2 := h6HeadChunk02_product.1
  have h2 := h6HeadChunk02_product.2
  have hn3 := h6HeadChunk03_product.1
  have h3 := h6HeadChunk03_product.2
  have hn4 := h6HeadChunk04_product.1
  have h4 := h6HeadChunk04_product.2
  have hn5 := h6HeadChunk05_product.1
  have h5 := h6HeadChunk05_product.2
  have hn6 := h6HeadChunk06_product.1
  have h6 := h6HeadChunk06_product.2
  have hn7 := h6HeadChunk07_product.1
  have h7 := h6HeadChunk07_product.2
  have hn8 := h6HeadChunk08_product.1
  have h8 := h6HeadChunk08_product.2
  have hn9 := h6HeadChunk09_product.1
  have h9 := h6HeadChunk09_product.2
  have hn10 := h6HeadChunk10_product.1
  have h10 := h6HeadChunk10_product.2
  have hn11 := h6HeadChunk11_product.1
  have h11 := h6HeadChunk11_product.2
  have hn12 := h6HeadChunk12_product.1
  have h12 := h6HeadChunk12_product.2
  have hn13 := h6HeadChunk13_product.1
  have h13 := h6HeadChunk13_product.2
  have hn14 := h6HeadChunk14_product.1
  have h14 := h6HeadChunk14_product.2
  have hn15 := h6HeadChunk15_product.1
  have h15 := h6HeadChunk15_product.2
  have hn16 := h6HeadChunk16_product.1
  have h16 := h6HeadChunk16_product.2
  have hn17 := h6HeadChunk17_product.1
  have h17 := h6HeadChunk17_product.2
  have hn18 := h6HeadChunk18_product.1
  have h18 := h6HeadChunk18_product.2
  calc
    _ ≤ (37155727/500000 : ℚ)*((777271/500000 : ℚ)*((1192619/1000000 : ℚ)*((221167/200000 : ℚ)*((1067943/1000000 : ℚ)*((262233/250000 : ℚ)*((51889/50000 : ℚ)*((1029687/1000000 : ℚ)*((128047/125000 : ℚ)*((510349/500000 : ℚ)*((1017929/1000000 : ℚ)*((1015193/1000000 : ℚ)*((1013609/1000000 : ℚ)*((202457/200000 : ℚ)*((505461/500000 : ℚ)*((504921/500000 : ℚ)*((201803/200000 : ℚ)*((252057/250000 : ℚ)*((251887/250000 : ℚ))))))))))))))))))) := by
      simp only [h6HeadRows1019,List.map_append,List.prod_append,mul_assoc]
      gcongr <;> assumption
    _ ≤ 212 := by norm_num

theorem h6PartialProduct_1019_certificate : h6PartialProduct 1019 ≤ 212 := by
  have hc := companionPrimeBlock_toFinset (N:=0) (M:=1019) (by norm_num)
  rw [← h6HeadRows1019_primes] at hc
  have hn := companionPrimeBlock_nodup 0 1019
  rw [← h6HeadRows1019_primes] at hn
  exact h6PartialProduct_of_rows hc hn h6HeadRows1019_checked h6HeadRows1019_product

end TwinBrunSieve.Certificate75
