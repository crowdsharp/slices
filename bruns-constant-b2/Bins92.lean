import BinsBlock92_0
import BinsBlock92_15

namespace TwinBrunSieve.Certificate92
open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
theorem bin_block_30 : (∑ i ∈ Finset.range 15, finiteCode (30+i+2))=54065816 := by decide +kernel
theorem bin_block_45 : (∑ i ∈ Finset.range 15, finiteCode (45+i+2))=62241860 := by decide +kernel
theorem bin_block_60 : (∑ i ∈ Finset.range 15, finiteCode (60+i+2))=63765891 := by decide +kernel
theorem bin_block_75 : (∑ i ∈ Finset.range 15, finiteCode (75+i+2))=62763758 := by decide +kernel
theorem bin_block_90 : (∑ i ∈ Finset.range 15, finiteCode (90+i+2))=58552263 := by decide +kernel
theorem bin_block_105 : (∑ i ∈ Finset.range 15, finiteCode (105+i+2))=51231614 := by decide +kernel
theorem bin_block_120 : (∑ i ∈ Finset.range 15, finiteCode (120+i+2))=43295054 := by decide +kernel
theorem bin_block_135 : (∑ i ∈ Finset.range 15, finiteCode (135+i+2))=35980341 := by decide +kernel
theorem bin_block_150 : (∑ i ∈ Finset.range 15, finiteCode (150+i+2))=29696778 := by decide +kernel
theorem bin_block_165 : (∑ i ∈ Finset.range 15, finiteCode (165+i+2))=24470651 := by decide +kernel
theorem bin_block_180 : (∑ i ∈ Finset.range 15, finiteCode (180+i+2))=20184781 := by decide +kernel
theorem bin_block_195 : (∑ i ∈ Finset.range 15, finiteCode (195+i+2))=16690178 := by decide +kernel
theorem bin_block_210 : (∑ i ∈ Finset.range 15, finiteCode (210+i+2))=13836963 := by decide +kernel
theorem bin_block_225 : (∑ i ∈ Finset.range 15, finiteCode (225+i+2))=11500651 := by decide +kernel
theorem bin_block_240 : (∑ i ∈ Finset.range 15, finiteCode (240+i+2))=9585390 := by decide +kernel
theorem finite_codes_total : (∑ i ∈ Finset.range 255, finiteCode (i+2))=581498011 := by
  have split (a n : ℕ) : (∑ i ∈ Finset.range (a+n), finiteCode (i+2)) = (∑ i ∈ Finset.range a, finiteCode (i+2)) + ∑ i ∈ Finset.range n, finiteCode (a+i+2) := by
    rw [Finset.sum_range_add]
  rw [show 255=240+15 from rfl,split 240 15,bin_block_240]
  rw [show 240=225+15 from rfl,split 225 15,bin_block_225]
  rw [show 225=210+15 from rfl,split 210 15,bin_block_210]
  rw [show 210=195+15 from rfl,split 195 15,bin_block_195]
  rw [show 195=180+15 from rfl,split 180 15,bin_block_180]
  rw [show 180=165+15 from rfl,split 165 15,bin_block_165]
  rw [show 165=150+15 from rfl,split 150 15,bin_block_150]
  rw [show 150=135+15 from rfl,split 135 15,bin_block_135]
  rw [show 135=120+15 from rfl,split 120 15,bin_block_120]
  rw [show 120=105+15 from rfl,split 105 15,bin_block_105]
  rw [show 105=90+15 from rfl,split 90 15,bin_block_90]
  rw [show 90=75+15 from rfl,split 75 15,bin_block_75]
  rw [show 75=60+15 from rfl,split 60 15,bin_block_60]
  rw [show 60=45+15 from rfl,split 45 15,bin_block_45]
  rw [show 45=30+15 from rfl,split 30 15,bin_block_30]
  rw [show 30=15+15 from rfl,split 15 15,bin_block_15]
  have h := bin_block_0
  norm_num only [Nat.zero_add] at h
  rw [h]
end TwinBrunSieve.Certificate92
