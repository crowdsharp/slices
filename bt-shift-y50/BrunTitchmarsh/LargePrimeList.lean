import BrunTitchmarsh.LargePrimeBlockGroup9
import BrunTitchmarsh.SparsePrimeTrial

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh
theorem largeTrialPrimes_eq : largeTrialPrimes = extendedBasePrimes 316 := by decide +kernel

theorem largeTrialPrimes_covers : PrimeListCovers 1 316 largeTrialPrimes := by
  rw [largeTrialPrimes_eq]
  exact extendedBasePrimes_covers (by norm_num)

theorem largePrimeBlocks_valid : ∀ i : Fin 100,
    sparsePrimeSegment largeTrialPrimes 1 (i.val*1000) 1000 = largePrimeBlocks[i.val]! := by
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 10
  · have h := largePrimeBlocks_group0 ⟨i.val-0, by omega⟩
    simpa only [show 0+(i.val-0)=i.val by omega] using h
  by_cases h1 : i.val < 20
  · have h := largePrimeBlocks_group1 ⟨i.val-10, by omega⟩
    simpa only [show 10+(i.val-10)=i.val by omega] using h
  by_cases h2 : i.val < 30
  · have h := largePrimeBlocks_group2 ⟨i.val-20, by omega⟩
    simpa only [show 20+(i.val-20)=i.val by omega] using h
  by_cases h3 : i.val < 40
  · have h := largePrimeBlocks_group3 ⟨i.val-30, by omega⟩
    simpa only [show 30+(i.val-30)=i.val by omega] using h
  by_cases h4 : i.val < 50
  · have h := largePrimeBlocks_group4 ⟨i.val-40, by omega⟩
    simpa only [show 40+(i.val-40)=i.val by omega] using h
  by_cases h5 : i.val < 60
  · have h := largePrimeBlocks_group5 ⟨i.val-50, by omega⟩
    simpa only [show 50+(i.val-50)=i.val by omega] using h
  by_cases h6 : i.val < 70
  · have h := largePrimeBlocks_group6 ⟨i.val-60, by omega⟩
    simpa only [show 60+(i.val-60)=i.val by omega] using h
  by_cases h7 : i.val < 80
  · have h := largePrimeBlocks_group7 ⟨i.val-70, by omega⟩
    simpa only [show 70+(i.val-70)=i.val by omega] using h
  by_cases h8 : i.val < 90
  · have h := largePrimeBlocks_group8 ⟨i.val-80, by omega⟩
    simpa only [show 80+(i.val-80)=i.val by omega] using h
  have h := largePrimeBlocks_group9 ⟨i.val-90, by omega⟩
  simpa only [show 90+(i.val-90)=i.val by omega] using h

def largePrimeList : List ℕ := (List.range 100).flatMap (fun i => largePrimeBlocks[i]!)

theorem largePrimeList_eq : sparsePrimesThrough largeTrialPrimes 1 100000 = largePrimeList := by
  rw [sparsePrimesThrough_eq_segment]
  change sparsePrimeSegment largeTrialPrimes 1 0 (100*1000+1) = largePrimeList
  rw [sparsePrimeSegment_append, sparsePrimeSegment_blocks]
  have ht : sparsePrimeSegment largeTrialPrimes 1 (0+100*1000) 1 = [] := by decide +kernel
  rw [ht, List.append_nil]
  unfold largePrimeList
  apply List.flatMap_congr
  intro i hi
  simpa only [zero_add] using largePrimeBlocks_valid ⟨i, List.mem_range.mp hi⟩

theorem largePrimeList_covers : PrimeListCovers 1 100000 largePrimeList := by
  rw [← largePrimeList_eq]
  exact sparsePrimesThrough_covers largeTrialPrimes_covers 1 (by norm_num)

theorem largePrimeList_sorted : largePrimeList.Pairwise (· < ·) := by
  rw [← largePrimeList_eq]
  exact sparsePrimesThrough_sorted _ _ _

def largeBasePrimes (W : ℕ) : List ℕ := largePrimeList.filter (fun p => decide (p ≤ W))

theorem largeBasePrimes_covers {W : ℕ} (hW : W ≤ 100000) :
    PrimeListCovers 1 W (largeBasePrimes W) := largePrimeList_covers.filter_le hW

theorem largeBasePrimes_sorted (W : ℕ) : (largeBasePrimes W).Pairwise (· < ·) :=
  largePrimeList_sorted.filter _

def largeWheelPrimes (W : ℕ) : List ℕ :=
  (largeBasePrimes W).filter (fun p => decide (p.Coprime 210))

theorem largeWheelPrimes_covers {W : ℕ} (hW : W ≤ 100000) :
    PrimeListCovers 210 W (largeWheelPrimes W) := (largeBasePrimes_covers hW).filter_coprime 210

theorem largeWheelPrimes_sorted (W : ℕ) : (largeWheelPrimes W).Pairwise (· < ·) :=
  (largeBasePrimes_sorted W).filter _

end BrunTitchmarsh
