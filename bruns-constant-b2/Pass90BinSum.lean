import Pass88Complete
import Pass90BinCalibration

namespace TwinBrunSieve.Certificate90Fourier
open Certificate76
open scoped BigOperators
noncomputable def binLower (i : ℕ) : ℝ := ((i:ℝ)+1)/256
noncomputable def binUpper (i : ℕ) : ℝ := ((i:ℝ)+2)/256
noncomputable def prefixWeight (X : ℝ) (q : ℕ) : ℝ := if q ≤ ⌊X⌋₊ then 1 else 0
noncomputable def binWeight (Q : ℝ) (i q : ℕ) : ℝ :=
  prefixWeight (binUpper i*Q) q - prefixWeight (binLower i*Q) q

private theorem prefix_weight_sum {Q X : ℝ} (hX : X≤Q) :
    (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (fiveRoughSieve q:ℝ)*prefixWeight X q) = (fiveRoughJ X:ℝ) := by
  classical
  have h : (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => q≤⌊X⌋₊)=Finset.Icc 1 ⌊X⌋₊ := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (Nat.floor_le_floor hX)⟩,h.2⟩⟩
  simp only [prefixWeight,mul_ite,mul_one,mul_zero,← Finset.sum_filter,h,fiveRoughJ,Rat.cast_sum]

theorem bin_weight_sum {Q : ℝ} (hQ : 0≤Q) {i : ℕ} (hi : i<255) :
    (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (fiveRoughSieve q:ℝ)*binWeight Q i q) =
      (fiveRoughJ (binUpper i*Q):ℝ)-(fiveRoughJ (binLower i*Q):ℝ) := by
  have hi' : (i:ℝ) ≤ 254 := by exact_mod_cast (by omega : i≤254)
  have hl : binLower i≤1 := by unfold binLower; linarith
  have hu : binUpper i≤1 := by unfold binUpper; linarith
  simp only [binWeight,mul_sub,Finset.sum_sub_distrib,prefix_weight_sum (mul_le_of_le_one_left hQ hl),
    prefix_weight_sum (mul_le_of_le_one_left hQ hu)]

theorem binWeight_as_indicator {Q : ℝ} (hQ : 0<Q) (i q : ℕ) :
    binWeight Q i q = if binLower i < (q:ℝ)/Q ∧ (q:ℝ)/Q ≤ binUpper i then 1 else 0 := by
  have hl0 : 0 ≤ binLower i*Q := by unfold binLower; positivity
  have hu0 : 0 ≤ binUpper i*Q := by unfold binUpper; positivity
  have hl : binLower i≤binUpper i := by unfold binLower binUpper; linarith
  simp only [binWeight,prefixWeight,Nat.le_floor_iff hl0,Nat.le_floor_iff hu0,
    lt_div_iff₀ hQ,div_le_iff₀ hQ]
  have ho := mul_le_mul_of_nonneg_right hl hQ.le
  split_ifs <;> norm_num <;> try linarith
  rename_i hu hl hno
  exact hno ⟨lt_of_not_ge hl,hu⟩

theorem bin_disjoint {v : ℝ} {i j : ℕ} (hi : binLower i<v ∧ v≤binUpper i)
    (hj : binLower j<v ∧ v≤binUpper j) : i=j := by
  unfold binLower binUpper at *
  have h : (i:ℝ)<(j:ℝ)+1 := by linarith [hi.1,hj.2]
  have h' : (j:ℝ)<(i:ℝ)+1 := by linarith [hj.1,hi.2]
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h)) (Nat.le_of_lt_succ (by exact_mod_cast h'))
end TwinBrunSieve.Certificate90Fourier
