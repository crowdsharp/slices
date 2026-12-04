import Goldbach.Core17Costs

/-! Complete prime window and mixed linear/unsieved square budget. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace FourHundredMillion
open PrimeTable FixedPoint SelbergCounting ArithmeticSupports

def squarePrimes : List ℕ := sourcePrimes.filter (fun p => decide (19 ≤ p))
def squareSet : Finset ℕ := squarePrimes.toFinset

theorem prefix200_eq_filter : blockPrefix sourceBlock 200 = (List.range' 0 20000).filter primeFlag :=
  sourcePrimes_eq_filter

theorem mem_squarePrimes {p : ℕ} : p ∈ squarePrimes ↔ 19 ≤ p ∧ p < 20000 ∧ p.Prime := by
  rw [squarePrimes,List.mem_filter,mem_sourcePrimes]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,_,hq⟩,h19⟩
    exact ⟨h19,hp,hq⟩
  · rintro ⟨h19,hp,hq⟩
    exact ⟨⟨hp,by omega,hq⟩,h19⟩

theorem mem_squareSet {p : ℕ} : p ∈ squareSet ↔ 19 ≤ p ∧ p < 20000 ∧ p.Prime := by
  rw [squareSet,List.mem_toFinset,mem_squarePrimes]

theorem squarePrimes_nodup : squarePrimes.Nodup :=
  sourcePrimes_nodup.filter _

theorem square_window_subset {N : ℕ} (hN : N ≤ 400000000) :
    squarePrimeWindow N primes.toFinset ⊆ squareSet := by
  intro q hq
  have hd := squarePrimeWindow_subset N primes.toFinset hq
  have hp := (mem_deletionPrimeWindow.mp hd).2.1
  have hsq := (Finset.mem_filter.mp hq).2
  apply mem_squareSet.mpr
  refine ⟨deletion_prime_ge_nineteen hd,?_,hp⟩
  have hle : q ≤ 20000 := by nlinarith
  have hne : q ≠ 20000 := by intro he; subst q; norm_num at hp
  omega

def linearTicks (p : ℕ) : ℤ := ceilDiv (scale*(350000+39*(p : ℤ)^2)) (350000*(p : ℤ)^2)
def bareTicks (p : ℕ) : ℤ := ceilDiv (1547*scale*(8330000+(p : ℤ)^2)) (405*8330000*(p : ℤ)^2)
def squareCostTicks (p : ℕ) : ℤ := 2*min (linearTicks p) (bareTicks p)

def mixedSquareCost (p : ℕ) : ℝ :=
  2*min (1/((p^2 : ℕ) : ℝ)+39/350000) ((1547/405 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/8330000))

theorem linear_ticks_upper {p : ℕ} (hp : 0 < p) :
    1/((p^2 : ℕ) : ℝ)+(39/350000 : ℝ) ≤ (linearTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (350000+39*(p : ℤ)^2) (by positivity : (0 : ℤ) < 350000*(p : ℤ)^2))).2
  change (((350000+39*(p : ℤ)^2 : ℤ) : ℝ)/((350000*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : 1/((p^2 : ℕ) : ℝ)+(39/350000 : ℝ) =
      (((350000+39*(p : ℤ)^2 : ℤ) : ℝ)/((350000*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring_nf
    simp
  rw [he]
  exact h


theorem bare_ticks_upper {p : ℕ} (hp : 0 < p) :
    (1547/405 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/8330000) ≤ (bareTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (1547*(8330000+(p : ℤ)^2)) (by positivity : (0 : ℤ) < 405*8330000*(p : ℤ)^2))).2
  change (((1547*(8330000+(p : ℤ)^2) : ℤ) : ℝ)/((405*8330000*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (1547/405 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/8330000) =
      (((1547*(8330000+(p : ℤ)^2) : ℤ) : ℝ)/((405*8330000*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring
  rw [he]
  have ht : scale*(1547*(8330000+(p : ℤ)^2)) = 1547*scale*(8330000+(p : ℤ)^2) := by ring
  simpa only [rational,bareTicks,ht] using h


theorem mixed_ticks_upper {p : ℕ} (hp : 0 < p) :
    mixedSquareCost p ≤ (squareCostTicks p : ℝ)/(scale : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (min_le_min (linear_ticks_upper hp) (bare_ticks_upper hp))
    (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mixedSquareCost,squareCostTicks,Int.cast_mul,Int.cast_ofNat,Int.cast_min,
    min_div_div_right (by norm_num [scale] : (0 : ℝ) ≤ (scale : ℝ)),mul_div_assoc] using h

/-! Small block certificates avoid reducing one large concatenated list. -/
def squareBlockCount (b : ℕ) : ℕ :=
  ([18, 21, 16, 16, 17, 14, 16, 14, 15, 14, 16, 12, 15, 11, 17, 12, 15, 12, 12, 13, 14, 10, 15, 15, 10, 11, 15, 14, 12, 11, 12, 10, 11, 15, 11, 14, 13, 12, 11, 11, 15, 9, 16, 9, 11, 12, 12, 12, 8, 15, 12, 11, 10, 10, 13, 13, 12, 10, 16, 7, 12, 11, 13, 15, 8, 11, 10, 12, 12, 13, 9, 10, 11, 9, 11, 15, 12, 10, 10, 10, 11, 10, 14, 9, 8, 12, 13, 11, 13, 9, 11, 12, 11, 11, 15, 7, 13, 11, 12, 9, 11, 12, 10, 12, 10, 8, 12, 11, 10, 10, 10, 11, 10, 10, 11, 9, 8, 9, 12, 13, 9, 11, 12, 9, 13, 12, 12, 10, 9, 12, 11, 12, 9, 10, 11, 8, 12, 12, 9, 11, 10, 8, 7, 9, 12, 12, 10, 14, 12, 8, 9, 12, 12, 12, 11, 8, 13, 12, 9, 10, 12, 9, 8, 9, 12, 7, 13, 7, 9, 12, 11, 9, 9, 12, 13, 10, 8, 10, 8, 14, 10, 11, 11, 11, 11, 10, 6, 11, 5, 8, 11, 7, 11, 9, 16, 11, 7, 10, 10, 12] : List ℕ).getD b 0

def squareBlockTicks (b : ℕ) : ℤ :=
  ([26546795974744, 6368925081090, 1977477147352, 1028314444832, 664788925766, 364115789332, 310304683864, 204994015506, 173591600164, 131133845014, 125448557636, 80669719132, 87037914850, 56854648054, 76813375538, 48922243290, 56142238374, 40897482292, 37737288410, 37934950838, 38218540460, 25860065884, 36363274282, 34362004048, 21951505962, 23009487084, 29953543876, 27006380784, 22316567494, 19772900034, 20884197672, 16850712908, 18082079818, 24007672696, 17127859768, 21331492940, 19381886778, 17527425934, 15760765972, 15516389482, 20759807258, 12260350012, 21446182560, 11872442118, 14328958762, 15438282214, 15244459778, 15059003230, 9940747212, 18431218998, 14605191970, 13257780402, 11940053710, 11837858976, 15274078058, 15156480048, 13868382598, 11485746772, 18248544826, 7933075628, 13508234468, 12311809812, 14464938438, 16599341408, 8802442646, 12040960634, 10895149398, 13018979894, 12959211324, 13974623286, 9641863792, 10667353502, 11691469442, 9530093680, 11598224270, 15765821704, 12569733482, 10444301050, 10409511144, 10383506978, 11383351262, 10322164828, 14409167296, 9238952760, 8194837022, 12259536450, 13247477882, 11187606436, 13192054604, 9111712398, 11117113950, 12099941060, 11070724492, 11049287318, 15040260934, 7007184156, 12989575902, 10971386026, 11951145874, 8950467834, 10918693484, 11894862042, 9897715024, 11862508306, 9869535254, 7886157514, 11814397000, 10815539190, 9818614996, 9807930532, 9795664358, 10763947888, 9773606368, 9763843158, 10728070620, 8768834992, 7786456920, 8752085864, 11659196124, 12618362090, 8727674050, 10658563926, 11616172090, 8704659710, 12563141774, 11587688070, 11578651034, 9640953378, 8670317072, 11552423858, 10582413582, 11535456910, 8645478618, 9599733050, 10552449046, 7669380898, 11496488428, 11490232366, 8612238434, 10520666160, 9558015844, 7641791670, 6683132748, 8588085182, 11445082702, 11438327432, 9526981150, 13331021792, 11420654102, 7610317936, 8557304938, 11404717174, 11398917306, 11394400438, 10440172384, 7589525026, 12328102972, 11374494472, 8527675126, 9471770708, 11360777370, 8517498824, 7568513726, 8511293124, 11344078394, 6614996526, 12280591020, 6610427380, 8496104616, 11324486500, 10377318474, 8487665878, 8485096498, 11309607484, 12248307646, 9418784288, 7533024764, 9413537252, 7528686014, 13171568916, 9405362452, 10343248614, 10340571584, 10337952286, 10335177284, 9393185928, 5634297270, 10327187026, 4692996538, 7507237028, 10319789556, 6565500420, 10315164052, 8437552450, 14996933646, 10308027536, 6558075894, 9366953978, 9365005100, 11235431672] : List ℤ).getD b 0

set_option maxRecDepth 30000 in
private theorem square_chunk_00 : ∀ j : Fin 10,
    ((sourceBlock (10*0+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*0+j.val) ∧
    (((sourceBlock (10*0+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*0+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_01 : ∀ j : Fin 10,
    ((sourceBlock (10*1+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*1+j.val) ∧
    (((sourceBlock (10*1+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*1+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_02 : ∀ j : Fin 10,
    ((sourceBlock (10*2+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*2+j.val) ∧
    (((sourceBlock (10*2+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*2+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_03 : ∀ j : Fin 10,
    ((sourceBlock (10*3+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*3+j.val) ∧
    (((sourceBlock (10*3+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*3+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_04 : ∀ j : Fin 10,
    ((sourceBlock (10*4+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*4+j.val) ∧
    (((sourceBlock (10*4+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*4+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_05 : ∀ j : Fin 10,
    ((sourceBlock (10*5+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*5+j.val) ∧
    (((sourceBlock (10*5+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*5+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_06 : ∀ j : Fin 10,
    ((sourceBlock (10*6+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*6+j.val) ∧
    (((sourceBlock (10*6+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*6+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_07 : ∀ j : Fin 10,
    ((sourceBlock (10*7+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*7+j.val) ∧
    (((sourceBlock (10*7+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*7+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_08 : ∀ j : Fin 10,
    ((sourceBlock (10*8+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*8+j.val) ∧
    (((sourceBlock (10*8+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*8+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_09 : ∀ j : Fin 10,
    ((sourceBlock (10*9+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*9+j.val) ∧
    (((sourceBlock (10*9+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*9+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_10 : ∀ j : Fin 10,
    ((sourceBlock (10*10+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*10+j.val) ∧
    (((sourceBlock (10*10+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*10+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_11 : ∀ j : Fin 10,
    ((sourceBlock (10*11+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*11+j.val) ∧
    (((sourceBlock (10*11+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*11+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_12 : ∀ j : Fin 10,
    ((sourceBlock (10*12+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*12+j.val) ∧
    (((sourceBlock (10*12+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*12+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_13 : ∀ j : Fin 10,
    ((sourceBlock (10*13+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*13+j.val) ∧
    (((sourceBlock (10*13+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*13+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_14 : ∀ j : Fin 10,
    ((sourceBlock (10*14+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*14+j.val) ∧
    (((sourceBlock (10*14+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*14+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_15 : ∀ j : Fin 10,
    ((sourceBlock (10*15+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*15+j.val) ∧
    (((sourceBlock (10*15+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*15+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_16 : ∀ j : Fin 10,
    ((sourceBlock (10*16+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*16+j.val) ∧
    (((sourceBlock (10*16+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*16+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_17 : ∀ j : Fin 10,
    ((sourceBlock (10*17+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*17+j.val) ∧
    (((sourceBlock (10*17+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*17+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_18 : ∀ j : Fin 10,
    ((sourceBlock (10*18+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*18+j.val) ∧
    (((sourceBlock (10*18+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*18+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_19 : ∀ j : Fin 10,
    ((sourceBlock (10*19+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*19+j.val) ∧
    (((sourceBlock (10*19+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*19+j.val) := by decide +kernel

private theorem square_chunk_certificate (c : ℕ) (hc : c < 20) : ∀ j : Fin 10,
    ((sourceBlock (10*c+j.val)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (10*c+j.val) ∧
    (((sourceBlock (10*c+j.val)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*c+j.val) := by
  interval_cases c
  · exact square_chunk_00
  · exact square_chunk_01
  · exact square_chunk_02
  · exact square_chunk_03
  · exact square_chunk_04
  · exact square_chunk_05
  · exact square_chunk_06
  · exact square_chunk_07
  · exact square_chunk_08
  · exact square_chunk_09
  · exact square_chunk_10
  · exact square_chunk_11
  · exact square_chunk_12
  · exact square_chunk_13
  · exact square_chunk_14
  · exact square_chunk_15
  · exact square_chunk_16
  · exact square_chunk_17
  · exact square_chunk_18
  · exact square_chunk_19

private theorem square_block_certificate (b : ℕ) (hb : b < 200) :
    ((sourceBlock (b)).filter (fun p => decide (19 ≤ p))).length = squareBlockCount (b) ∧
    (((sourceBlock (b)).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum = squareBlockTicks (b) := by
  have h := square_chunk_certificate (b/10) (by omega) ⟨b%10,Nat.mod_lt _ (by decide)⟩
  have he : 10*(b/10)+b%10 = b := by omega
  simpa only [he] using h

private theorem filtered_prefix_length (n : ℕ) :
    ((blockPrefix sourceBlock n).filter (fun p => decide (19 ≤ p))).length =
      ∑ b ∈ Finset.range n, ((sourceBlock b).filter (fun p => decide (19 ≤ p))).length := by
  induction n with
  | zero => simp [blockPrefix]
  | succ n ih => simp only [blockPrefix,List.filter_append,List.length_append,Finset.sum_range_succ,ih]

private theorem filtered_prefix_sum (n : ℕ) :
    (((blockPrefix sourceBlock n).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum =
      ∑ b ∈ Finset.range n, (((sourceBlock b).filter (fun p => decide (19 ≤ p))).map squareCostTicks).sum := by
  induction n with
  | zero => simp [blockPrefix]
  | succ n ih => simp only [blockPrefix,List.filter_append,List.map_append,List.sum_append,Finset.sum_range_succ,ih]

theorem square_count : squarePrimes.length = 2255 := by
  rw [squarePrimes,sourcePrimes,filtered_prefix_length]
  have h := Finset.sum_congr rfl (fun b hb => (square_block_certificate b (Finset.mem_range.mp hb)).1)
  rw [h]
  decide +kernel

theorem square_ticks : (squarePrimes.map squareCostTicks).sum = 40625764154208 := by
  rw [squarePrimes,sourcePrimes,filtered_prefix_sum]
  have h := Finset.sum_congr rfl (fun b hb => (square_block_certificate b (Finset.mem_range.mp hb)).2)
  rw [h]
  decide +kernel

theorem mixed_square_sum : (∑ p ∈ squareSet, mixedSquareCost p) ≤ (407/10000 : ℝ) := by
  rw [squareSet,List.sum_toFinset _ squarePrimes_nodup]
  have h := list_upper_sum squarePrimes mixedSquareCost squareCostTicks
    (fun p hp => mixed_ticks_upper (mem_squarePrimes.mp hp).2.2.pos)
  rw [square_ticks] at h
  exact h.trans (by norm_num [scale])

end FourHundredMillion
end Rung0
end LogGridDP
end Goldbach
