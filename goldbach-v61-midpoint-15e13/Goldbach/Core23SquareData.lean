import Goldbach.Core23Costs

/-! Complete prime window and mixed linear/unsieved square budget. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
open PrimeTable FixedPoint SelbergCounting ArithmeticSupports

def squarePrimes : List ℕ := sourcePrimes.filter (fun p => decide (29 ≤ p))
def squareSet : Finset ℕ := squarePrimes.toFinset

theorem prefix200_eq_filter : blockPrefix sourceBlock 200 = (List.range' 0 20000).filter primeFlag :=
  sourcePrimes_eq_filter

theorem mem_squarePrimes {p : ℕ} : p ∈ squarePrimes ↔ 29 ≤ p ∧ p < 20000 ∧ p.Prime := by
  rw [squarePrimes,List.mem_filter,mem_sourcePrimes]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,_,hq⟩,h19⟩
    exact ⟨h19,hp,hq⟩
  · rintro ⟨h19,hp,hq⟩
    exact ⟨⟨hp,by omega,hq⟩,h19⟩

theorem mem_squareSet {p : ℕ} : p ∈ squareSet ↔ 29 ≤ p ∧ p < 20000 ∧ p.Prime := by
  rw [squareSet,List.mem_toFinset,mem_squarePrimes]

theorem squarePrimes_nodup : squarePrimes.Nodup :=
  sourcePrimes_nodup.filter _

def linearTicks (p : ℕ) : ℤ := ceilDiv (scale*(55550000+17043*(p : ℤ)^2)) (55550000*(p : ℤ)^2)
def bareTicks (p : ℕ) : ℤ := ceilDiv (5681*scale*(33330000+(p : ℤ)^2)) (1215*33330000*(p : ℤ)^2)
def squareCostTicks (p : ℕ) : ℤ := 2*min (linearTicks p) (bareTicks p)

def mixedSquareCost (p : ℕ) : ℝ :=
  2*min (1/((p^2 : ℕ) : ℝ)+17043/55550000) ((5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/33330000))

theorem linear_ticks_upper {p : ℕ} (hp : 0 < p) :
    1/((p^2 : ℕ) : ℝ)+(17043/55550000 : ℝ) ≤ (linearTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (55550000+17043*(p : ℤ)^2) (by positivity : (0 : ℤ) < 55550000*(p : ℤ)^2))).2
  change (((55550000+17043*(p : ℤ)^2 : ℤ) : ℝ)/((55550000*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : 1/((p^2 : ℕ) : ℝ)+(17043/55550000 : ℝ) =
      (((55550000+17043*(p : ℤ)^2 : ℤ) : ℝ)/((55550000*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring_nf
    simp
  rw [he]
  exact h


theorem bare_ticks_upper {p : ℕ} (hp : 0 < p) :
    (5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/33330000) ≤ (bareTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (5681*(33330000+(p : ℤ)^2)) (by positivity : (0 : ℤ) < 1215*33330000*(p : ℤ)^2))).2
  change (((5681*(33330000+(p : ℤ)^2) : ℤ) : ℝ)/((1215*33330000*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/33330000) =
      (((5681*(33330000+(p : ℤ)^2) : ℤ) : ℝ)/((1215*33330000*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring
  rw [he]
  have ht : scale*(5681*(33330000+(p : ℤ)^2)) = 5681*scale*(33330000+(p : ℤ)^2) := by ring
  simpa only [rational,bareTicks,ht] using h


theorem mixed_ticks_upper {p : ℕ} (hp : 0 < p) :
    mixedSquareCost p ≤ (squareCostTicks p : ℝ)/(scale : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (min_le_min (linear_ticks_upper hp) (bare_ticks_upper hp))
    (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mixedSquareCost,squareCostTicks,Int.cast_mul,Int.cast_ofNat,Int.cast_min,
    min_div_div_right (by norm_num [scale] : (0 : ℝ) ≤ (scale : ℝ)),mul_div_assoc] using h

/-! Small block certificates avoid reducing one large concatenated list. -/
def squareBlockCount (b : ℕ) : ℕ :=
  ([16, 21, 16, 16, 17, 14, 16, 14, 15, 14, 16, 12, 15, 11, 17, 12, 15, 12, 12, 13, 14, 10, 15, 15, 10, 11, 15, 14, 12, 11, 12, 10, 11, 15, 11, 14, 13, 12, 11, 11, 15, 9, 16, 9, 11, 12, 12, 12, 8, 15, 12, 11, 10, 10, 13, 13, 12, 10, 16, 7, 12, 11, 13, 15, 8, 11, 10, 12, 12, 13, 9, 10, 11, 9, 11, 15, 12, 10, 10, 10, 11, 10, 14, 9, 8, 12, 13, 11, 13, 9, 11, 12, 11, 11, 15, 7, 13, 11, 12, 9, 11, 12, 10, 12, 10, 8, 12, 11, 10, 10, 10, 11, 10, 10, 11, 9, 8, 9, 12, 13, 9, 11, 12, 9, 13, 12, 12, 10, 9, 12, 11, 12, 9, 10, 11, 8, 12, 12, 9, 11, 10, 8, 7, 9, 12, 12, 10, 14, 12, 8, 9, 12, 12, 12, 11, 8, 13, 12, 9, 10, 12, 9, 8, 9, 12, 7, 13, 7, 9, 12, 11, 9, 9, 12, 13, 10, 8, 10, 8, 14, 10, 11, 11, 11, 11, 10, 6, 11, 5, 8, 11, 7, 11, 9, 16, 11, 7, 10, 10, 12] : List ℕ).getD b 0

def squareBlockTicks (b : ℕ) : ℤ :=
  ([23032232636816, 9798381278894, 2407136471260, 1245276244366, 799446373492, 433921655280, 366367937536, 239142341098, 199860919314, 148730871894, 140087469294, 88642359664, 93911450170, 60332628598, 79711596322, 49780603518, 56092372798, 39957576748, 36089216172, 35489122070, 34994210578, 23234532414, 31881147852, 29431413698, 18450104726, 18903117830, 24035063292, 21269522114, 17212871516, 14941245168, 15459522464, 12206276814, 12871529664, 16756784010, 11703478786, 14322950730, 12778508648, 11350532972, 10030033440, 9730894710, 12781105584, 7429311788, 12779239854, 6954477754, 8277373080, 8793233804, 8555977758, 8328962318, 5431960666, 9930704834, 7773456660, 6966154748, 6195189786, 6070094276, 7750182568, 7606232066, 6871535944, 5639077364, 8865044648, 3816441304, 6430682350, 5808201952, 6759723142, 7688322454, 4038573842, 5476658284, 4916133238, 5831790900, 5758628816, 6159533446, 4224049942, 4637290646, 5048849738, 4087233310, 4934709292, 6668019628, 5281873024, 4364254456, 4321668488, 4289837060, 4671685468, 4214748768, 5849403652, 3730850726, 3294810092, 4902164050, 5269442298, 4432076252, 5201599234, 3575097118, 4345787134, 4706804986, 4289002276, 4262761256, 5779868206, 2683067152, 4953747158, 4167403094, 4524666344, 3377719316, 4102902694, 4455769892, 3695184160, 4416166014, 3660689600, 2916958706, 4357273458, 3976632590, 3598358640, 3585279896, 3570265002, 3913480214, 3543264046, 3531313004, 3869563220, 3155384440, 2794916244, 3134882002, 4167293678, 4499348178, 3104999756, 3784480798, 4114628402, 3076828138, 4431753558, 4079761414, 4068699272, 3380884896, 3034789676, 4036594856, 3691265950, 4015825788, 3004385182, 3330427518, 3654586676, 2651604698, 3968124872, 3960466890, 2963696218, 3615681572, 3279361920, 2617833012, 2286399182, 2934130470, 3905199658, 3896930598, 3241372672, 4529656908, 3875296862, 2579306338, 2896452692, 3855788638, 3848689080, 3843160018, 3517149976, 2553853956, 4144044994, 3818793338, 2860183144, 3173790142, 3802002372, 2847726436, 2528134242, 2840130110, 3781561330, 2202994338, 4085886108, 2197401298, 2821538010, 3757579096, 3440211158, 2811208240, 2808063090, 3739365854, 4046368372, 3108930020, 2484692572, 3102507176, 2479381546, 4334472300, 3092500490, 3398506596, 3395229668, 3392023412, 3388626558, 3077595328, 1844581164, 3378845770, 1534395318, 2453126068, 3369790606, 2142406670, 3364128576, 2749864912, 4884781104, 3355392836, 2133318380, 3045485068, 3043099468, 3648568006] : List ℤ).getD b 0

set_option maxRecDepth 30000 in
private theorem square_chunk_00 : ∀ j : Fin 10,
    ((sourceBlock (10*0+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*0+j.val) ∧
    (((sourceBlock (10*0+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*0+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_01 : ∀ j : Fin 10,
    ((sourceBlock (10*1+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*1+j.val) ∧
    (((sourceBlock (10*1+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*1+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_02 : ∀ j : Fin 10,
    ((sourceBlock (10*2+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*2+j.val) ∧
    (((sourceBlock (10*2+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*2+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_03 : ∀ j : Fin 10,
    ((sourceBlock (10*3+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*3+j.val) ∧
    (((sourceBlock (10*3+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*3+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_04 : ∀ j : Fin 10,
    ((sourceBlock (10*4+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*4+j.val) ∧
    (((sourceBlock (10*4+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*4+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_05 : ∀ j : Fin 10,
    ((sourceBlock (10*5+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*5+j.val) ∧
    (((sourceBlock (10*5+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*5+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_06 : ∀ j : Fin 10,
    ((sourceBlock (10*6+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*6+j.val) ∧
    (((sourceBlock (10*6+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*6+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_07 : ∀ j : Fin 10,
    ((sourceBlock (10*7+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*7+j.val) ∧
    (((sourceBlock (10*7+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*7+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_08 : ∀ j : Fin 10,
    ((sourceBlock (10*8+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*8+j.val) ∧
    (((sourceBlock (10*8+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*8+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_09 : ∀ j : Fin 10,
    ((sourceBlock (10*9+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*9+j.val) ∧
    (((sourceBlock (10*9+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*9+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_10 : ∀ j : Fin 10,
    ((sourceBlock (10*10+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*10+j.val) ∧
    (((sourceBlock (10*10+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*10+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_11 : ∀ j : Fin 10,
    ((sourceBlock (10*11+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*11+j.val) ∧
    (((sourceBlock (10*11+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*11+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_12 : ∀ j : Fin 10,
    ((sourceBlock (10*12+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*12+j.val) ∧
    (((sourceBlock (10*12+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*12+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_13 : ∀ j : Fin 10,
    ((sourceBlock (10*13+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*13+j.val) ∧
    (((sourceBlock (10*13+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*13+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_14 : ∀ j : Fin 10,
    ((sourceBlock (10*14+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*14+j.val) ∧
    (((sourceBlock (10*14+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*14+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_15 : ∀ j : Fin 10,
    ((sourceBlock (10*15+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*15+j.val) ∧
    (((sourceBlock (10*15+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*15+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_16 : ∀ j : Fin 10,
    ((sourceBlock (10*16+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*16+j.val) ∧
    (((sourceBlock (10*16+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*16+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_17 : ∀ j : Fin 10,
    ((sourceBlock (10*17+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*17+j.val) ∧
    (((sourceBlock (10*17+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*17+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_18 : ∀ j : Fin 10,
    ((sourceBlock (10*18+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*18+j.val) ∧
    (((sourceBlock (10*18+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*18+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_19 : ∀ j : Fin 10,
    ((sourceBlock (10*19+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*19+j.val) ∧
    (((sourceBlock (10*19+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*19+j.val) := by decide +kernel

private theorem square_chunk_certificate (c : ℕ) (hc : c < 20) : ∀ j : Fin 10,
    ((sourceBlock (10*c+j.val)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (10*c+j.val) ∧
    (((sourceBlock (10*c+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (10*c+j.val) := by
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
    ((sourceBlock (b)).filter (fun p => decide (29 ≤ p))).length = squareBlockCount (b) ∧
    (((sourceBlock (b)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = squareBlockTicks (b) := by
  have h := square_chunk_certificate (b/10) (by omega) ⟨b%10,Nat.mod_lt _ (by decide)⟩
  have he : 10*(b/10)+b%10 = b := by omega
  simpa only [he] using h

private theorem filtered_prefix_length (n : ℕ) :
    ((blockPrefix sourceBlock n).filter (fun p => decide (29 ≤ p))).length =
      ∑ b ∈ Finset.range n, ((sourceBlock b).filter (fun p => decide (29 ≤ p))).length := by
  induction n with
  | zero => simp [blockPrefix]
  | succ n ih => simp only [blockPrefix,List.filter_append,List.length_append,Finset.sum_range_succ,ih]

private theorem filtered_prefix_sum (n : ℕ) :
    (((blockPrefix sourceBlock n).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum =
      ∑ b ∈ Finset.range n, (((sourceBlock b).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum := by
  induction n with
  | zero => simp [blockPrefix]
  | succ n ih => simp only [blockPrefix,List.filter_append,List.map_append,List.sum_append,Finset.sum_range_succ,ih]

theorem square_count : squarePrimes.length = 2253 := by
  rw [squarePrimes,sourcePrimes,filtered_prefix_length]
  have h := Finset.sum_congr rfl (fun b hb => (square_block_certificate b (Finset.mem_range.mp hb)).1)
  rw [h]
  decide +kernel

theorem square_ticks : (squarePrimes.map squareCostTicks).sum = 40402413587194 := by
  rw [squarePrimes,sourcePrimes,filtered_prefix_sum]
  have h := Finset.sum_congr rfl (fun b hb => (square_block_certificate b (Finset.mem_range.mp hb)).2)
  rw [h]
  decide +kernel

theorem mixed_square_sum : (∑ p ∈ squareSet, mixedSquareCost p) ≤ (405/10000 : ℝ) := by
  rw [squareSet,List.sum_toFinset _ squarePrimes_nodup]
  have h := list_upper_sum squarePrimes mixedSquareCost squareCostTicks
    (fun p hp => mixed_ticks_upper (mem_squarePrimes.mp hp).2.2.pos)
  rw [square_ticks] at h
  exact h.trans (by norm_num [scale])

end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
