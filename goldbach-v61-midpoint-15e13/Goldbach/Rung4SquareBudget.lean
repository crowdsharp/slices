import Goldbach.Rung4DeletionCosts

/-! Complete prime window and mixed linear/unsieved square budget. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung4
namespace Budget
open PrimeTable FixedPoint SelbergCounting ArithmeticSupports LogGridDP.Rung0

def squarePrimes : List ℕ := (blockPrefix sourceBlock 180).filter (fun p => decide (23 ≤ p))
def squareSet : Finset ℕ := squarePrimes.toFinset

theorem prefix180_eq_filter : blockPrefix sourceBlock 180 = (List.range' 0 18000).filter primeFlag := by
  rw [prefix_congr (fun b hb => block_certificate b (by omega)),prefix_checked]

theorem mem_squarePrimes {p : ℕ} : p ∈ squarePrimes ↔ 23 ≤ p ∧ p < 18000 ∧ p.Prime := by
  rw [squarePrimes,prefix180_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h11⟩
    exact ⟨h11,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h11,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h11⟩

theorem mem_squareSet {p : ℕ} : p ∈ squareSet ↔ 23 ≤ p ∧ p < 18000 ∧ p.Prime := by
  rw [squareSet,List.mem_toFinset,mem_squarePrimes]

theorem squarePrimes_nodup : squarePrimes.Nodup := by
  rw [squarePrimes,prefix180_eq_filter]
  apply List.Nodup.filter
  exact List.Nodup.filter primeFlag List.nodup_range'

theorem square_window_subset {N : ℕ} (hN : N ≤ 320000000) :
    squarePrimeWindow N primes.toFinset ⊆ squareSet := by
  intro q hq
  have hd := squarePrimeWindow_subset N primes.toFinset hq
  have hp := (mem_deletionPrimeWindow.mp hd).2.1
  have hsq := (Finset.mem_filter.mp hq).2
  apply mem_squareSet.mpr
  refine ⟨deletion_prime_ge_twenty_three hd,?_,hp⟩
  have hle : q ≤ 18000 := by nlinarith
  have hne : q ≠ 18000 := by intro he; subst q; norm_num at hp
  omega

def linearTicks (p : ℕ) : ℤ := ceilDiv (scale*(8333331+3113*(p : ℤ)^2)) (8333331*(p : ℤ)^2)
def bareTicks (p : ℕ) : ℤ := ceilDiv (1729*scale*(8333331+(p : ℤ)^2)) (405*8333331*(p : ℤ)^2)
def squareCostTicks (p : ℕ) : ℤ := 2*min (linearTicks p) (bareTicks p)

def mixedSquareCost (p : ℕ) : ℝ :=
  2*min (1/((p^2 : ℕ) : ℝ)+3113/8333331) ((1729/405 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/8333331))

theorem linear_ticks_upper {p : ℕ} (hp : 0 < p) :
    1/((p^2 : ℕ) : ℝ)+(3113/8333331 : ℝ) ≤ (linearTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (8333331+3113*(p : ℤ)^2) (by positivity : (0 : ℤ) < 8333331*(p : ℤ)^2))).2
  change (((8333331+3113*(p : ℤ)^2 : ℤ) : ℝ)/((8333331*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : 1/((p^2 : ℕ) : ℝ)+(3113/8333331 : ℝ) =
      (((8333331+3113*(p : ℤ)^2 : ℤ) : ℝ)/((8333331*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring_nf
    simp
  rw [he]
  exact h


theorem bare_ticks_upper {p : ℕ} (hp : 0 < p) :
    (1729/405 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/8333331) ≤ (bareTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (1729*(8333331+(p : ℤ)^2)) (by positivity : (0 : ℤ) < 405*8333331*(p : ℤ)^2))).2
  change (((1729*(8333331+(p : ℤ)^2) : ℤ) : ℝ)/((405*8333331*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (1729/405 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/8333331) =
      (((1729*(8333331+(p : ℤ)^2) : ℤ) : ℝ)/((405*8333331*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring
  rw [he]
  have ht : scale*(1729*(8333331+(p : ℤ)^2)) = 1729*scale*(8333331+(p : ℤ)^2) := by ring
  simpa only [rational,bareTicks,ht] using h


theorem mixed_ticks_upper {p : ℕ} (hp : 0 < p) :
    mixedSquareCost p ≤ (squareCostTicks p : ℝ)/(scale : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (min_le_min (linear_ticks_upper hp) (bare_ticks_upper hp))
    (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mixedSquareCost,squareCostTicks,Int.cast_mul,Int.cast_ofNat,Int.cast_min,
    min_div_div_right (by norm_num [scale] : (0 : ℝ) ≤ (scale : ℝ)),mul_div_assoc] using h

/- The large finite evaluation is split into 180 disjoint source blocks.
Each block's length and cost are kernel checked in groups of ten; induction
then identifies the accumulated totals with the original full prime window. -/
private def squareBlockTable : List (ℕ × ℤ) := [
  (17, 29645044621878),
  (21, 9164401463612),
  (16, 2210114962192),
  (16, 1149286059378),
  (17, 742992422478),
  (14, 406947205024),
  (16, 346804561838),
  (14, 229105222514),
  (15, 194007995646),
  (14, 146555620192),
  (16, 140200656050),
  (12, 90155357756),
  (15, 97271523824),
  (11, 63538923320),
  (17, 85843278106),
  (12, 54672884752),
  (15, 62741061876),
  (12, 45704034228),
  (12, 42172052830),
  (13, 42392559942),
  (14, 42709103338),
  (10, 28898329428),
  (15, 40635160832),
  (15, 38398447050),
  (10, 24529938934),
  (11, 25711978710),
  (15, 33471344500),
  (14, 30177866050),
  (12, 24937129448),
  (11, 22094616708),
  (12, 23336245536),
  (10, 18829052578),
  (11, 20204876466),
  (15, 26825959068),
  (11, 19138395234),
  (14, 23835344352),
  (13, 21656782464),
  (12, 19584559470),
  (11, 17610466874),
  (11, 17337340206),
  (15, 23195991812),
  (9, 13699056702),
  (16, 23962707432),
  (9, 13265512582),
  (11, 16010211762),
  (12, 17249634142),
  (12, 17033009064),
  (12, 16825734094),
  (8, 11106969172),
  (15, 20593451990),
  (12, 16318533276),
  (11, 14813012416),
  (10, 13340668770),
  (10, 13226451126),
  (13, 17065702134),
  (13, 16934269064),
  (12, 15495040448),
  (10, 12832913954),
  (16, 20388877022),
  (7, 8863510640),
  (12, 15092521952),
  (11, 13755751166),
  (13, 16161369612),
  (15, 18546059388),
  (8, 9834746420),
  (11, 13453037378),
  (10, 12172834534),
  (12, 14545708014),
  (12, 14478907848),
  (13, 15613370328),
  (9, 10772513280),
  (10, 11918239122),
  (11, 13062429580),
  (9, 10647593742),
  (11, 12958214388),
  (15, 17614478540),
  (12, 14043609088),
  (10, 11668945208),
  (10, 11630062372),
  (10, 11600998894),
  (11, 12718062202),
  (10, 11532440014),
  (14, 16098627454),
  (9, 10322200946),
  (8, 9155657784),
  (12, 13696918282),
  (13, 14800678406),
  (11, 12499288572),
  (13, 14738734740),
  (9, 10179991136),
  (11, 12420502860),
  (12, 13518546964),
  (11, 12368655810),
  (11, 12344696616),
  (15, 16803557678),
  (7, 7828690760),
  (13, 14512435016),
  (11, 12257630468),
  (12, 13352246468),
  (9, 9999776618),
  (11, 12198738802),
  (12, 13289341002),
  (10, 11058054942),
  (12, 13253180948),
  (10, 11026559910),
  (8, 8810663038),
  (12, 13199409484),
  (11, 12083448706),
  (10, 10969649028),
  (10, 10957707568),
  (10, 10943998312),
  (11, 12025787844),
  (10, 10919345270),
  (10, 10908433454),
  (11, 11985689718),
  (9, 9796775210),
  (8, 8699232962),
  (9, 9778055592),
  (12, 13025949686),
  (13, 14097548992),
  (9, 9750771802),
  (11, 11908005766),
  (12, 12977864000),
  (9, 9725049892),
  (13, 14035832166),
  (12, 12946028922),
  (12, 12935928704),
  (10, 10771086048),
  (9, 9686666950),
  (12, 12906615972),
  (11, 11822896558),
  (12, 12887652914),
  (9, 9658906320),
  (10, 10725016262),
  (11, 11789406782),
  (8, 8568383290),
  (12, 12844099904),
  (12, 12837107838),
  (9, 9621755530),
  (11, 11753884734),
  (10, 10678391156),
  (8, 8537548270),
  (7, 7466515658),
  (9, 9594760714),
  (12, 12786646444),
  (12, 12779096436),
  (10, 10643705318),
  (14, 14893641296),
  (12, 12759343896),
  (8, 8502371744),
  (9, 9560359270),
  (12, 12741532036),
  (12, 12735049828),
  (12, 12730001562),
  (11, 11663921104),
  (8, 8479132612),
  (13, 13773141738),
  (12, 12707753722),
  (9, 9527243588),
  (10, 10581999534),
  (12, 12692422842),
  (9, 9515870084),
  (8, 8455649394),
  (9, 9508934300),
  (12, 12673759278),
  (7, 7390363410),
  (13, 13720040144),
  (7, 7385256722),
  (9, 9491958910),
  (12, 12651862458),
  (11, 11593672614),
  (9, 9482527372),
  (9, 9479655722),
  (12, 12635232972),
  (13, 13683958734),
  (10, 10522779418),
  (8, 8415985262),
  (10, 10516915082),
  (8, 8411136066),
  (14, 14715429264)
]

private def squareBlockStats (b : ℕ) : ℕ × ℤ := squareBlockTable.getD b (0,0)

set_option maxRecDepth 30000 in
private theorem square_chunk_00 : ∀ j : Fin 10,
    ((sourceBlock (10*0+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*0+j.val)).1 ∧
    (((sourceBlock (10*0+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*0+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_01 : ∀ j : Fin 10,
    ((sourceBlock (10*1+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*1+j.val)).1 ∧
    (((sourceBlock (10*1+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*1+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_02 : ∀ j : Fin 10,
    ((sourceBlock (10*2+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*2+j.val)).1 ∧
    (((sourceBlock (10*2+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*2+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_03 : ∀ j : Fin 10,
    ((sourceBlock (10*3+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*3+j.val)).1 ∧
    (((sourceBlock (10*3+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*3+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_04 : ∀ j : Fin 10,
    ((sourceBlock (10*4+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*4+j.val)).1 ∧
    (((sourceBlock (10*4+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*4+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_05 : ∀ j : Fin 10,
    ((sourceBlock (10*5+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*5+j.val)).1 ∧
    (((sourceBlock (10*5+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*5+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_06 : ∀ j : Fin 10,
    ((sourceBlock (10*6+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*6+j.val)).1 ∧
    (((sourceBlock (10*6+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*6+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_07 : ∀ j : Fin 10,
    ((sourceBlock (10*7+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*7+j.val)).1 ∧
    (((sourceBlock (10*7+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*7+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_08 : ∀ j : Fin 10,
    ((sourceBlock (10*8+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*8+j.val)).1 ∧
    (((sourceBlock (10*8+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*8+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_09 : ∀ j : Fin 10,
    ((sourceBlock (10*9+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*9+j.val)).1 ∧
    (((sourceBlock (10*9+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*9+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_10 : ∀ j : Fin 10,
    ((sourceBlock (10*10+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*10+j.val)).1 ∧
    (((sourceBlock (10*10+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*10+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_11 : ∀ j : Fin 10,
    ((sourceBlock (10*11+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*11+j.val)).1 ∧
    (((sourceBlock (10*11+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*11+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_12 : ∀ j : Fin 10,
    ((sourceBlock (10*12+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*12+j.val)).1 ∧
    (((sourceBlock (10*12+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*12+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_13 : ∀ j : Fin 10,
    ((sourceBlock (10*13+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*13+j.val)).1 ∧
    (((sourceBlock (10*13+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*13+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_14 : ∀ j : Fin 10,
    ((sourceBlock (10*14+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*14+j.val)).1 ∧
    (((sourceBlock (10*14+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*14+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_15 : ∀ j : Fin 10,
    ((sourceBlock (10*15+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*15+j.val)).1 ∧
    (((sourceBlock (10*15+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*15+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_16 : ∀ j : Fin 10,
    ((sourceBlock (10*16+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*16+j.val)).1 ∧
    (((sourceBlock (10*16+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*16+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_17 : ∀ j : Fin 10,
    ((sourceBlock (10*17+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*17+j.val)).1 ∧
    (((sourceBlock (10*17+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*17+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem square_chunk_certificate (c : ℕ) (hc : c < 18) : ∀ j : Fin 10,
    ((sourceBlock (10*c+j.val)).filter (fun p => decide (23 ≤ p))).length =
      (squareBlockStats (10*c+j.val)).1 ∧
    (((sourceBlock (10*c+j.val)).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats (10*c+j.val)).2 := by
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

private theorem square_block_certificate (b : ℕ) (hb : b < 180) :
    ((sourceBlock b).filter (fun p => decide (23 ≤ p))).length = (squareBlockStats b).1 ∧
    (((sourceBlock b).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      (squareBlockStats b).2 := by
  have h := square_chunk_certificate (b/10) (by omega) ⟨b%10, Nat.mod_lt _ (by decide)⟩
  have he : 10*(b/10)+b%10 = b := by omega
  simpa only [he] using h

private theorem square_prefix_count (n : ℕ) (hn : n ≤ 180) :
    ((blockPrefix sourceBlock n).filter (fun p => decide (23 ≤ p))).length =
      ((List.range n).map (fun b => (squareBlockStats b).1)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [blockPrefix, List.filter_append, List.length_append, List.range_succ,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [ih (by omega), (square_block_certificate n (by omega)).1]

private theorem square_prefix_ticks (n : ℕ) (hn : n ≤ 180) :
    (((blockPrefix sourceBlock n).filter (fun p => decide (23 ≤ p))).map squareCostTicks).sum =
      ((List.range n).map (fun b => (squareBlockStats b).2)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [blockPrefix, List.filter_append, List.map_append, List.sum_append,
      List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (square_block_certificate n (by omega)).2]

set_option maxRecDepth 30000 in
theorem square_count : squarePrimes.length = 2056 := by
  rw [squarePrimes, square_prefix_count 180 (by omega)]
  decide +kernel

set_option maxRecDepth 30000 in
theorem square_ticks : (squarePrimes.map squareCostTicks).sum = 47218083488728 := by
  rw [squarePrimes, square_prefix_ticks 180 (by omega)]
  decide +kernel

theorem mixed_square_sum : (∑ p ∈ squareSet, mixedSquareCost p) ≤ (48/1000 : ℝ) := by
  rw [squareSet,List.sum_toFinset _ squarePrimes_nodup]
  have h := list_upper_sum squarePrimes mixedSquareCost squareCostTicks
    (fun p hp => mixed_ticks_upper (mem_squarePrimes.mp hp).2.2.pos)
  rw [square_ticks] at h
  exact h.trans (by norm_num [scale])

end Budget
end Rung4
end SourcePower
end Goldbach
