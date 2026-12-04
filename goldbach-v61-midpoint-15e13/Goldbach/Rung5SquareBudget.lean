import Goldbach.Rung5DeletionCosts
import Goldbach.PrimeTable32k

/-! Complete prime window and mixed linear/unsieved square budget. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung5
namespace Budget
open PrimeTable (blockPrefix)
open PrimeTable32k FixedPoint SelbergCounting ArithmeticSupports LogGridDP.Rung0

def squarePrimes : List ℕ := (blockPrefix sourceBlock 317).filter (fun p => decide (29 ≤ p))
def squareSet : Finset ℕ := squarePrimes.toFinset

theorem prefix317_eq_filter : blockPrefix sourceBlock 317 = (List.range' 0 31700).filter primeFlag := by
  exact prefix_eq_filter (by norm_num)

theorem mem_squarePrimes {p : ℕ} : p ∈ squarePrimes ↔ 29 ≤ p ∧ p < 31700 ∧ p.Prime := by
  rw [squarePrimes,prefix317_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h11⟩
    exact ⟨h11,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h11,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h11⟩

theorem mem_squareSet {p : ℕ} : p ∈ squareSet ↔ 29 ≤ p ∧ p < 31700 ∧ p.Prime := by
  rw [squareSet,List.mem_toFinset,mem_squarePrimes]

theorem squarePrimes_nodup : squarePrimes.Nodup := by
  rw [squarePrimes,prefix317_eq_filter]
  apply List.Nodup.filter
  exact List.Nodup.filter primeFlag List.nodup_range'

theorem square_window_subset {N : ℕ} (hN : N ≤ 1000000000) :
    squarePrimeWindow N primes.toFinset ⊆ squareSet := by
  intro q hq
  have hd := squarePrimeWindow_subset N primes.toFinset hq
  have hp := (mem_deletionPrimeWindow.mp hd).2.1
  have hsq := (Finset.mem_filter.mp hq).2
  apply mem_squareSet.mpr
  refine ⟨deletion_prime_ge_twenty_nine hd,?_,hp⟩
  have hle : q ≤ 31700 := by nlinarith
  have hne : q ≠ 31700 := by intro he; subst q; norm_num at hp
  omega

def linearTicks (p : ℕ) : ℤ := ceilDiv (scale*(26352311+10226*(p : ℤ)^2)) (26352311*(p : ℤ)^2)
def bareTicks (p : ℕ) : ℤ := ceilDiv (5681*scale*(26352311+(p : ℤ)^2)) (1215*26352311*(p : ℤ)^2)
def squareCostTicks (p : ℕ) : ℤ := 2*min (linearTicks p) (bareTicks p)

def mixedSquareCost (p : ℕ) : ℝ :=
  2*min (1/((p^2 : ℕ) : ℝ)+10226/26352311) ((5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/26352311))

theorem linear_ticks_upper {p : ℕ} (hp : 0 < p) :
    1/((p^2 : ℕ) : ℝ)+(10226/26352311 : ℝ) ≤ (linearTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (26352311+10226*(p : ℤ)^2) (by positivity : (0 : ℤ) < 26352311*(p : ℤ)^2))).2
  change (((26352311+10226*(p : ℤ)^2 : ℤ) : ℝ)/((26352311*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : 1/((p^2 : ℕ) : ℝ)+(10226/26352311 : ℝ) =
      (((26352311+10226*(p : ℤ)^2 : ℤ) : ℝ)/((26352311*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring_nf
    simp
  rw [he]
  exact h


theorem bare_ticks_upper {p : ℕ} (hp : 0 < p) :
    (5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/26352311) ≤ (bareTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (5681*(26352311+(p : ℤ)^2)) (by positivity : (0 : ℤ) < 1215*26352311*(p : ℤ)^2))).2
  change (((5681*(26352311+(p : ℤ)^2) : ℤ) : ℝ)/((1215*26352311*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/26352311) =
      (((5681*(26352311+(p : ℤ)^2) : ℤ) : ℝ)/((1215*26352311*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring
  rw [he]
  have ht : scale*(5681*(26352311+(p : ℤ)^2)) = 5681*scale*(26352311+(p : ℤ)^2) := by ring
  simpa only [rational,bareTicks,ht] using h


theorem mixed_ticks_upper {p : ℕ} (hp : 0 < p) :
    mixedSquareCost p ≤ (squareCostTicks p : ℝ)/(scale : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (min_le_min (linear_ticks_upper hp) (bare_ticks_upper hp))
    (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mixedSquareCost,squareCostTicks,Int.cast_mul,Int.cast_ofNat,Int.cast_min,
    min_div_div_right (by norm_num [scale] : (0 : ℝ) ≤ (scale : ℝ)),mul_div_assoc] using h

/- Complete finite sums, kernel checked in blocks and assembled by induction. -/
private def squareBlockTable : List (ℕ × ℤ) := [
  (16, 25632065517114),
  (21, 10021088073986),
  (16, 2408325126964),
  (16, 1246464900072),
  (17, 800709320176),
  (14, 434961729014),
  (16, 367556593232),
  (14, 240182414832),
  (15, 200975284028),
  (14, 149770945630),
  (16, 141276124996),
  (12, 89533851438),
  (15, 95025814894),
  (11, 61149829392),
  (17, 80974543008),
  (12, 50672095294),
  (15, 57206737516),
  (12, 40849068524),
  (12, 36980707946),
  (13, 36454904832),
  (14, 36034284314),
  (10, 23977442228),
  (15, 32995512574),
  (15, 30545778418),
  (10, 19193014538),
  (11, 19720318624),
  (15, 25149428008),
  (14, 22309595852),
  (12, 18104363292),
  (11, 15758445958),
  (12, 16351014242),
  (10, 12949186628),
  (11, 13688730454),
  (15, 17871148728),
  (11, 12520679582),
  (14, 15363024468),
  (13, 13744291406),
  (12, 12242024746),
  (11, 10847234236),
  (11, 10548095508),
  (15, 13895470306),
  (9, 8097930620),
  (16, 13967895552),
  (9, 7623096584),
  (11, 9094573874),
  (12, 9684725570),
  (12, 9447469536),
  (12, 9220454090),
  (8, 6026288514),
  (15, 11045069544),
  (12, 8664948436),
  (11, 7783355550),
  (10, 6938099596),
  (10, 6813004082),
  (13, 8715965324),
  (13, 8572014820),
  (12, 7763027726),
  (10, 6381987178),
  (16, 10053700342),
  (7, 4336478176),
  (12, 7322174128),
  (11, 6625402746),
  (13, 7725505902),
  (15, 8802687176),
  (8, 4632901690),
  (11, 6293859076),
  (10, 5659043052),
  (12, 6723282674),
  (12, 6650120586),
  (13, 7125316204),
  (9, 4892668772),
  (10, 5380200460),
  (11, 5866050532),
  (9, 4755852144),
  (11, 5751910084),
  (15, 7782384348),
  (12, 6173364804),
  (10, 5107164268),
  (10, 5064578304),
  (10, 5032746870),
  (11, 5488886262),
  (10, 4957658576),
  (14, 6889477390),
  (9, 4399469556),
  (8, 3889137946),
  (12, 5793655826),
  (13, 6235225048),
  (11, 5249277046),
  (13, 6167381988),
  (9, 4243715950),
  (11, 5162987932),
  (12, 5598296760),
  (11, 5106203074),
  (11, 5079962050),
  (15, 6894232918),
  (7, 3203104020),
  (13, 5919529912),
  (11, 4984603890),
  (12, 5416158122),
  (9, 4046338148),
  (11, 4920103492),
  (12, 5347261664),
  (10, 4438093974),
  (12, 5307657792),
  (10, 4403599414),
  (8, 3511286558),
  (12, 5248765238),
  (11, 4793833386),
  (10, 4341268456),
  (10, 4328189708),
  (10, 4313174816),
  (11, 4730681008),
  (10, 4286173864),
  (10, 4274222820),
  (11, 4686764016),
  (9, 3824003270),
  (8, 3389244094),
  (9, 3803500836),
  (12, 5058785456),
  (13, 5465130934),
  (9, 3773618582),
  (11, 4601681598),
  (12, 5006120172),
  (9, 3745446972),
  (13, 5397536314),
  (12, 4971253186),
  (12, 4960191050),
  (10, 4123794710),
  (9, 3703408508),
  (12, 4928086630),
  (11, 4508466748),
  (12, 4907317566),
  (9, 3673004012),
  (10, 4073337326),
  (11, 4471787470),
  (8, 3245932548),
  (12, 4859616652),
  (12, 4851958670),
  (9, 3632315048),
  (11, 4432882368),
  (10, 4022271732),
  (8, 3212160862),
  (7, 2806436046),
  (9, 3602749302),
  (12, 4796691434),
  (12, 4788422376),
  (10, 3984282486),
  (14, 5569730648),
  (12, 4766788638),
  (8, 3173634186),
  (9, 3565071528),
  (12, 4747280410),
  (12, 4740180854),
  (12, 4734651796),
  (11, 4334350770),
  (8, 3148181804),
  (13, 5109827750),
  (12, 4710285116),
  (9, 3528801978),
  (10, 3916699952),
  (12, 4693494150),
  (9, 3516345272),
  (8, 3122462090),
  (9, 3508748938),
  (12, 4673053108),
  (7, 2723031206),
  (13, 5051668864),
  (7, 2717438168),
  (9, 3490156844),
  (12, 4649070872),
  (11, 4257411950),
  (9, 3479827072),
  (9, 3476681924),
  (12, 4630857626),
  (13, 5012151126),
  (10, 3851839834),
  (8, 3079020422),
  (10, 3845416986),
  (8, 3073709398),
  (14, 5374546040),
  (10, 3835410298),
  (11, 4215707388),
  (11, 4212430464),
  (11, 4209224204),
  (11, 4205827356),
  (10, 3820505140),
  (6, 2290327052),
  (11, 4196046564),
  (5, 1905850224),
  (8, 3047453920),
  (11, 4186991400),
  (7, 2662443538),
  (11, 4181329368),
  (9, 3418483746),
  (16, 6073436800),
  (11, 4172593630),
  (7, 2653355250),
  (10, 3788394882),
  (10, 3786009284),
  (12, 4540059780),
  (9, 3403224950),
  (13, 4912915102),
  (9, 3399012580),
  (12, 4529124610),
  (8, 3017848546),
  (10, 3770132270),
  (7, 2637535850),
  (12, 4519065440),
  (9, 3387142660),
  (9, 3385569726),
  (11, 4135954154),
  (13, 4884883750),
  (7, 2629029184),
  (11, 4129085926),
  (10, 3751723430),
  (13, 4874904926),
  (9, 3373494560),
  (11, 4120930704),
  (11, 4118966252),
  (8, 2994091730),
  (13, 4863218012),
  (12, 4487117036),
  (9, 3363495664),
  (9, 3362152668),
  (8, 2987306866),
  (9, 3359375018),
  (12, 4476992356),
  (11, 4102282206),
  (8, 2982251042),
  (9, 3353632186),
  (16, 5959476906),
  (8, 2978377942),
  (10, 3721588668),
  (9, 3348159084),
  (6, 2231172884),
  (12, 4460562808),
  (12, 4459006946),
  (9, 3342909104),
  (13, 4826887622),
  (9, 3340494778),
  (13, 4823389110),
  (12, 4450889878),
  (7, 2595451934),
  (8, 2965000072),
  (10, 3705099562),
  (8, 2963090960),
  (9, 3332156712),
  (8, 2960911402),
  (8, 2960053522),
  (11, 4068737050),
  (8, 2958086208),
  (11, 4066112058),
  (7, 2586779152),
  (12, 4433132478),
  (10, 3693067278),
  (8, 2953397966),
  (12, 4429001668),
  (10, 3689628630),
  (8, 2950869522),
  (12, 4425013454),
  (8, 2949199136),
  (11, 4053939168),
  (11, 4052761812),
  (10, 3683266566),
  (10, 3682303038),
  (8, 2944996808),
  (10, 3680134050),
  (11, 4047405640),
  (12, 4413982280),
  (10, 3677355960),
  (10, 3676398342),
  (8, 2940430988),
  (10, 3674452228),
  (5, 1836781672),
  (10, 3672761728),
  (8, 2937499590),
  (9, 3303794130),
  (14, 5137981112),
  (9, 3302354872),
  (11, 4035179398),
  (11, 4034165886),
  (7, 2566667888),
  (9, 3299190836),
  (7, 2565510932),
  (11, 4030612018),
  (12, 4395960480),
  (14, 5127623194),
  (10, 3661773542),
  (9, 3294923102),
  (8, 2928253736),
  (9, 3293583468),
  (11, 4024557542),
  (10, 3657987362),
  (11, 4022876160),
  (9, 3290871448),
  (10, 3655664254),
  (8, 2923996108),
  (7, 2558001818),
  (10, 3653570284),
  (7, 2557017274),
  (9, 3286924744),
  (12, 4381831180),
  (9, 3285753828),
  (9, 3285165980),
  (9, 3284480402),
  (9, 3283949174),
  (9, 3283282326),
  (8, 2918065660),
  (13, 4740967298),
  (8, 2916997436),
  (10, 3645595288),
  (12, 4373924920),
  (11, 4008829898),
  (12, 4372496808),
  (4, 1457197236),
  (10, 3642613068),
  (10, 3641976350)
]

private def squareBlockStats (b : ℕ) : ℕ × ℤ := squareBlockTable.getD b (0, 0)

set_option maxRecDepth 30000 in
private theorem square_chunk_00 : ∀ j : Fin 10, 10*0+j.val < 317 →
    ((sourceBlock (10*0+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*0+j.val)).1 ∧
    (((sourceBlock (10*0+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*0+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_01 : ∀ j : Fin 10, 10*1+j.val < 317 →
    ((sourceBlock (10*1+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*1+j.val)).1 ∧
    (((sourceBlock (10*1+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*1+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_02 : ∀ j : Fin 10, 10*2+j.val < 317 →
    ((sourceBlock (10*2+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*2+j.val)).1 ∧
    (((sourceBlock (10*2+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*2+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_03 : ∀ j : Fin 10, 10*3+j.val < 317 →
    ((sourceBlock (10*3+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*3+j.val)).1 ∧
    (((sourceBlock (10*3+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*3+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_04 : ∀ j : Fin 10, 10*4+j.val < 317 →
    ((sourceBlock (10*4+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*4+j.val)).1 ∧
    (((sourceBlock (10*4+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*4+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_05 : ∀ j : Fin 10, 10*5+j.val < 317 →
    ((sourceBlock (10*5+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*5+j.val)).1 ∧
    (((sourceBlock (10*5+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*5+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_06 : ∀ j : Fin 10, 10*6+j.val < 317 →
    ((sourceBlock (10*6+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*6+j.val)).1 ∧
    (((sourceBlock (10*6+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*6+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_07 : ∀ j : Fin 10, 10*7+j.val < 317 →
    ((sourceBlock (10*7+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*7+j.val)).1 ∧
    (((sourceBlock (10*7+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*7+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_08 : ∀ j : Fin 10, 10*8+j.val < 317 →
    ((sourceBlock (10*8+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*8+j.val)).1 ∧
    (((sourceBlock (10*8+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*8+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_09 : ∀ j : Fin 10, 10*9+j.val < 317 →
    ((sourceBlock (10*9+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*9+j.val)).1 ∧
    (((sourceBlock (10*9+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*9+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_10 : ∀ j : Fin 10, 10*10+j.val < 317 →
    ((sourceBlock (10*10+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*10+j.val)).1 ∧
    (((sourceBlock (10*10+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*10+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_11 : ∀ j : Fin 10, 10*11+j.val < 317 →
    ((sourceBlock (10*11+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*11+j.val)).1 ∧
    (((sourceBlock (10*11+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*11+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_12 : ∀ j : Fin 10, 10*12+j.val < 317 →
    ((sourceBlock (10*12+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*12+j.val)).1 ∧
    (((sourceBlock (10*12+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*12+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_13 : ∀ j : Fin 10, 10*13+j.val < 317 →
    ((sourceBlock (10*13+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*13+j.val)).1 ∧
    (((sourceBlock (10*13+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*13+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_14 : ∀ j : Fin 10, 10*14+j.val < 317 →
    ((sourceBlock (10*14+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*14+j.val)).1 ∧
    (((sourceBlock (10*14+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*14+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_15 : ∀ j : Fin 10, 10*15+j.val < 317 →
    ((sourceBlock (10*15+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*15+j.val)).1 ∧
    (((sourceBlock (10*15+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*15+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_16 : ∀ j : Fin 10, 10*16+j.val < 317 →
    ((sourceBlock (10*16+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*16+j.val)).1 ∧
    (((sourceBlock (10*16+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*16+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_17 : ∀ j : Fin 10, 10*17+j.val < 317 →
    ((sourceBlock (10*17+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*17+j.val)).1 ∧
    (((sourceBlock (10*17+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*17+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_18 : ∀ j : Fin 10, 10*18+j.val < 317 →
    ((sourceBlock (10*18+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*18+j.val)).1 ∧
    (((sourceBlock (10*18+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*18+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_19 : ∀ j : Fin 10, 10*19+j.val < 317 →
    ((sourceBlock (10*19+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*19+j.val)).1 ∧
    (((sourceBlock (10*19+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*19+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_20 : ∀ j : Fin 10, 10*20+j.val < 317 →
    ((sourceBlock (10*20+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*20+j.val)).1 ∧
    (((sourceBlock (10*20+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*20+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_21 : ∀ j : Fin 10, 10*21+j.val < 317 →
    ((sourceBlock (10*21+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*21+j.val)).1 ∧
    (((sourceBlock (10*21+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*21+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_22 : ∀ j : Fin 10, 10*22+j.val < 317 →
    ((sourceBlock (10*22+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*22+j.val)).1 ∧
    (((sourceBlock (10*22+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*22+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_23 : ∀ j : Fin 10, 10*23+j.val < 317 →
    ((sourceBlock (10*23+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*23+j.val)).1 ∧
    (((sourceBlock (10*23+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*23+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_24 : ∀ j : Fin 10, 10*24+j.val < 317 →
    ((sourceBlock (10*24+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*24+j.val)).1 ∧
    (((sourceBlock (10*24+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*24+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_25 : ∀ j : Fin 10, 10*25+j.val < 317 →
    ((sourceBlock (10*25+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*25+j.val)).1 ∧
    (((sourceBlock (10*25+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*25+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_26 : ∀ j : Fin 10, 10*26+j.val < 317 →
    ((sourceBlock (10*26+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*26+j.val)).1 ∧
    (((sourceBlock (10*26+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*26+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_27 : ∀ j : Fin 10, 10*27+j.val < 317 →
    ((sourceBlock (10*27+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*27+j.val)).1 ∧
    (((sourceBlock (10*27+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*27+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_28 : ∀ j : Fin 10, 10*28+j.val < 317 →
    ((sourceBlock (10*28+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*28+j.val)).1 ∧
    (((sourceBlock (10*28+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*28+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_29 : ∀ j : Fin 10, 10*29+j.val < 317 →
    ((sourceBlock (10*29+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*29+j.val)).1 ∧
    (((sourceBlock (10*29+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*29+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_30 : ∀ j : Fin 10, 10*30+j.val < 317 →
    ((sourceBlock (10*30+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*30+j.val)).1 ∧
    (((sourceBlock (10*30+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*30+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_31 : ∀ j : Fin 10, 10*31+j.val < 317 →
    ((sourceBlock (10*31+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*31+j.val)).1 ∧
    (((sourceBlock (10*31+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*31+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem square_chunk_certificate (c : ℕ) (hc : c < 32) :
    ∀ j : Fin 10, 10*c+j.val < 317 →
    ((sourceBlock (10*c+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*c+j.val)).1 ∧
    (((sourceBlock (10*c+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*c+j.val)).2 := by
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
  · exact square_chunk_20
  · exact square_chunk_21
  · exact square_chunk_22
  · exact square_chunk_23
  · exact square_chunk_24
  · exact square_chunk_25
  · exact square_chunk_26
  · exact square_chunk_27
  · exact square_chunk_28
  · exact square_chunk_29
  · exact square_chunk_30
  · exact square_chunk_31

private theorem square_block_certificate (b : ℕ) (hb : b < 317) :
    ((sourceBlock (b)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (b)).1 ∧
    (((sourceBlock (b)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (b)).2 := by
  have he : 10*(b/10)+b%10 = b := by omega
  have h := square_chunk_certificate (b/10) (by omega) ⟨b%10,Nat.mod_lt _ (by decide)⟩ (show 10*(b/10)+b%10 < 317 from by omega)
  simpa only [he] using h

private theorem square_prefix_count (n : ℕ) (hn : n ≤ 317) :
    ((blockPrefix sourceBlock n).filter (fun p => decide (29 ≤ p))).length = ((List.range n).map (fun b => (squareBlockStats b).1)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PrimeTable.blockPrefix, List.filter_append, List.length_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (square_block_certificate n (by omega)).1]

set_option maxRecDepth 30000 in
theorem square_count : squarePrimes.length = 3400 := by
  rw [squarePrimes, square_prefix_count 317 (by omega)]
  decide +kernel

private theorem square_prefix_ticks (n : ℕ) (hn : n ≤ 317) :
    (((blockPrefix sourceBlock n).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = ((List.range n).map (fun b => (squareBlockStats b).2)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PrimeTable.blockPrefix, List.filter_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (square_block_certificate n (by omega)).2]

set_option maxRecDepth 30000 in
theorem square_ticks : (squarePrimes.map squareCostTicks).sum = 43813628879326 := by
  rw [squarePrimes, square_prefix_ticks 317 (by omega)]
  decide +kernel



theorem mixed_square_sum : (∑ p ∈ squareSet, mixedSquareCost p) ≤ (44/1000 : ℝ) := by
  rw [squareSet,List.sum_toFinset _ squarePrimes_nodup]
  have h := list_upper_sum squarePrimes mixedSquareCost squareCostTicks
    (fun p hp => mixed_ticks_upper (mem_squarePrimes.mp hp).2.2.pos)
  rw [square_ticks] at h
  exact h.trans (by norm_num [scale])

end Budget
end Rung5
end SourcePower
end Goldbach
