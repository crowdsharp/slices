import Goldbach.Rung5RichertWeights
import Goldbach.PrimeRatio32kCoarse

/-! Complete prime window for a Richert cutoff A<=log(25800), after the
fixed {5,7,11,13,17,19,23} core and the coprime-to-six wheel. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung5
namespace Budget
open ArithmeticSupports SelbergCounting PrimeTable32k LogGridDP.Rung0
open PrimeTable (blockPrefix)

def deletionPrimes : List ℕ := (blockPrefix sourceBlock 258).filter (fun p => decide (29 ≤ p))
def deletionSet : Finset ℕ := deletionPrimes.toFinset

theorem prefix258_eq_filter : blockPrefix sourceBlock 258 = (List.range' 0 25800).filter primeFlag := by
  exact prefix_eq_filter (by norm_num)

theorem mem_deletionPrimes {p : ℕ} : p ∈ deletionPrimes ↔ 29 ≤ p ∧ p < 25800 ∧ p.Prime := by
  rw [deletionPrimes,prefix258_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h11⟩
    exact ⟨h11,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h11,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h11⟩

theorem mem_deletionSet {p : ℕ} : p ∈ deletionSet ↔ 29 ≤ p ∧ p < 25800 ∧ p.Prime := by
  rw [deletionSet,List.mem_toFinset,mem_deletionPrimes]

theorem deletionPrimes_nodup : deletionPrimes.Nodup := by
  rw [deletionPrimes,prefix258_eq_filter]
  apply List.Nodup.filter
  exact List.Nodup.filter primeFlag List.nodup_range'

theorem deletionSet_valid : ∀ p ∈ deletionSet, p.Prime ∧ 5 ≤ p := by
  intro p hp
  have h := mem_deletionSet.mp hp
  exact ⟨h.2.2,by omega⟩

theorem deletionSet_disjoint : Disjoint deletionSet primes.toFinset := by
  apply Finset.disjoint_left.mpr
  intro p hp hcore
  have h := (mem_deletionSet.mp hp).1
  have hc : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by simpa [primes] using hcore
  omega

theorem positive_weight_factor_covered {n : ℕ} (hn : n.Coprime 6) {A : ℝ}
    (hupper : A ≤ Real.log 25800) {p : ℕ} (hp : p ∈ n.primeFactors) (hlog : Real.log p < A) :
    p ∈ primes.toFinset ∪ deletionSet := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h5 := primeFactor_ge_five_of_coprime_six hn hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hlt : p < 25800 := by
    exact_mod_cast (Real.log_lt_log_iff hpR (by norm_num : (0 : ℝ) < 25800)).mp (hlog.trans_le hupper)
  by_cases h11 : 29 ≤ p
  · exact Finset.mem_union_right _ (mem_deletionSet.mpr ⟨h11,hlt,hprime⟩)
  · have hsmall : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
      have h10 : p ≤ 28 := by omega
      interval_cases p <;> norm_num at hprime ⊢
    apply Finset.mem_union_left
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [primes]

open FixedPoint Logarithm

def deletionRows : List (ℕ × Interval) := (ratioPrefix 258).filter (fun t => decide (29 ≤ t.1))

theorem deletionRows_eq : deletionRows = deletionPrimes.map (fun p => (p,coarseRatio p)) := by
  rw [deletionRows,ratioPrefix_eq (by norm_num),List.filter_map]
  rfl

theorem deletionRows_keys : deletionRows.map Prod.fst = deletionPrimes := by
  simp [deletionRows_eq,List.map_map,Function.comp_def]

theorem deletionRows_sound {row : ℕ × Interval} (hr : row ∈ deletionRows) :
    0 < row.1 ∧ Contains scale row.2 (RankinSeries.Cutoff.ratio 20000 row.1) := by
  rw [deletionRows_eq] at hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have h := mem_deletionPrimes.mp hp
  refine ⟨by omega,?_⟩
  exact coarseRatio_sound (by omega) (by omega)

theorem deletionRows_sum (f : ℕ → ℝ) :
    (deletionRows.map (fun row => f row.1)).sum = ∑ p ∈ deletionSet, f p := by
  have h : deletionRows.map (fun row => f row.1) = deletionPrimes.map f := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (fun xs : List ℕ => xs.map f) deletionRows_keys
  rw [h]
  exact (List.sum_toFinset f deletionPrimes_nodup).symm

/- Complete finite sums, kernel checked in blocks and assembled by induction. -/
private def rowsBlockTable : List (ℕ × ℤ × ℤ) := [
  (16, 9653618533159549, 187415305546024),
  (21, 10685751061289545, 75124115733751),
  (16, 7296675882306246, 29162916995624),
  (16, 6780481389387306, 19490687222143),
  (17, 6785498642842058, 15155687113425),
  (14, 5300102689937404, 9598255341299),
  (16, 5818347163055090, 9044872023571),
  (14, 4886935914428247, 6548430153856),
  (15, 5049798650226422, 5962742103483),
  (14, 4553452511092782, 4787939101260),
  (16, 5047393304846843, 4804344507414),
  (12, 3681642994762875, 3209002363470),
  (15, 4474845260567552, 3578080789020),
  (11, 3206355050526301, 2391700520649),
  (17, 4816925099361467, 3307083782892),
  (12, 3323080626058293, 2137068617820),
  (15, 4071170607186631, 2475860181213),
  (12, 3182731265207215, 1817367737085),
  (12, 3116767221881866, 1683001133051),
  (13, 3307767074406633, 1692804786371),
  (14, 3494296192605884, 1702118944709),
  (10, 2455386458851633, 1147621278998),
  (15, 3607688195683892, 1602365329860),
  (15, 3539360027834228, 1500831012651),
  (10, 2324125039625290, 950597769015),
  (11, 2510864959394022, 984564569487),
  (15, 3361765031478719, 1263869871234),
  (14, 3092924132186311, 1125658780065),
  (12, 2609207672550530, 916513668890),
  (11, 2354864846567460, 799427036851),
  (12, 2529307041631867, 830293202355),
  (10, 2073565412946690, 657437530654),
  (11, 2251059919620973, 694283313876),
  (15, 3024286925865280, 904541974459),
  (11, 2182287029050226, 631624696771),
  (14, 2740561633046176, 772231708682),
  (13, 2509275247682645, 687699614307),
  (12, 2284229379246762, 609272872723),
  (11, 2065468417574779, 536636807990),
  (11, 2041649846443192, 518896735144),
  (15, 2743141488890535, 678139693111),
  (9, 1624830679003752, 392220957213),
  (16, 2848891678784269, 670590788234),
  (9, 1579738965783361, 362405580341),
  (11, 1908070242893545, 428636351024),
  (12, 2056321320070658, 452186530702),
  (12, 2029953471204556, 436519930888),
  (12, 2003522631484497, 421307523390),
  (8, 1321059843104318, 272682720132),
  (15, 2444923006313413, 493811180622),
  (12, 1933442549618202, 383138019629),
  (11, 1750520363555141, 339971331531),
  (10, 1571808622992046, 299245945496),
  (10, 1553297406145682, 290213850151),
  (13, 1997709799324761, 366995436229),
  (13, 1974858546761034, 356376519434),
  (12, 1798291314082432, 317801018535),
  (10, 1483651248373156, 258253179340),
  (16, 2346021504585032, 401206785863),
  (7, 1015044183819436, 170753977626),
  (12, 1718924407814130, 284027679300),
  (11, 1558729028229660, 253556465760),
  (13, 1821014585756873, 291370111837),
  (15, 2077931415792218, 327282190158),
  (8, 1094893019907383, 169551004723),
  (11, 1488460119458148, 226900607154),
  (10, 1338750081220518, 201115916807),
  (12, 1590527075562779, 235730913651),
  (12, 1572750887046958, 229610526696),
  (13, 1684015370761670, 242078418213),
  (9, 1155495866778348, 164170194755),
  (10, 1269037299070748, 177602907202),
  (11, 1381748756690184, 190856704322),
  (9, 1118323111015602, 152356767557),
  (11, 1349325840636911, 180877316294),
  (15, 1821877945941485, 241243171614),
  (12, 1441517651717382, 188312380497),
  (10, 1189632095577831, 153579954872),
  (10, 1176007580064210, 149732293954),
  (10, 1165566775792177, 146836715332),
  (11, 1266266034392985, 157203139387),
  (10, 1140023522510879, 139938675827),
  (14, 1577906875627587, 191156790167),
  (9, 1003675312514504, 120131220298),
  (8, 884185971165117, 104762120890),
  (12, 1311065779039964, 153353893675),
  (13, 1404269761356494, 162206824832),
  (11, 1177608455605380, 134696310687),
  (13, 1376947735854529, 155689019541),
  (9, 942440214911435, 105264047279),
  (11, 1141749302300591, 126338735553),
  (12, 1230728273400335, 134486472217),
  (11, 1116783777055072, 120758484293),
  (11, 1104848874048566, 118157395983),
  (15, 1491280871525480, 157835950838),
  (7, 689197351799584, 72233992540),
  (13, 1265847363117756, 131219215918),
  (11, 1059111840552023, 108578655077),
  (12, 1144486646862058, 116252253634),
  (9, 850246867069751, 85576170310),
  (11, 1025821835343209, 101980623573),
  (12, 1108271650235091, 109172920798),
  (10, 913729095634591, 89113893482),
  (12, 1086399385392644, 105054327864),
  (10, 894271827885548, 85508397788),
  (8, 708686261603079, 67186574763),
  (12, 1052303882428357, 98860445632),
  (11, 954057752600202, 88760820226),
  (10, 857035551743242, 78904205082),
  (10, 848847085338114, 77503101359),
  (10, 839281348568626, 75888088479),
  (11, 914249315276417, 81985120350),
  (10, 821595429432094, 72965285490),
  (10, 813556353452120, 71663728562),
  (11, 884729522329835, 77203167304),
  (9, 716468330787214, 62000198254),
  (8, 629866589721657, 54023712631),
  (9, 701826929965411, 59737147174),
  (12, 926587405125529, 78256897884),
  (13, 992480997565160, 83083101973),
  (9, 679581453670070, 56408399696),
  (11, 822507378244452, 67763398681),
  (12, 886412864704146, 72359034913),
  (9, 657531575239021, 53235869680),
  (13, 939611476693375, 75472455347),
  (12, 858225222638477, 68405248646),
  (12, 848992816586008, 67142353091),
  (10, 699268305368306, 54841070590),
  (9, 622439728661793, 48436710580),
  (12, 821354407494799, 63453484341),
  (11, 744962933734214, 57131144714),
  (12, 802758466018445, 61047710467),
  (9, 595208375983857, 44914710512),
  (10, 654102618071736, 48997144665),
  (11, 711121163660607, 52856665336),
  (8, 511156597857086, 37704001311),
  (12, 757691214312789, 55462474866),
  (12, 750124810669303, 54557819801),
  (9, 555927711319333, 40130204893),
  (11, 672745876231541, 48262454737),
  (10, 603736885350119, 42967375241),
  (8, 477071056795879, 33698283992),
  (7, 412974728258469, 28982437108),
  (9, 525025919898700, 36599752607),
  (12, 692436758500947, 47960331410),
  (12, 683299696866524, 46962559057),
  (10, 562610444094689, 38401122620),
  (14, 778258516345083, 52759109694),
  (12, 658701398776433, 44338527291),
  (8, 434199794181896, 29044078033),
  (9, 482237310063615, 32031057913),
  (12, 635604983250107, 41955108573),
  (12, 626972437201929, 41083635482),
  (12, 620158788187589, 40403360853),
  (11, 561308997958767, 36327855862),
  (8, 403076546078961, 25916918538),
  (13, 647360149224354, 41375967906),
  (12, 589160954980929, 37389107197),
  (9, 436729413814087, 27555254721),
  (10, 479686201594094, 30094698136),
  (12, 566809910191772, 35296199336),
  (9, 419955141829988, 25999652456),
  (8, 368909529327307, 22712360095),
  (9, 409406702938557, 25046295652),
  (12, 538408143090406, 32730605740),
  (7, 309895892170664, 18725063243),
  (13, 567705936968766, 34094152741),
  (7, 301740888196809, 18017737890),
  (9, 382470993083023, 22697433846),
  (12, 503243170365224, 29695162173),
  (11, 454868463777053, 26681449317),
  (9, 366765478967936, 21382788685),
  (9, 361869704303572, 20981119913),
  (12, 475065346076062, 27371270174),
  (13, 507303790806664, 29061278522),
  (10, 384330008910813, 21884901254),
  (8, 303467153540198, 17192768075),
  (10, 373798119244150, 21058537306),
  (8, 294665134707534, 16508443332),
  (14, 508172058461574, 28315671359),
  (10, 356927198915487, 19766164855),
  (11, 387026123877430, 21322552869),
  (11, 381317156711421, 20897477367),
  (11, 375671016511710, 20480986649),
  (11, 369626378559923, 20039143474),
  (10, 330671076295792, 17829968716),
  (6, 194806011667276, 10440214821),
  (11, 351830786057532, 18763346064),
  (5, 157238289541875, 8339971448),
  (8, 248000922715148, 13094308372),
  (11, 334818158821423, 17577536799),
  (7, 209217659679739, 10922409620),
  (11, 323902488704631, 16833796043),
  (9, 259909459552227, 13430426908),
  (16, 454406672690178, 23366744817),
  (11, 306615574478126, 15682869993),
  (7, 191211894375064, 9724897847),
  (10, 268846514347161, 13613410420),
  (10, 263927075433377, 13297682718),
  (12, 310145831266656, 15539685566),
  (9, 230769230769234, 11512575625),
  (13, 333333333333338, 16550650112),
  (9, 230769230769234, 11396223917),
  (12, 307692307692312, 15114466666),
  (8, 205128205128208, 10032455387),
  (10, 256410256410260, 12479354670),
  (7, 179487179487182, 8691587676),
  (12, 307692307692312, 14831065968),
  (9, 230769230769234, 11061788393),
  (9, 230769230769234, 11016714790),
  (11, 282051282051286, 13408340388),
  (13, 333333333333338, 15757663950),
  (7, 179487179487182, 8447320829),
  (11, 282051282051286, 13208779963),
  (10, 256410256410260, 11949547745),
  (13, 333333333333338, 15465560658),
  (9, 230769230769234, 10664304328),
  (11, 282051282051286, 12967843835),
  (11, 282051282051286, 12909135562),
  (8, 205128205128208, 9342817223),
  (13, 333333333333338, 15116285640),
  (12, 307692307692312, 13892679739),
  (9, 230769230769234, 10363429238),
  (9, 230769230769234, 10322341424),
  (8, 205128205128208, 9136309972),
  (9, 230769230769234, 10236858224),
  (12, 307692307692312, 13581774755),
  (11, 282051282051286, 12399312458),
  (8, 205128205128208, 8979337712),
  (9, 230769230769234, 10057803902),
  (16, 410256410256416, 17800595484),
  (8, 205128205128208, 8857206058),
  (10, 256410256410260, 11027477529),
  (9, 230769230769234, 9884145424),
  (6, 153846153846156, 6559493000),
  (12, 307692307692312, 13061530757),
  (12, 307692307692312, 13011182731),
  (9, 230769230769234, 9714651338),
  (13, 333333333333338, 13974868148),
  (9, 230769230769234, 9635698354),
  (13, 333333333333338, 13859992948),
  (12, 307692307692312, 12745302031),
  (7, 179487179487182, 7404898621),
  (8, 205128205128208, 8421743900),
  (10, 256410256410260, 10488687741),
  (8, 205128205128208, 8357750172),
  (9, 230769230769234, 9357925548),
  (8, 205128205128208, 8284086490),
  (8, 205128205128208, 8254913544),
  (11, 282051282051286, 11304880608),
  (8, 205128205128208, 8187616913),
  (11, 282051282051286, 11214734391),
  (7, 179487179487182, 7110859209),
  (12, 307692307692312, 12143368143),
  (10, 256410256410260, 10077363207),
  (8, 205128205128208, 8024974239),
  (12, 307692307692312, 11999014188),
  (10, 256410256410260, 9956687369)
]

private def rowsBlockStats (b : ℕ) : ℕ × ℤ × ℤ := rowsBlockTable.getD b (0, 0, 0)

set_option maxRecDepth 30000 in
private theorem rows_chunk_00 : ∀ j : Fin 10, 10*0+j.val < 258 →
    ((ratioBlock (10*0+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*0+j.val)).1 ∧
    (((ratioBlock (10*0+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*0+j.val)).2.1 ∧
    (((ratioBlock (10*0+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*0+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_01 : ∀ j : Fin 10, 10*1+j.val < 258 →
    ((ratioBlock (10*1+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*1+j.val)).1 ∧
    (((ratioBlock (10*1+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*1+j.val)).2.1 ∧
    (((ratioBlock (10*1+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*1+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_02 : ∀ j : Fin 10, 10*2+j.val < 258 →
    ((ratioBlock (10*2+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*2+j.val)).1 ∧
    (((ratioBlock (10*2+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*2+j.val)).2.1 ∧
    (((ratioBlock (10*2+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*2+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_03 : ∀ j : Fin 10, 10*3+j.val < 258 →
    ((ratioBlock (10*3+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*3+j.val)).1 ∧
    (((ratioBlock (10*3+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*3+j.val)).2.1 ∧
    (((ratioBlock (10*3+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*3+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_04 : ∀ j : Fin 10, 10*4+j.val < 258 →
    ((ratioBlock (10*4+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*4+j.val)).1 ∧
    (((ratioBlock (10*4+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*4+j.val)).2.1 ∧
    (((ratioBlock (10*4+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*4+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_05 : ∀ j : Fin 10, 10*5+j.val < 258 →
    ((ratioBlock (10*5+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*5+j.val)).1 ∧
    (((ratioBlock (10*5+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*5+j.val)).2.1 ∧
    (((ratioBlock (10*5+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*5+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_06 : ∀ j : Fin 10, 10*6+j.val < 258 →
    ((ratioBlock (10*6+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*6+j.val)).1 ∧
    (((ratioBlock (10*6+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*6+j.val)).2.1 ∧
    (((ratioBlock (10*6+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*6+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_07 : ∀ j : Fin 10, 10*7+j.val < 258 →
    ((ratioBlock (10*7+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*7+j.val)).1 ∧
    (((ratioBlock (10*7+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*7+j.val)).2.1 ∧
    (((ratioBlock (10*7+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*7+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_08 : ∀ j : Fin 10, 10*8+j.val < 258 →
    ((ratioBlock (10*8+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*8+j.val)).1 ∧
    (((ratioBlock (10*8+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*8+j.val)).2.1 ∧
    (((ratioBlock (10*8+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*8+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_09 : ∀ j : Fin 10, 10*9+j.val < 258 →
    ((ratioBlock (10*9+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*9+j.val)).1 ∧
    (((ratioBlock (10*9+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*9+j.val)).2.1 ∧
    (((ratioBlock (10*9+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*9+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_10 : ∀ j : Fin 10, 10*10+j.val < 258 →
    ((ratioBlock (10*10+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*10+j.val)).1 ∧
    (((ratioBlock (10*10+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*10+j.val)).2.1 ∧
    (((ratioBlock (10*10+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*10+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_11 : ∀ j : Fin 10, 10*11+j.val < 258 →
    ((ratioBlock (10*11+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*11+j.val)).1 ∧
    (((ratioBlock (10*11+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*11+j.val)).2.1 ∧
    (((ratioBlock (10*11+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*11+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_12 : ∀ j : Fin 10, 10*12+j.val < 258 →
    ((ratioBlock (10*12+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*12+j.val)).1 ∧
    (((ratioBlock (10*12+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*12+j.val)).2.1 ∧
    (((ratioBlock (10*12+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*12+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_13 : ∀ j : Fin 10, 10*13+j.val < 258 →
    ((ratioBlock (10*13+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*13+j.val)).1 ∧
    (((ratioBlock (10*13+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*13+j.val)).2.1 ∧
    (((ratioBlock (10*13+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*13+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_14 : ∀ j : Fin 10, 10*14+j.val < 258 →
    ((ratioBlock (10*14+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*14+j.val)).1 ∧
    (((ratioBlock (10*14+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*14+j.val)).2.1 ∧
    (((ratioBlock (10*14+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*14+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_15 : ∀ j : Fin 10, 10*15+j.val < 258 →
    ((ratioBlock (10*15+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*15+j.val)).1 ∧
    (((ratioBlock (10*15+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*15+j.val)).2.1 ∧
    (((ratioBlock (10*15+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*15+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_16 : ∀ j : Fin 10, 10*16+j.val < 258 →
    ((ratioBlock (10*16+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*16+j.val)).1 ∧
    (((ratioBlock (10*16+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*16+j.val)).2.1 ∧
    (((ratioBlock (10*16+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*16+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_17 : ∀ j : Fin 10, 10*17+j.val < 258 →
    ((ratioBlock (10*17+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*17+j.val)).1 ∧
    (((ratioBlock (10*17+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*17+j.val)).2.1 ∧
    (((ratioBlock (10*17+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*17+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_18 : ∀ j : Fin 10, 10*18+j.val < 258 →
    ((ratioBlock (10*18+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*18+j.val)).1 ∧
    (((ratioBlock (10*18+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*18+j.val)).2.1 ∧
    (((ratioBlock (10*18+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*18+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_19 : ∀ j : Fin 10, 10*19+j.val < 258 →
    ((ratioBlock (10*19+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*19+j.val)).1 ∧
    (((ratioBlock (10*19+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*19+j.val)).2.1 ∧
    (((ratioBlock (10*19+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*19+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_20 : ∀ j : Fin 10, 10*20+j.val < 258 →
    ((ratioBlock (10*20+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*20+j.val)).1 ∧
    (((ratioBlock (10*20+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*20+j.val)).2.1 ∧
    (((ratioBlock (10*20+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*20+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_21 : ∀ j : Fin 10, 10*21+j.val < 258 →
    ((ratioBlock (10*21+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*21+j.val)).1 ∧
    (((ratioBlock (10*21+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*21+j.val)).2.1 ∧
    (((ratioBlock (10*21+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*21+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_22 : ∀ j : Fin 10, 10*22+j.val < 258 →
    ((ratioBlock (10*22+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*22+j.val)).1 ∧
    (((ratioBlock (10*22+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*22+j.val)).2.1 ∧
    (((ratioBlock (10*22+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*22+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_23 : ∀ j : Fin 10, 10*23+j.val < 258 →
    ((ratioBlock (10*23+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*23+j.val)).1 ∧
    (((ratioBlock (10*23+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*23+j.val)).2.1 ∧
    (((ratioBlock (10*23+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*23+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_24 : ∀ j : Fin 10, 10*24+j.val < 258 →
    ((ratioBlock (10*24+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*24+j.val)).1 ∧
    (((ratioBlock (10*24+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*24+j.val)).2.1 ∧
    (((ratioBlock (10*24+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*24+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_25 : ∀ j : Fin 10, 10*25+j.val < 258 →
    ((ratioBlock (10*25+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*25+j.val)).1 ∧
    (((ratioBlock (10*25+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*25+j.val)).2.1 ∧
    (((ratioBlock (10*25+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*25+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem rows_chunk_certificate (c : ℕ) (hc : c < 26) :
    ∀ j : Fin 10, 10*c+j.val < 258 →
    ((ratioBlock (10*c+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*c+j.val)).1 ∧
    (((ratioBlock (10*c+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*c+j.val)).2.1 ∧
    (((ratioBlock (10*c+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*c+j.val)).2.2 := by
  interval_cases c
  · exact rows_chunk_00
  · exact rows_chunk_01
  · exact rows_chunk_02
  · exact rows_chunk_03
  · exact rows_chunk_04
  · exact rows_chunk_05
  · exact rows_chunk_06
  · exact rows_chunk_07
  · exact rows_chunk_08
  · exact rows_chunk_09
  · exact rows_chunk_10
  · exact rows_chunk_11
  · exact rows_chunk_12
  · exact rows_chunk_13
  · exact rows_chunk_14
  · exact rows_chunk_15
  · exact rows_chunk_16
  · exact rows_chunk_17
  · exact rows_chunk_18
  · exact rows_chunk_19
  · exact rows_chunk_20
  · exact rows_chunk_21
  · exact rows_chunk_22
  · exact rows_chunk_23
  · exact rows_chunk_24
  · exact rows_chunk_25

private theorem rows_block_certificate (b : ℕ) (hb : b < 258) :
    ((ratioBlock (b)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (b)).1 ∧
    (((ratioBlock (b)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (b)).2.1 ∧
    (((ratioBlock (b)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (b)).2.2 := by
  have he : 10*(b/10)+b%10 = b := by omega
  have h := rows_chunk_certificate (b/10) (by omega) ⟨b%10,Nat.mod_lt _ (by decide)⟩ (show 10*(b/10)+b%10 < 258 from by omega)
  simpa only [he] using h

private theorem rows_prefix_count (n : ℕ) (hn : n ≤ 258) :
    ((ratioPrefix n).filter (fun row => decide (29 ≤ row.1))).length = ((List.range n).map (fun b => (rowsBlockStats b).1)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ratioPrefix, List.filter_append, List.length_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (rows_block_certificate n (by omega)).1]

set_option maxRecDepth 30000 in
theorem deletionRows_count : deletionRows.length = 2831 := by
  rw [deletionRows, rows_prefix_count 258 (by omega)]
  decide +kernel

private theorem rows_prefix_weight (n : ℕ) (hn : n ≤ 258) :
    (((ratioPrefix n).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = ((List.range n).map (fun b => (rowsBlockStats b).2.1)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ratioPrefix, List.filter_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (rows_block_certificate n (by omega)).2.1]

set_option maxRecDepth 30000 in
theorem weight_sum_ticks : (deletionRows.map (fun row => weightTicks scale row.2.lo)).sum = 321157696171435960 := by
  rw [deletionRows, rows_prefix_weight 258 (by omega)]
  decide +kernel

private theorem rows_prefix_reciprocal (n : ℕ) (hn : n ≤ 258) :
    (((ratioPrefix n).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = ((List.range n).map (fun b => (rowsBlockStats b).2.2)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ratioPrefix, List.filter_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (rows_block_certificate n (by omega)).2.2]

set_option maxRecDepth 30000 in
theorem reciprocal_sum_ticks : (deletionRows.map (reciprocalTicks scale)).sum = 427790154524355 := by
  rw [deletionRows, rows_prefix_reciprocal 258 (by omega)]
  decide +kernel


end Budget
end Rung5
end SourcePower
end Goldbach
