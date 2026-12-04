import Goldbach.Rung6RichertWeights
import Goldbach.PrimeRatio57kCoarse

/-! Complete prime window for a Richert cutoff A<=log(45200), after the
fixed {5,7,11,13,17,19,23} core and the coprime-to-six wheel. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung6
namespace Budget
open ArithmeticSupports SelbergCounting PrimeTable57k LogGridDP.Rung0
open PrimeTable (blockPrefix)

def deletionPrimes : List ℕ := (blockPrefix sourceBlock 452).filter (fun p => decide (29 ≤ p))
def deletionSet : Finset ℕ := deletionPrimes.toFinset

theorem prefix452_eq_filter : blockPrefix sourceBlock 452 = (List.range' 0 45200).filter primeFlag := by
  exact prefix_eq_filter (by norm_num)

theorem mem_deletionPrimes {p : ℕ} : p ∈ deletionPrimes ↔ 29 ≤ p ∧ p < 45200 ∧ p.Prime := by
  rw [deletionPrimes,prefix452_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h11⟩
    exact ⟨h11,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h11,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h11⟩

theorem mem_deletionSet {p : ℕ} : p ∈ deletionSet ↔ 29 ≤ p ∧ p < 45200 ∧ p.Prime := by
  rw [deletionSet,List.mem_toFinset,mem_deletionPrimes]

theorem deletionPrimes_nodup : deletionPrimes.Nodup := by
  rw [deletionPrimes,prefix452_eq_filter]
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
    (hupper : A ≤ Real.log 45200) {p : ℕ} (hp : p ∈ n.primeFactors) (hlog : Real.log p < A) :
    p ∈ primes.toFinset ∪ deletionSet := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h5 := primeFactor_ge_five_of_coprime_six hn hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hlt : p < 45200 := by
    exact_mod_cast (Real.log_lt_log_iff hpR (by norm_num : (0 : ℝ) < 45200)).mp (hlog.trans_le hupper)
  by_cases h11 : 29 ≤ p
  · exact Finset.mem_union_right _ (mem_deletionSet.mpr ⟨h11,hlt,hprime⟩)
  · have hsmall : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
      have h10 : p ≤ 28 := by omega
      interval_cases p <;> norm_num at hprime ⊢
    apply Finset.mem_union_left
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [primes]

open FixedPoint Logarithm

def deletionRows : List (ℕ × Interval) := (ratioPrefix 452).filter (fun t => decide (29 ≤ t.1))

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
  (16, 9987638610361678, 193544036190840),
  (21, 11228606268590095, 78865839846693),
  (16, 7754745572711182, 30987044183791),
  (16, 7265719210998500, 20881762522194),
  (17, 7323103977429317, 16354494445152),
  (14, 5757992022045961, 10426426401622),
  (16, 6354223628157453, 9877277106960),
  (14, 5366570866300443, 7190758320504),
  (15, 5573493458109241, 6580855726376),
  (14, 5050639221035265, 5310517779216),
  (16, 5623846288802272, 5352851917351),
  (12, 4119451258196407, 3590483811326),
  (15, 5028800773169260, 4020892872458),
  (11, 3616546889972283, 2697582922819),
  (17, 5458139567816126, 3747238002987),
  (12, 3779760593107856, 2430722657619),
  (15, 4646372154176808, 2825594521274),
  (12, 3646798040722625, 2082323502614),
  (12, 3584305789151242, 1935434067781),
  (13, 3817884596806284, 1953824373014),
  (14, 4047227971942415, 1971426753059),
  (10, 2852471382069966, 1333206107183),
  (15, 4207283553805795, 1868650683605),
  (15, 4142551605316639, 1756588994345),
  (10, 2728118458592380, 1115828779677),
  (11, 2957661540478548, 1159752270435),
  (15, 3974303714032471, 1494141556509),
  (14, 3666980756808086, 1334570056024),
  (12, 3103459900311030, 1090114429210),
  (11, 2809871959906013, 953883968592),
  (12, 3027764565756507, 993913040247),
  (10, 2490746180686338, 789700809476),
  (11, 2711530450167238, 836297578744),
  (15, 3654587613977634, 1093052071910),
  (11, 2646377185416003, 765942203787),
  (14, 3333163652359535, 939209255035),
  (13, 3061418655699349, 839015502697),
  (12, 2795585727707458, 745661022551),
  (11, 2535706921912949, 658807559749),
  (11, 2513141959788288, 638726242365),
  (15, 3388239305264718, 837608788369),
  (9, 2012997485371974, 485919948433),
  (16, 3541055274637727, 833511909896),
  (9, 1970279020215815, 451997130116),
  (11, 2386592861688623, 536131027347),
  (12, 2579672829540623, 567268266766),
  (12, 2554692762193792, 549357511771),
  (12, 2529653019301103, 531940420528),
  (8, 1672583009256722, 345239190856),
  (15, 3105716532296919, 627271092334),
  (12, 2463261362796192, 488125722357),
  (11, 2237335081262766, 434513550113),
  (10, 2015397642834570, 383696110311),
  (10, 1997860700559066, 373272357787),
  (13, 2576777704623459, 473373117971),
  (13, 2555129149563086, 461087851181),
  (12, 2335223350183355, 412688779161),
  (10, 1931880130037726, 336272972180),
  (16, 3064651951712135, 524101855863),
  (7, 1330041858355256, 223742920690),
  (12, 2260033649508121, 373436799039),
  (11, 2055638026743889, 334386362338),
  (13, 2409382239138089, 385509687601),
  (15, 2758040288645256, 434400201850),
  (8, 1458319703070154, 225829268245),
  (11, 1989067481591929, 303212396914),
  (10, 1794605340103648, 269596557310),
  (12, 2138394071585792, 316928214168),
  (12, 2121553471939224, 309730750202),
  (13, 2279593509142634, 327691949416),
  (9, 1568364505368963, 222828985307),
  (10, 1728561651751236, 241912686949),
  (11, 1887972506338069, 260778907954),
  (9, 1533148210435834, 208870542229),
  (11, 1857256059550757, 248964526534),
  (15, 2515463317207722, 333082980593),
  (12, 1997227248995413, 260906236395),
  (10, 1653335669494787, 213442734322),
  (10, 1640428233745042, 208863005679),
  (10, 1630536945487325, 205412503549),
  (11, 1778567822056512, 220802988171),
  (10, 1606338073957675, 197178351236),
  (14, 2231701250594555, 270360235601),
  (9, 1424534506592688, 170503854570),
  (8, 1258702498998533, 149136266571),
  (12, 1873641264353648, 219156827390),
  (13, 2014571352864047, 232701804787),
  (11, 1694576431626149, 193827291755),
  (13, 1988687328704289, 224856623155),
  (9, 1366522308863465, 152630749701),
  (11, 1660604602179510, 183751431642),
  (12, 1797532048484527, 196422650897),
  (11, 1636953051946910, 177004041236),
  (11, 1625646301730220, 173853223250),
  (15, 2202266088813611, 233085298049),
  (7, 1021344859599606, 107045777416),
  (13, 1883434344006295, 195238316235),
  (11, 1582316480522969, 162216469871),
  (12, 1715829454921950, 174286431921),
  (9, 1279181242487133, 128747551605),
  (11, 1550778580851462, 154167883780),
  (12, 1681520510749033, 165641708483),
  (10, 1391953880074876, 135753789120),
  (12, 1660799417740399, 160597966758),
  (10, 1373520679049467, 131332897259),
  (8, 1092439616255548, 103567650238),
  (12, 1628498414932127, 152991522377),
  (11, 1482791555094929, 137951116293),
  (10, 1338244206914650, 123207183246),
  (10, 1330486712425582, 121478300407),
  (10, 1321424435486066, 119483297790),
  (11, 1445078298682921, 129586747445),
  (10, 1304669354198827, 115866468588),
  (10, 1297053387480954, 114253111329),
  (11, 1417112179049316, 123659512939),
  (9, 1152443681798415, 99727290811),
  (8, 1017768348157358, 87293781639),
  (9, 1138572881019863, 96911123470),
  (12, 1509398594329448, 127479016914),
  (13, 1624455681903836, 135986962624),
  (9, 1117498219266382, 92757247486),
  (11, 1358164884652640, 111893917600),
  (12, 1471338503403928, 120106962081),
  (9, 1096608860752757, 88784699711),
  (13, 1574368767393723, 126457595465),
  (12, 1444634421446978, 115144938292),
  (12, 1435887931502534, 113556406671),
  (10, 1188780499822607, 93231380642),
  (9, 1063363953469068, 82748000009),
  (12, 1409704175521388, 108905963445),
  (11, 1284701726695571, 98523257536),
  (12, 1392086967806947, 105864310995),
  (9, 1037565829879444, 78294988566),
  (10, 1145991953962697, 85842974297),
  (11, 1252641102415311, 93106825362),
  (8, 905306250601451, 66777100621),
  (12, 1349391676717378, 98774192168),
  (12, 1342223504844603, 97621807448),
  (9, 1000352568618315, 72211276849),
  (11, 1216285566956196, 87255310703),
  (10, 1098277049279060, 78163082370),
  (8, 873014685385570, 61665914907),
  (7, 759660268876446, 53312551544),
  (9, 971077187272453, 67693929118),
  (12, 1287571665948267, 89180973565),
  (12, 1278915502294601, 87898462171),
  (10, 1059315157563389, 72303653562),
  (14, 1474139647063763, 99933500651),
  (12, 1255611851472408, 84517509635),
  (8, 832399805014427, 55680013032),
  (9, 930540609533951, 61807968405),
  (12, 1233731036763258, 81435964730),
  (12, 1225552835243933, 80306612939),
  (12, 1219097799335610, 79423997540),
  (11, 1110713787539885, 71885012765),
  (8, 802914622601121, 51625485975),
  (13, 1297499088738861, 82929314901),
  (12, 1189731431034562, 75502093491),
  (9, 887427865718609, 55991601929),
  (10, 980755348878616, 61530684006),
  (12, 1168556757023784, 72767704684),
  (9, 871536450154726, 53957028703),
  (8, 770545869889028, 47439506489),
  (9, 861543192257580, 52706536790),
  (12, 1141649819769859, 69402296957),
  (7, 662006634687996, 40000843949),
  (13, 1222037203444095, 73390361676),
  (7, 654280841449609, 39068710934),
  (9, 836025151341812, 49613063202),
  (12, 1108335635082842, 65399909286),
  (11, 1009875386736153, 59236552146),
  (9, 821146243232782, 47873422257),
  (9, 816508140919174, 47340644170),
  (12, 1081640854177322, 62319379399),
  (13, 1164814117606311, 66726944981),
  (10, 890417903178665, 50702843803),
  (8, 708547829669659, 40142259597),
  (10, 880440323494459, 49600862334),
  (8, 700209074986084, 39228672063),
  (14, 1218268265910966, 67882375276),
  (10, 864457346340987, 47872387668),
  (11, 945603696304935, 52096237058),
  (11, 940195201095031, 51525716229),
  (11, 934846226168990, 50966063659),
  (11, 929119727056768, 50371663167),
  (10, 839583124911804, 45270563679),
  (6, 500342537368998, 26814702718),
  (11, 912260744686083, 48651137303),
  (5, 412120484829144, 21858882900),
  (8, 656000874151193, 34636338300),
  (11, 896143518883452, 47046173326),
  (7, 566627256538700, 29581244861),
  (11, 885802357720175, 46036551636),
  (9, 719914224838951, 37200211285),
  (16, 1272595795180168, 65439848522),
  (11, 869425281084540, 44469407253),
  (7, 549569163092166, 27950441224),
  (10, 781012487276259, 39547477803),
  (10, 776351966200041, 39115449776),
  (12, 925401313831568, 46366480626),
  (9, 692307692307693, 34537726864),
  (13, 1000000000000001, 49651950325),
  (9, 692307692307693, 34188671743),
  (12, 923076923076924, 45343399986),
  (8, 615384615384616, 30097366156),
  (10, 769230769230770, 37438063995),
  (7, 538461538461539, 26074763022),
  (12, 923076923076924, 44493197894),
  (9, 692307692307693, 33185365170),
  (9, 692307692307693, 33050144362),
  (11, 846153846153847, 40225021161),
  (13, 1000000000000001, 47272991837),
  (7, 538461538461539, 25341962479),
  (11, 846153846153847, 39626339879),
  (10, 769230769230770, 35848643223),
  (13, 1000000000000001, 46396681962),
  (9, 692307692307693, 31992912973),
  (11, 846153846153847, 38903531491),
  (11, 846153846153847, 38727406675),
  (8, 615384615384616, 28028451657),
  (13, 1000000000000001, 45348856910),
  (12, 923076923076924, 41678039201),
  (9, 692307692307693, 31090287701),
  (9, 692307692307693, 30967024263),
  (8, 615384615384616, 27408929913),
  (9, 692307692307693, 30710574665),
  (12, 923076923076924, 40745324254),
  (11, 846153846153847, 37197937367),
  (8, 615384615384616, 26938013130),
  (9, 692307692307693, 30173411695),
  (16, 1230769230769232, 53401786432),
  (8, 615384615384616, 26571618166),
  (10, 769230769230770, 33082432577),
  (9, 692307692307693, 29652436266),
  (6, 461538461538462, 19678478992),
  (12, 923076923076924, 39184592260),
  (12, 923076923076924, 39033548182),
  (9, 692307692307693, 29143954004),
  (13, 1000000000000001, 41924604433),
  (9, 692307692307693, 28907095056),
  (13, 1000000000000001, 41579978832),
  (12, 923076923076924, 38235906078),
  (7, 538461538461539, 22214695857),
  (8, 615384615384616, 25265231695),
  (10, 769230769230770, 31466063209),
  (8, 615384615384616, 25073250506),
  (9, 692307692307693, 28073776633),
  (8, 615384615384616, 24852259466),
  (8, 615384615384616, 24764740620),
  (11, 846153846153847, 33914641811),
  (8, 615384615384616, 24562850730),
  (11, 846153846153847, 33644203160),
  (7, 538461538461539, 21332577621),
  (12, 923076923076924, 36430104414),
  (10, 769230769230770, 30232089609),
  (8, 615384615384616, 24074922708),
  (12, 923076923076924, 35997042552),
  (10, 769230769230770, 29870062096),
  (8, 615384615384616, 23807618688),
  (12, 923076923076924, 35573927822),
  (8, 615384615384616, 23629366496),
  (11, 846153846153847, 32360553617),
  (11, 846153846153847, 32233690039),
  (10, 769230769230770, 29188428418),
  (10, 769230769230770, 29083804960),
  (8, 615384615384616, 23174871091),
  (10, 769230769230770, 28846900905),
  (11, 846153846153847, 31650127152),
  (12, 923076923076924, 34376510273),
  (10, 769230769230770, 28540586537),
  (10, 769230769230770, 28434237906),
  (8, 615384615384616, 22670734152),
  (10, 769230769230770, 28216870909),
  (5, 384615384615385, 14058515615),
  (10, 769230769230770, 28026683046),
  (8, 615384615384616, 22341081584),
  (9, 692307692307693, 25032349029),
  (14, 1076923076923078, 38796290376),
  (9, 692307692307693, 24868097760),
  (11, 846153846153847, 30275937745),
  (11, 846153846153847, 30159207046),
  (7, 538461538461539, 19131132566),
  (9, 692307692307693, 24503133395),
  (7, 538461538461539, 18996728165),
  (11, 846153846153847, 29746292098),
  (12, 923076923076924, 32324985802),
  (14, 1076923076923078, 37595159532),
  (10, 769230769230770, 26757556493),
  (9, 692307692307693, 24002088162),
  (8, 615384615384616, 21267843992),
  (9, 692307692307693, 23842638719),
  (11, 846153846153847, 29029319392),
  (10, 769230769230770, 26306074428),
  (11, 846153846153847, 28827039219),
  (9, 692307692307693, 23516525335),
  (10, 769230769230770, 26025183343),
  (8, 615384615384616, 20754974701),
  (7, 538461538461539, 18100166511),
  (10, 769230769230770, 25769375601),
  (7, 538461538461539, 17979297482),
  (9, 692307692307693, 23033696217),
  (12, 923076923076924, 30620583538),
  (9, 692307692307693, 22888494657),
  (9, 692307692307693, 22815246515),
  (9, 692307692307693, 22729522536),
  (9, 692307692307693, 22662880394),
  (9, 692307692307693, 22578943866),
  (8, 615384615384616, 20018710840),
  (13, 1000000000000001, 32417764181),
  (8, 615384615384616, 19883197681),
  (10, 769230769230770, 24770923259),
  (12, 923076923076924, 29624112268),
  (11, 846153846153847, 27078271686),
  (12, 923076923076924, 29440514666),
  (4, 307692307692308, 9774526633),
  (10, 769230769230770, 24387058159),
  (10, 769230769230770, 24304311807),
  (10, 769230769230770, 24225927811),
  (7, 538461538461539, 16900949184),
  (6, 461538461538462, 14440235007),
  (13, 1000000000000001, 31196406776),
  (9, 692307692307693, 21528855309),
  (9, 692307692307693, 21466851447),
  (13, 1000000000000001, 30915816828),
  (11, 846153846153847, 26079663261),
  (11, 846153846153847, 25996036540),
  (9, 692307692307693, 21210643349),
  (10, 769230769230770, 23486266066),
  (8, 615384615384616, 18739885572),
  (13, 1000000000000001, 30344859985),
  (10, 769230769230770, 23273222983),
  (10, 769230769230770, 23201069667),
  (6, 461538461538462, 13883654520),
  (12, 923076923076924, 27684848700),
  (10, 769230769230770, 22996594390),
  (12, 923076923076924, 27506795884),
  (10, 769230769230770, 22872950928),
  (12, 923076923076924, 27348420727),
  (10, 769230769230770, 22724706651),
  (8, 615384615384616, 18128350104),
  (6, 461538461538462, 13558711753),
  (9, 692307692307693, 20273417350),
  (11, 846153846153847, 24704254767),
  (11, 846153846153847, 24641205941),
  (10, 769230769230770, 22325163013),
  (10, 769230769230770, 22268421257),
  (11, 846153846153847, 24419851946),
  (9, 692307692307693, 19925781233),
  (10, 769230769230770, 22070478973),
  (7, 538461538461539, 15408205880),
  (10, 769230769230770, 21938292857),
  (9, 692307692307693, 19702854277),
  (9, 692307692307693, 19638400204),
  (9, 692307692307693, 19587035127),
  (9, 692307692307693, 19536183823),
  (13, 1000000000000001, 28130572906),
  (4, 307692307692308, 8632864678),
  (7, 538461538461539, 15059640264),
  (12, 923076923076924, 25749648593),
  (10, 769230769230770, 21391183898),
  (10, 769230769230770, 21339914677),
  (8, 615384615384616, 17024629773),
  (10, 769230769230770, 21217363524),
  (9, 692307692307693, 19047303876),
  (9, 692307692307693, 18983577797),
  (11, 846153846153847, 23145816321),
  (10, 769230769230770, 20983535228),
  (12, 923076923076924, 25112630577),
  (9, 692307692307693, 18784305943),
  (11, 846153846153847, 22905336310),
  (10, 769230769230770, 20765004115),
  (8, 615384615384616, 16560525363),
  (7, 538461538461539, 14458844126),
  (12, 923076923076924, 24716902803),
  (8, 615384615384616, 16429543747),
  (15, 1153846153846155, 30729424177),
  (10, 769230769230770, 20428179172),
  (5, 384615384615385, 10184338579),
  (10, 769230769230770, 20320357731),
  (9, 692307692307693, 18233934215),
  (6, 461538461538462, 12129686823),
  (9, 692307692307693, 18141875236),
  (10, 769230769230770, 20109149112),
  (10, 769230769230770, 20062259804),
  (6, 461538461538462, 12003601870),
  (7, 538461538461539, 13965758542),
  (12, 923076923076924, 23882783135),
  (11, 846153846153847, 21841004658),
  (9, 692307692307693, 17820586422),
  (10, 769230769230770, 19751731310),
  (8, 615384615384616, 15756980372),
  (12, 923076923076924, 23579676599),
  (9, 692307692307693, 17643962716),
  (12, 923076923076924, 23458726708),
  (7, 538461538461539, 13650655235),
  (9, 692307692307693, 17509595912),
  (8, 615384615384616, 15522578805),
  (11, 846153846153847, 21287438299),
  (12, 923076923076924, 23161856737),
  (8, 615384615384616, 15401854277),
  (9, 692307692307693, 17285088969),
  (11, 846153846153847, 21073154795),
  (8, 615384615384616, 15287925498),
  (5, 384615384615385, 9529666576),
  (10, 769230769230770, 19011951235),
  (10, 769230769230770, 18968259424),
  (7, 538461538461539, 13243922429),
  (7, 538461538461539, 13212441097),
  (13, 1000000000000001, 24482074690),
  (8, 615384615384616, 15028722854),
  (9, 692307692307693, 16867137712),
  (11, 846153846153847, 20561178315),
  (13, 1000000000000001, 24247364991),
  (8, 615384615384616, 14876135312),
  (7, 538461538461539, 12990321009),
  (10, 769230769230770, 18515169013),
  (13, 1000000000000001, 24015246862),
  (7, 538461538461539, 12897153080),
  (11, 846153846153847, 20217205218),
  (12, 923076923076924, 22002915835),
  (10, 769230769230770, 18293596853),
  (10, 769230769230770, 18244049276),
  (10, 769230769230770, 18205276916),
  (10, 769230769230770, 18161690175),
  (15, 1153846153846155, 27179988885),
  (7, 538461538461539, 12652463536),
  (9, 692307692307693, 16227784875),
  (13, 1000000000000001, 23393636790),
  (8, 615384615384616, 14361204395),
  (10, 769230769230770, 17910670113),
  (9, 692307692307693, 16083769096),
  (7, 538461538461539, 12479703816),
  (8, 615384615384616, 14229623286),
  (7, 538461538461539, 12420407770),
  (9, 692307692307693, 15933156995),
  (8, 615384615384616, 14125751604),
  (10, 769230769230770, 17626338878),
  (11, 846153846153847, 19335806708),
  (5, 384615384615385, 8769125541),
  (11, 846153846153847, 19247437750),
  (10, 769230769230770, 17462917160),
  (10, 769230769230770, 17426601586),
  (13, 1000000000000001, 22598370321),
  (6, 461538461538462, 10401570967),
  (6, 461538461538462, 10379818862),
  (11, 846153846153847, 18997274251),
  (11, 846153846153847, 18950473634),
  (10, 769230769230770, 17187909567),
  (9, 692307692307693, 15434660132),
  (10, 769230769230770, 17112732581),
  (6, 461538461538462, 10245258658),
  (11, 846153846153847, 18739711083)
]

private def rowsBlockStats (b : ℕ) : ℕ × ℤ × ℤ := rowsBlockTable.getD b (0, 0, 0)

set_option maxRecDepth 30000 in
private theorem rows_chunk_00 : ∀ j : Fin 10, 10*0+j.val < 452 →
    ((ratioBlock (10*0+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*0+j.val)).1 ∧
    (((ratioBlock (10*0+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*0+j.val)).2.1 ∧
    (((ratioBlock (10*0+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*0+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_01 : ∀ j : Fin 10, 10*1+j.val < 452 →
    ((ratioBlock (10*1+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*1+j.val)).1 ∧
    (((ratioBlock (10*1+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*1+j.val)).2.1 ∧
    (((ratioBlock (10*1+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*1+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_02 : ∀ j : Fin 10, 10*2+j.val < 452 →
    ((ratioBlock (10*2+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*2+j.val)).1 ∧
    (((ratioBlock (10*2+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*2+j.val)).2.1 ∧
    (((ratioBlock (10*2+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*2+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_03 : ∀ j : Fin 10, 10*3+j.val < 452 →
    ((ratioBlock (10*3+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*3+j.val)).1 ∧
    (((ratioBlock (10*3+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*3+j.val)).2.1 ∧
    (((ratioBlock (10*3+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*3+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_04 : ∀ j : Fin 10, 10*4+j.val < 452 →
    ((ratioBlock (10*4+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*4+j.val)).1 ∧
    (((ratioBlock (10*4+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*4+j.val)).2.1 ∧
    (((ratioBlock (10*4+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*4+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_05 : ∀ j : Fin 10, 10*5+j.val < 452 →
    ((ratioBlock (10*5+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*5+j.val)).1 ∧
    (((ratioBlock (10*5+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*5+j.val)).2.1 ∧
    (((ratioBlock (10*5+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*5+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_06 : ∀ j : Fin 10, 10*6+j.val < 452 →
    ((ratioBlock (10*6+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*6+j.val)).1 ∧
    (((ratioBlock (10*6+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*6+j.val)).2.1 ∧
    (((ratioBlock (10*6+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*6+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_07 : ∀ j : Fin 10, 10*7+j.val < 452 →
    ((ratioBlock (10*7+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*7+j.val)).1 ∧
    (((ratioBlock (10*7+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*7+j.val)).2.1 ∧
    (((ratioBlock (10*7+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*7+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_08 : ∀ j : Fin 10, 10*8+j.val < 452 →
    ((ratioBlock (10*8+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*8+j.val)).1 ∧
    (((ratioBlock (10*8+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*8+j.val)).2.1 ∧
    (((ratioBlock (10*8+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*8+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_09 : ∀ j : Fin 10, 10*9+j.val < 452 →
    ((ratioBlock (10*9+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*9+j.val)).1 ∧
    (((ratioBlock (10*9+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*9+j.val)).2.1 ∧
    (((ratioBlock (10*9+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*9+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_10 : ∀ j : Fin 10, 10*10+j.val < 452 →
    ((ratioBlock (10*10+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*10+j.val)).1 ∧
    (((ratioBlock (10*10+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*10+j.val)).2.1 ∧
    (((ratioBlock (10*10+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*10+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_11 : ∀ j : Fin 10, 10*11+j.val < 452 →
    ((ratioBlock (10*11+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*11+j.val)).1 ∧
    (((ratioBlock (10*11+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*11+j.val)).2.1 ∧
    (((ratioBlock (10*11+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*11+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_12 : ∀ j : Fin 10, 10*12+j.val < 452 →
    ((ratioBlock (10*12+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*12+j.val)).1 ∧
    (((ratioBlock (10*12+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*12+j.val)).2.1 ∧
    (((ratioBlock (10*12+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*12+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_13 : ∀ j : Fin 10, 10*13+j.val < 452 →
    ((ratioBlock (10*13+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*13+j.val)).1 ∧
    (((ratioBlock (10*13+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*13+j.val)).2.1 ∧
    (((ratioBlock (10*13+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*13+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_14 : ∀ j : Fin 10, 10*14+j.val < 452 →
    ((ratioBlock (10*14+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*14+j.val)).1 ∧
    (((ratioBlock (10*14+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*14+j.val)).2.1 ∧
    (((ratioBlock (10*14+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*14+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_15 : ∀ j : Fin 10, 10*15+j.val < 452 →
    ((ratioBlock (10*15+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*15+j.val)).1 ∧
    (((ratioBlock (10*15+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*15+j.val)).2.1 ∧
    (((ratioBlock (10*15+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*15+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_16 : ∀ j : Fin 10, 10*16+j.val < 452 →
    ((ratioBlock (10*16+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*16+j.val)).1 ∧
    (((ratioBlock (10*16+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*16+j.val)).2.1 ∧
    (((ratioBlock (10*16+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*16+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_17 : ∀ j : Fin 10, 10*17+j.val < 452 →
    ((ratioBlock (10*17+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*17+j.val)).1 ∧
    (((ratioBlock (10*17+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*17+j.val)).2.1 ∧
    (((ratioBlock (10*17+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*17+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_18 : ∀ j : Fin 10, 10*18+j.val < 452 →
    ((ratioBlock (10*18+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*18+j.val)).1 ∧
    (((ratioBlock (10*18+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*18+j.val)).2.1 ∧
    (((ratioBlock (10*18+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*18+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_19 : ∀ j : Fin 10, 10*19+j.val < 452 →
    ((ratioBlock (10*19+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*19+j.val)).1 ∧
    (((ratioBlock (10*19+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*19+j.val)).2.1 ∧
    (((ratioBlock (10*19+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*19+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_20 : ∀ j : Fin 10, 10*20+j.val < 452 →
    ((ratioBlock (10*20+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*20+j.val)).1 ∧
    (((ratioBlock (10*20+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*20+j.val)).2.1 ∧
    (((ratioBlock (10*20+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*20+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_21 : ∀ j : Fin 10, 10*21+j.val < 452 →
    ((ratioBlock (10*21+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*21+j.val)).1 ∧
    (((ratioBlock (10*21+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*21+j.val)).2.1 ∧
    (((ratioBlock (10*21+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*21+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_22 : ∀ j : Fin 10, 10*22+j.val < 452 →
    ((ratioBlock (10*22+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*22+j.val)).1 ∧
    (((ratioBlock (10*22+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*22+j.val)).2.1 ∧
    (((ratioBlock (10*22+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*22+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_23 : ∀ j : Fin 10, 10*23+j.val < 452 →
    ((ratioBlock (10*23+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*23+j.val)).1 ∧
    (((ratioBlock (10*23+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*23+j.val)).2.1 ∧
    (((ratioBlock (10*23+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*23+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_24 : ∀ j : Fin 10, 10*24+j.val < 452 →
    ((ratioBlock (10*24+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*24+j.val)).1 ∧
    (((ratioBlock (10*24+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*24+j.val)).2.1 ∧
    (((ratioBlock (10*24+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*24+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_25 : ∀ j : Fin 10, 10*25+j.val < 452 →
    ((ratioBlock (10*25+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*25+j.val)).1 ∧
    (((ratioBlock (10*25+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*25+j.val)).2.1 ∧
    (((ratioBlock (10*25+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*25+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_26 : ∀ j : Fin 10, 10*26+j.val < 452 →
    ((ratioBlock (10*26+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*26+j.val)).1 ∧
    (((ratioBlock (10*26+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*26+j.val)).2.1 ∧
    (((ratioBlock (10*26+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*26+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_27 : ∀ j : Fin 10, 10*27+j.val < 452 →
    ((ratioBlock (10*27+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*27+j.val)).1 ∧
    (((ratioBlock (10*27+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*27+j.val)).2.1 ∧
    (((ratioBlock (10*27+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*27+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_28 : ∀ j : Fin 10, 10*28+j.val < 452 →
    ((ratioBlock (10*28+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*28+j.val)).1 ∧
    (((ratioBlock (10*28+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*28+j.val)).2.1 ∧
    (((ratioBlock (10*28+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*28+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_29 : ∀ j : Fin 10, 10*29+j.val < 452 →
    ((ratioBlock (10*29+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*29+j.val)).1 ∧
    (((ratioBlock (10*29+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*29+j.val)).2.1 ∧
    (((ratioBlock (10*29+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*29+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_30 : ∀ j : Fin 10, 10*30+j.val < 452 →
    ((ratioBlock (10*30+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*30+j.val)).1 ∧
    (((ratioBlock (10*30+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*30+j.val)).2.1 ∧
    (((ratioBlock (10*30+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*30+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_31 : ∀ j : Fin 10, 10*31+j.val < 452 →
    ((ratioBlock (10*31+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*31+j.val)).1 ∧
    (((ratioBlock (10*31+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*31+j.val)).2.1 ∧
    (((ratioBlock (10*31+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*31+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_32 : ∀ j : Fin 10, 10*32+j.val < 452 →
    ((ratioBlock (10*32+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*32+j.val)).1 ∧
    (((ratioBlock (10*32+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*32+j.val)).2.1 ∧
    (((ratioBlock (10*32+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*32+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_33 : ∀ j : Fin 10, 10*33+j.val < 452 →
    ((ratioBlock (10*33+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*33+j.val)).1 ∧
    (((ratioBlock (10*33+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*33+j.val)).2.1 ∧
    (((ratioBlock (10*33+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*33+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_34 : ∀ j : Fin 10, 10*34+j.val < 452 →
    ((ratioBlock (10*34+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*34+j.val)).1 ∧
    (((ratioBlock (10*34+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*34+j.val)).2.1 ∧
    (((ratioBlock (10*34+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*34+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_35 : ∀ j : Fin 10, 10*35+j.val < 452 →
    ((ratioBlock (10*35+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*35+j.val)).1 ∧
    (((ratioBlock (10*35+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*35+j.val)).2.1 ∧
    (((ratioBlock (10*35+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*35+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_36 : ∀ j : Fin 10, 10*36+j.val < 452 →
    ((ratioBlock (10*36+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*36+j.val)).1 ∧
    (((ratioBlock (10*36+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*36+j.val)).2.1 ∧
    (((ratioBlock (10*36+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*36+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_37 : ∀ j : Fin 10, 10*37+j.val < 452 →
    ((ratioBlock (10*37+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*37+j.val)).1 ∧
    (((ratioBlock (10*37+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*37+j.val)).2.1 ∧
    (((ratioBlock (10*37+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*37+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_38 : ∀ j : Fin 10, 10*38+j.val < 452 →
    ((ratioBlock (10*38+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*38+j.val)).1 ∧
    (((ratioBlock (10*38+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*38+j.val)).2.1 ∧
    (((ratioBlock (10*38+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*38+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_39 : ∀ j : Fin 10, 10*39+j.val < 452 →
    ((ratioBlock (10*39+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*39+j.val)).1 ∧
    (((ratioBlock (10*39+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*39+j.val)).2.1 ∧
    (((ratioBlock (10*39+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*39+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_40 : ∀ j : Fin 10, 10*40+j.val < 452 →
    ((ratioBlock (10*40+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*40+j.val)).1 ∧
    (((ratioBlock (10*40+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*40+j.val)).2.1 ∧
    (((ratioBlock (10*40+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*40+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_41 : ∀ j : Fin 10, 10*41+j.val < 452 →
    ((ratioBlock (10*41+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*41+j.val)).1 ∧
    (((ratioBlock (10*41+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*41+j.val)).2.1 ∧
    (((ratioBlock (10*41+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*41+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_42 : ∀ j : Fin 10, 10*42+j.val < 452 →
    ((ratioBlock (10*42+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*42+j.val)).1 ∧
    (((ratioBlock (10*42+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*42+j.val)).2.1 ∧
    (((ratioBlock (10*42+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*42+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_43 : ∀ j : Fin 10, 10*43+j.val < 452 →
    ((ratioBlock (10*43+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*43+j.val)).1 ∧
    (((ratioBlock (10*43+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*43+j.val)).2.1 ∧
    (((ratioBlock (10*43+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*43+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_44 : ∀ j : Fin 10, 10*44+j.val < 452 →
    ((ratioBlock (10*44+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*44+j.val)).1 ∧
    (((ratioBlock (10*44+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*44+j.val)).2.1 ∧
    (((ratioBlock (10*44+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*44+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem rows_chunk_45 : ∀ j : Fin 10, 10*45+j.val < 452 →
    ((ratioBlock (10*45+j.val)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (10*45+j.val)).1 ∧
    (((ratioBlock (10*45+j.val)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (10*45+j.val)).2.1 ∧
    (((ratioBlock (10*45+j.val)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (10*45+j.val)).2.2 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem rows_chunk_certificate (c : ℕ) (hc : c < 46) :
    ∀ j : Fin 10, 10*c+j.val < 452 →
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
  · exact rows_chunk_26
  · exact rows_chunk_27
  · exact rows_chunk_28
  · exact rows_chunk_29
  · exact rows_chunk_30
  · exact rows_chunk_31
  · exact rows_chunk_32
  · exact rows_chunk_33
  · exact rows_chunk_34
  · exact rows_chunk_35
  · exact rows_chunk_36
  · exact rows_chunk_37
  · exact rows_chunk_38
  · exact rows_chunk_39
  · exact rows_chunk_40
  · exact rows_chunk_41
  · exact rows_chunk_42
  · exact rows_chunk_43
  · exact rows_chunk_44
  · exact rows_chunk_45

private theorem rows_block_certificate (b : ℕ) (hb : b < 452) :
    ((ratioBlock (b)).filter (fun row => decide (29 ≤ row.1))).length = (rowsBlockStats (b)).1 ∧
    (((ratioBlock (b)).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = (rowsBlockStats (b)).2.1 ∧
    (((ratioBlock (b)).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = (rowsBlockStats (b)).2.2 := by
  have he : 10*(b/10)+b%10 = b := by omega
  have h := rows_chunk_certificate (b/10) (by omega) ⟨b%10,Nat.mod_lt _ (by decide)⟩ (show 10*(b/10)+b%10 < 452 from by omega)
  simpa only [he] using h

private theorem rows_prefix_count (n : ℕ) (hn : n ≤ 452) :
    ((ratioPrefix n).filter (fun row => decide (29 ≤ row.1))).length = ((List.range n).map (fun b => (rowsBlockStats b).1)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ratioPrefix, List.filter_append, List.length_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (rows_block_certificate n (by omega)).1]

set_option maxRecDepth 30000 in
theorem deletionRows_count : deletionRows.length = 4683 := by
  rw [deletionRows, rows_prefix_count 452 (by omega)]
  decide +kernel

private theorem rows_prefix_weight (n : ℕ) (hn : n ≤ 452) :
    (((ratioPrefix n).filter (fun row => decide (29 ≤ row.1))).map (fun row => weightTicks scale row.2.lo)).sum = ((List.range n).map (fun b => (rowsBlockStats b).2.1)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ratioPrefix, List.filter_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (rows_block_certificate n (by omega)).2.1]

set_option maxRecDepth 30000 in
theorem weight_sum_ticks : (deletionRows.map (fun row => weightTicks scale row.2.lo)).sum = 595716197992372497 := by
  rw [deletionRows, rows_prefix_weight 452 (by omega)]
  decide +kernel

private theorem rows_prefix_reciprocal (n : ℕ) (hn : n ≤ 452) :
    (((ratioPrefix n).filter (fun row => decide (29 ≤ row.1))).map (reciprocalTicks scale)).sum = ((List.range n).map (fun b => (rowsBlockStats b).2.2)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ratioPrefix, List.filter_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (rows_block_certificate n (by omega)).2.2]

set_option maxRecDepth 30000 in
theorem reciprocal_sum_ticks : (deletionRows.map (reciprocalTicks scale)).sum = 466316362604808 := by
  rw [deletionRows, rows_prefix_reciprocal 452 (by omega)]
  decide +kernel


end Budget
end Rung6
end SourcePower
end Goldbach
