import Goldbach.Rung6DeletionCosts
import Goldbach.PrimeTable57k

/-! Complete prime window and mixed linear/unsieved square budget. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung6
namespace Budget
open PrimeTable (blockPrefix)
open PrimeTable57k FixedPoint SelbergCounting ArithmeticSupports LogGridDP.Rung0

def squarePrimes : List ℕ := (blockPrefix sourceBlock 567).filter (fun p => decide (29 ≤ p))
def squareSet : Finset ℕ := squarePrimes.toFinset

theorem prefix567_eq_filter : blockPrefix sourceBlock 567 = (List.range' 0 56700).filter primeFlag := by
  exact prefix_eq_filter (by norm_num)

theorem mem_squarePrimes {p : ℕ} : p ∈ squarePrimes ↔ 29 ≤ p ∧ p < 56700 ∧ p.Prime := by
  rw [squarePrimes,prefix567_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h11⟩
    exact ⟨h11,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h11,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h11⟩

theorem mem_squareSet {p : ℕ} : p ∈ squareSet ↔ 29 ≤ p ∧ p < 56700 ∧ p.Prime := by
  rw [squareSet,List.mem_toFinset,mem_squarePrimes]

theorem squarePrimes_nodup : squarePrimes.Nodup := by
  rw [squarePrimes,prefix567_eq_filter]
  apply List.Nodup.filter
  exact List.Nodup.filter primeFlag List.nodup_range'

theorem square_window_subset {N : ℕ} (hN : N ≤ 3200000000) :
    squarePrimeWindow N primes.toFinset ⊆ squareSet := by
  intro q hq
  have hd := squarePrimeWindow_subset N primes.toFinset hq
  have hp := (mem_deletionPrimeWindow.mp hd).2.1
  have hsq := (Finset.mem_filter.mp hq).2
  apply mem_squareSet.mpr
  refine ⟨deletion_prime_ge_twenty_nine hd,?_,hp⟩
  have hle : q ≤ 56700 := by nlinarith
  have hne : q ≠ 56700 := by intro he; subst q; norm_num at hp
  omega

def linearTicks (p : ℕ) : ℤ := ceilDiv (scale*(83333331+10226*(p : ℤ)^2)) (83333331*(p : ℤ)^2)
def bareTicks (p : ℕ) : ℤ := ceilDiv (5681*scale*(83333331+(p : ℤ)^2)) (1215*83333331*(p : ℤ)^2)
def squareCostTicks (p : ℕ) : ℤ := 2*min (linearTicks p) (bareTicks p)

def mixedSquareCost (p : ℕ) : ℝ :=
  2*min (1/((p^2 : ℕ) : ℝ)+10226/83333331) ((5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/83333331))

theorem linear_ticks_upper {p : ℕ} (hp : 0 < p) :
    1/((p^2 : ℕ) : ℝ)+(10226/83333331 : ℝ) ≤ (linearTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (83333331+10226*(p : ℤ)^2) (by positivity : (0 : ℤ) < 83333331*(p : ℤ)^2))).2
  change (((83333331+10226*(p : ℤ)^2 : ℤ) : ℝ)/((83333331*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : 1/((p^2 : ℕ) : ℝ)+(10226/83333331 : ℝ) =
      (((83333331+10226*(p : ℤ)^2 : ℤ) : ℝ)/((83333331*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring_nf
    simp
  rw [he]
  exact h


theorem bare_ticks_upper {p : ℕ} (hp : 0 < p) :
    (5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/83333331) ≤ (bareTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (5681*(83333331+(p : ℤ)^2)) (by positivity : (0 : ℤ) < 1215*83333331*(p : ℤ)^2))).2
  change (((5681*(83333331+(p : ℤ)^2) : ℤ) : ℝ)/((1215*83333331*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/83333331) =
      (((5681*(83333331+(p : ℤ)^2) : ℤ) : ℝ)/((1215*83333331*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring
  rw [he]
  have ht : scale*(5681*(83333331+(p : ℤ)^2)) = 5681*scale*(83333331+(p : ℤ)^2) := by ring
  simpa only [rational,bareTicks,ht] using h


theorem mixed_ticks_upper {p : ℕ} (hp : 0 < p) :
    mixedSquareCost p ≤ (squareCostTicks p : ℝ)/(scale : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (min_le_min (linear_ticks_upper hp) (bare_ticks_upper hp))
    (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mixedSquareCost,squareCostTicks,Int.cast_mul,Int.cast_ofNat,Int.cast_min,
    min_div_div_right (by norm_num [scale] : (0 : ℝ) ≤ (scale : ℝ)),mul_div_assoc] using h

/- Complete finite sums, kernel checked in blocks and assembled by induction. -/
private def squareBlockTable : List (ℕ × ℤ) := [
  (16, 17141266971790),
  (21, 7051429888954),
  (16, 2404442807580),
  (16, 1242582580690),
  (17, 796584355834),
  (14, 431564699560),
  (16, 363674273856),
  (14, 236785385378),
  (15, 197335609614),
  (14, 146373916176),
  (16, 137393805614),
  (12, 86622111906),
  (15, 91386140474),
  (11, 58480734820),
  (17, 76849578662),
  (12, 47760355760),
  (15, 53567063106),
  (12, 37937328988),
  (12, 34068968414),
  (13, 33300520334),
  (14, 32637254860),
  (10, 21550992616),
  (15, 29355838152),
  (15, 26906103998),
  (10, 16766564926),
  (11, 17051224052),
  (15, 21509753596),
  (14, 18912566394),
  (12, 15192623756),
  (11, 13089351394),
  (12, 13439274704),
  (10, 10522737014),
  (11, 11019635886),
  (15, 14231474310),
  (11, 9851585008),
  (14, 11965995014),
  (13, 10589906912),
  (12, 9330285214),
  (11, 8178139660),
  (11, 7879000930),
  (15, 10255795884),
  (9, 5914125968),
  (16, 10085576176),
  (9, 5439291934),
  (11, 6425479300),
  (12, 6772986044),
  (12, 6535729998),
  (12, 6308714558),
  (8, 4085128826),
  (15, 7405395134),
  (12, 5753208902),
  (11, 5114260968),
  (10, 4511649986),
  (10, 4386554476),
  (13, 5561580830),
  (13, 5417630332),
  (12, 4851288184),
  (10, 3955537566),
  (16, 6171380968),
  (7, 2637963444),
  (12, 4410434590),
  (11, 3956308176),
  (13, 4571121404),
  (15, 5163012756),
  (8, 2691742006),
  (11, 3624764504),
  (10, 3232593438),
  (12, 3811543140),
  (12, 3738381060),
  (13, 3970931708),
  (9, 2708864126),
  (10, 2953750846),
  (11, 3196955958),
  (9, 2572047490),
  (11, 3082815514),
  (15, 4142709928),
  (12, 3261625264),
  (10, 2680714656),
  (10, 2638128690),
  (10, 2606297262),
  (11, 2819791688),
  (10, 2531208968),
  (14, 3492447934),
  (9, 2215664906),
  (8, 1947978252),
  (12, 2881916292),
  (13, 3080840558),
  (11, 2580182472),
  (13, 3012997498),
  (9, 2059911298),
  (11, 2493893360),
  (12, 2686557226),
  (11, 2437108496),
  (11, 2410867476),
  (15, 3254558508),
  (7, 1504589292),
  (13, 2765145418),
  (11, 2315509314),
  (12, 2504418586),
  (9, 1862533500),
  (11, 2251008914),
  (12, 2435522134),
  (10, 2011644362),
  (12, 2395918256),
  (10, 1977149802),
  (8, 1570126868),
  (12, 2337025702),
  (11, 2124738810),
  (10, 1914818840),
  (10, 1901740096),
  (10, 1886725202),
  (11, 2061586436),
  (10, 1859724246),
  (10, 1847773206),
  (11, 2017669444),
  (9, 1640198620),
  (8, 1448084404),
  (9, 1619696184),
  (12, 2147045918),
  (13, 2310746438),
  (9, 1589813936),
  (11, 1932587018),
  (12, 2094380644),
  (9, 1561642318),
  (13, 2243151820),
  (12, 2059513654),
  (12, 2048451512),
  (10, 1697345098),
  (9, 1519603856),
  (12, 2016347096),
  (11, 1839372170),
  (12, 1995578030),
  (9, 1489199362),
  (10, 1646887718),
  (11, 1802692896),
  (8, 1304772860),
  (12, 1947877112),
  (12, 1940219134),
  (9, 1448510400),
  (11, 1763787792),
  (10, 1595822120),
  (8, 1271001172),
  (7, 1107921322),
  (9, 1418944650),
  (12, 1884951898),
  (12, 1876682840),
  (10, 1557832876),
  (14, 2172701190),
  (12, 1855049106),
  (8, 1232474498),
  (9, 1381266872),
  (12, 1835540878),
  (12, 1828441322),
  (12, 1822912258),
  (11, 1665256196),
  (8, 1207022116),
  (13, 1955443254),
  (12, 1798545578),
  (9, 1344997324),
  (10, 1490250342),
  (12, 1781754614),
  (9, 1332540620),
  (8, 1181302402),
  (9, 1324944290),
  (12, 1761313570),
  (7, 1024516480),
  (13, 1897284368),
  (7, 1018923438),
  (9, 1306352194),
  (12, 1737331336),
  (11, 1588317380),
  (9, 1296022420),
  (9, 1292877272),
  (12, 1719118094),
  (13, 1857766632),
  (10, 1425390220),
  (8, 1137860732),
  (10, 1418967376),
  (8, 1132549706),
  (14, 1977516580),
  (10, 1408960690),
  (11, 1546612818),
  (11, 1543335894),
  (11, 1540129632),
  (11, 1536732778),
  (10, 1394055528),
  (6, 834457284),
  (11, 1526951990),
  (5, 692625420),
  (8, 1106294228),
  (11, 1517896826),
  (7, 963928812),
  (11, 1512234796),
  (9, 1234679092),
  (16, 2191117426),
  (11, 1503499056),
  (7, 954840520),
  (10, 1361945268),
  (10, 1359559668),
  (12, 1628320246),
  (9, 1219420298),
  (13, 1758530606),
  (9, 1215207930),
  (12, 1617385072),
  (8, 1076688856),
  (10, 1343682664),
  (7, 939021120),
  (12, 1607325918),
  (9, 1203338006),
  (9, 1201765072),
  (11, 1466859580),
  (13, 1730499250),
  (7, 930514456),
  (11, 1459991352),
  (10, 1325273822),
  (13, 1720520430),
  (9, 1189689912),
  (11, 1451836136),
  (11, 1449871676),
  (8, 1052932040),
  (13, 1708833514),
  (12, 1575377498),
  (9, 1179691012),
  (9, 1178348012),
  (8, 1046147176),
  (9, 1175570372),
  (12, 1565252826),
  (11, 1433187636),
  (8, 1041091352),
  (9, 1169827530),
  (16, 2077157526),
  (8, 1037218254),
  (10, 1295139058),
  (9, 1164354432),
  (6, 775303118),
  (12, 1548823276),
  (12, 1547267406),
  (9, 1159104450),
  (13, 1672503122),
  (9, 1156690130),
  (13, 1669004614),
  (12, 1539150342),
  (7, 896937204),
  (8, 1023840380),
  (10, 1278649952),
  (8, 1021931270),
  (9, 1148352058),
  (8, 1019751716),
  (8, 1018893830),
  (11, 1399642478),
  (8, 1016926518),
  (11, 1397017486),
  (7, 888264422),
  (12, 1521392940),
  (10, 1266617664),
  (8, 1012238276),
  (12, 1517262130),
  (10, 1263179020),
  (8, 1009709832),
  (12, 1513273916),
  (8, 1008039446),
  (11, 1384844598),
  (11, 1383667240),
  (10, 1256816954),
  (10, 1255853428),
  (8, 1003837114),
  (10, 1253684442),
  (11, 1378311062),
  (12, 1502242742),
  (10, 1250906350),
  (10, 1249948730),
  (8, 999271298),
  (10, 1248002614),
  (5, 623556868),
  (10, 1246312114),
  (8, 996339904),
  (9, 1119989480),
  (14, 1740951652),
  (9, 1118550220),
  (11, 1366084824),
  (11, 1365071310),
  (7, 868153156),
  (9, 1115386184),
  (7, 866996206),
  (11, 1361517448),
  (12, 1484220946),
  (14, 1730593738),
  (10, 1235323928),
  (9, 1111118454),
  (8, 987094050),
  (9, 1109778816),
  (11, 1355462968),
  (10, 1231537746),
  (11, 1353781590),
  (9, 1107066794),
  (10, 1229214644),
  (8, 982836414),
  (7, 859487090),
  (10, 1227120678),
  (7, 858502548),
  (9, 1103120090),
  (12, 1470091646),
  (9, 1101949180),
  (9, 1101361334),
  (9, 1100675750),
  (9, 1100144520),
  (9, 1099477676),
  (8, 976905970),
  (13, 1586582804),
  (8, 975837746),
  (10, 1219145674),
  (12, 1462185384),
  (11, 1339735324),
  (12, 1460757272),
  (4, 486617394),
  (10, 1216163454),
  (10, 1215526740),
  (10, 1214925544),
  (7, 850010606),
  (6, 728227810),
  (13, 1577137446),
  (9, 1091344436),
  (9, 1090876328),
  (13, 1575018710),
  (11, 1332108698),
  (11, 1331482988),
  (9, 1088956268),
  (10, 1209348216),
  (8, 967114326),
  (13, 1570766602),
  (10, 1207773820),
  (10, 1207243894),
  (6, 724075464),
  (12, 1447548672),
  (10, 1205751016),
  (12, 1446254476),
  (10, 1204854652),
  (12, 1445110302),
  (10, 1203786396),
  (8, 962660330),
  (6, 721726642),
  (9, 1082128926),
  (11, 1322073360),
  (11, 1321626362),
  (10, 1200941790),
  (10, 1200541910),
  (11, 1320066122),
  (9, 1079674986),
  (10, 1199154844),
  (7, 839121844),
  (10, 1198235466),
  (9, 1078123686),
  (9, 1077678440),
  (9, 1077324634),
  (9, 1076975282),
  (13, 1555025690),
  (4, 478314418),
  (7, 836724150),
  (12, 1433930114),
  (10, 1194489000),
  (10, 1194142782),
  (8, 954995606),
  (10, 1193318528),
  (9, 1073663010),
  (9, 1073237414),
  (11, 1311359502),
  (10, 1191759026),
  (12, 1429663004),
  (9, 1071915858),
  (11, 1309768434),
  (10, 1190317184),
  (8, 951916394),
  (7, 832720206),
  (12, 1427066028),
  (8, 951062768),
  (15, 1782750154),
  (10, 1188124400),
  (5, 593870378),
  (10, 1187430038),
  (9, 1068338228),
  (6, 712057440),
  (9, 1067750194),
  (10, 1186080536),
  (10, 1185782844),
  (6, 711255946),
  (7, 829555856),
  (12, 1421727206),
  (11, 1302926046),
  (9, 1065721258),
  (10, 1183828940),
  (8, 946786320),
  (12, 1419832550),
  (9, 1064621318),
  (12, 1419083268),
  (7, 827591198),
  (9, 1063791886),
  (8, 945337886),
  (11, 1299495956),
  (12, 1417260496),
  (8, 944600376),
  (9, 1062420178),
  (11, 1298191808),
  (8, 943909650),
  (5, 589790988),
  (10, 1179296908),
  (10, 1179034654),
  (7, 825121524),
  (7, 824933468),
  (13, 1531689666),
  (8, 942357274),
  (9, 1059913658),
  (11, 1295129314),
  (13, 1530299254),
  (8, 941455836),
  (7, 823619450),
  (10, 1176350612),
  (13, 1528937356),
  (7, 823074912),
  (11, 1293114090),
  (12, 1410366916),
  (10, 1175061668),
  (10, 1174775562),
  (10, 1174552224),
  (10, 1174301704),
  (15, 1761093920),
  (7, 821663460),
  (9, 1056198100),
  (13, 1525354756),
  (8, 938481688),
  (10, 1172870674),
  (9, 1055380968),
  (7, 820683206),
  (8, 937738516),
  (7, 820349874),
  (9, 1054534212),
  (8, 937156660),
  (10, 1171273794),
  (11, 1288105384),
  (5, 585392136),
  (11, 1287615520),
  (10, 1170367542),
  (10, 1170167306),
  (13, 1520908264),
  (6, 701801562),
  (6, 701682504),
  (11, 1286240944),
  (11, 1285985790),
  (10, 1168861558),
  (9, 1051788402),
  (10, 1168454022),
  (6, 700951490),
  (11, 1284844504),
  (7, 817467596),
  (10, 1167658862),
  (8, 933957574),
  (10, 1167233726),
  (9, 1050322976),
  (7, 816793676),
  (11, 1283326630),
  (7, 816506236),
  (9, 1049621850),
  (10, 1166061420),
  (7, 816119676),
  (9, 1049148500),
  (10, 1165499434),
  (9, 1048792338),
  (11, 1281651846),
  (8, 931977718),
  (11, 1281271776),
  (6, 698757924),
  (7, 815081572),
  (10, 1164253768),
  (9, 1047637432),
  (10, 1163884180),
  (8, 930972380),
  (12, 1396248224),
  (9, 1047023464),
  (11, 1279512984),
  (8, 930425826),
  (11, 1279140010),
  (7, 813871588),
  (10, 1162498914),
  (7, 813627724),
  (8, 929739230),
  (12, 1394398254),
  (9, 1045656996),
  (9, 1045516880),
  (10, 1161497942),
  (11, 1277497440),
  (6, 696710818),
  (10, 1161060360),
  (12, 1393063870),
  (9, 1044660388),
  (9, 1044506784),
  (11, 1276460176),
  (8, 928213242),
  (10, 1160109134),
  (9, 1043955294),
  (10, 1159818024),
  (10, 1159649704),
  (10, 1159495916),
  (10, 1159377488),
  (9, 1043285050),
  (10, 1159059852),
  (7, 811246024),
  (12, 1390511964),
  (5, 579308202),
  (8, 926780710),
  (9, 1042494338),
  (9, 1042371290),
  (7, 810644232),
  (10, 1157904988),
  (9, 1042002938),
  (8, 926115692),
  (14, 1620510422),
  (11, 1273098704),
  (10, 1157224220),
  (8, 925670306),
  (11, 1272651528),
  (9, 1041140784),
  (8, 925354566),
  (10, 1156552180),
  (9, 1040781344),
  (9, 1040661618),
  (4, 462462152),
  (12, 1387249474),
  (8, 924722038),
  (9, 1040214030),
  (9, 1040088466),
  (11, 1271079366),
  (9, 1039850666),
  (11, 1270804266),
  (9, 1039630774),
  (7, 808522552),
  (8, 923943184),
  (9, 1039300714),
  (12, 1385601322),
  (8, 923627044),
  (11, 1269847190),
  (8, 923441904),
  (8, 923353052),
  (9, 1038658522),
  (6, 692357450),
  (9, 1038452552),
  (13, 1499840024),
  (11, 1268960970),
  (9, 1038145106),
  (10, 1153366768),
  (6, 691949102),
  (9, 1037831328),
  (9, 1037733056),
  (7, 807055776),
  (10, 1152826706),
  (10, 1152697028),
  (6, 691551778),
  (7, 806740130),
  (14, 1613317650),
  (8, 921805888),
  (12, 1382594914),
  (10, 1152054846),
  (9, 1036739600),
  (9, 1036652106),
  (9, 1036556422),
  (7, 806128448),
  (11, 1266669148),
  (12, 1381706464),
  (8, 921046236)
]

private def squareBlockStats (b : ℕ) : ℕ × ℤ := squareBlockTable.getD b (0, 0)

set_option maxRecDepth 30000 in
private theorem square_chunk_00 : ∀ j : Fin 10, 10*0+j.val < 567 →
    ((sourceBlock (10*0+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*0+j.val)).1 ∧
    (((sourceBlock (10*0+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*0+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_01 : ∀ j : Fin 10, 10*1+j.val < 567 →
    ((sourceBlock (10*1+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*1+j.val)).1 ∧
    (((sourceBlock (10*1+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*1+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_02 : ∀ j : Fin 10, 10*2+j.val < 567 →
    ((sourceBlock (10*2+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*2+j.val)).1 ∧
    (((sourceBlock (10*2+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*2+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_03 : ∀ j : Fin 10, 10*3+j.val < 567 →
    ((sourceBlock (10*3+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*3+j.val)).1 ∧
    (((sourceBlock (10*3+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*3+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_04 : ∀ j : Fin 10, 10*4+j.val < 567 →
    ((sourceBlock (10*4+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*4+j.val)).1 ∧
    (((sourceBlock (10*4+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*4+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_05 : ∀ j : Fin 10, 10*5+j.val < 567 →
    ((sourceBlock (10*5+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*5+j.val)).1 ∧
    (((sourceBlock (10*5+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*5+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_06 : ∀ j : Fin 10, 10*6+j.val < 567 →
    ((sourceBlock (10*6+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*6+j.val)).1 ∧
    (((sourceBlock (10*6+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*6+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_07 : ∀ j : Fin 10, 10*7+j.val < 567 →
    ((sourceBlock (10*7+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*7+j.val)).1 ∧
    (((sourceBlock (10*7+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*7+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_08 : ∀ j : Fin 10, 10*8+j.val < 567 →
    ((sourceBlock (10*8+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*8+j.val)).1 ∧
    (((sourceBlock (10*8+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*8+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_09 : ∀ j : Fin 10, 10*9+j.val < 567 →
    ((sourceBlock (10*9+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*9+j.val)).1 ∧
    (((sourceBlock (10*9+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*9+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_10 : ∀ j : Fin 10, 10*10+j.val < 567 →
    ((sourceBlock (10*10+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*10+j.val)).1 ∧
    (((sourceBlock (10*10+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*10+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_11 : ∀ j : Fin 10, 10*11+j.val < 567 →
    ((sourceBlock (10*11+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*11+j.val)).1 ∧
    (((sourceBlock (10*11+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*11+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_12 : ∀ j : Fin 10, 10*12+j.val < 567 →
    ((sourceBlock (10*12+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*12+j.val)).1 ∧
    (((sourceBlock (10*12+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*12+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_13 : ∀ j : Fin 10, 10*13+j.val < 567 →
    ((sourceBlock (10*13+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*13+j.val)).1 ∧
    (((sourceBlock (10*13+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*13+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_14 : ∀ j : Fin 10, 10*14+j.val < 567 →
    ((sourceBlock (10*14+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*14+j.val)).1 ∧
    (((sourceBlock (10*14+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*14+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_15 : ∀ j : Fin 10, 10*15+j.val < 567 →
    ((sourceBlock (10*15+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*15+j.val)).1 ∧
    (((sourceBlock (10*15+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*15+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_16 : ∀ j : Fin 10, 10*16+j.val < 567 →
    ((sourceBlock (10*16+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*16+j.val)).1 ∧
    (((sourceBlock (10*16+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*16+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_17 : ∀ j : Fin 10, 10*17+j.val < 567 →
    ((sourceBlock (10*17+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*17+j.val)).1 ∧
    (((sourceBlock (10*17+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*17+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_18 : ∀ j : Fin 10, 10*18+j.val < 567 →
    ((sourceBlock (10*18+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*18+j.val)).1 ∧
    (((sourceBlock (10*18+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*18+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_19 : ∀ j : Fin 10, 10*19+j.val < 567 →
    ((sourceBlock (10*19+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*19+j.val)).1 ∧
    (((sourceBlock (10*19+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*19+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_20 : ∀ j : Fin 10, 10*20+j.val < 567 →
    ((sourceBlock (10*20+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*20+j.val)).1 ∧
    (((sourceBlock (10*20+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*20+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_21 : ∀ j : Fin 10, 10*21+j.val < 567 →
    ((sourceBlock (10*21+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*21+j.val)).1 ∧
    (((sourceBlock (10*21+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*21+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_22 : ∀ j : Fin 10, 10*22+j.val < 567 →
    ((sourceBlock (10*22+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*22+j.val)).1 ∧
    (((sourceBlock (10*22+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*22+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_23 : ∀ j : Fin 10, 10*23+j.val < 567 →
    ((sourceBlock (10*23+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*23+j.val)).1 ∧
    (((sourceBlock (10*23+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*23+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_24 : ∀ j : Fin 10, 10*24+j.val < 567 →
    ((sourceBlock (10*24+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*24+j.val)).1 ∧
    (((sourceBlock (10*24+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*24+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_25 : ∀ j : Fin 10, 10*25+j.val < 567 →
    ((sourceBlock (10*25+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*25+j.val)).1 ∧
    (((sourceBlock (10*25+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*25+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_26 : ∀ j : Fin 10, 10*26+j.val < 567 →
    ((sourceBlock (10*26+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*26+j.val)).1 ∧
    (((sourceBlock (10*26+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*26+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_27 : ∀ j : Fin 10, 10*27+j.val < 567 →
    ((sourceBlock (10*27+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*27+j.val)).1 ∧
    (((sourceBlock (10*27+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*27+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_28 : ∀ j : Fin 10, 10*28+j.val < 567 →
    ((sourceBlock (10*28+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*28+j.val)).1 ∧
    (((sourceBlock (10*28+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*28+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_29 : ∀ j : Fin 10, 10*29+j.val < 567 →
    ((sourceBlock (10*29+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*29+j.val)).1 ∧
    (((sourceBlock (10*29+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*29+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_30 : ∀ j : Fin 10, 10*30+j.val < 567 →
    ((sourceBlock (10*30+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*30+j.val)).1 ∧
    (((sourceBlock (10*30+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*30+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_31 : ∀ j : Fin 10, 10*31+j.val < 567 →
    ((sourceBlock (10*31+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*31+j.val)).1 ∧
    (((sourceBlock (10*31+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*31+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_32 : ∀ j : Fin 10, 10*32+j.val < 567 →
    ((sourceBlock (10*32+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*32+j.val)).1 ∧
    (((sourceBlock (10*32+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*32+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_33 : ∀ j : Fin 10, 10*33+j.val < 567 →
    ((sourceBlock (10*33+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*33+j.val)).1 ∧
    (((sourceBlock (10*33+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*33+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_34 : ∀ j : Fin 10, 10*34+j.val < 567 →
    ((sourceBlock (10*34+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*34+j.val)).1 ∧
    (((sourceBlock (10*34+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*34+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_35 : ∀ j : Fin 10, 10*35+j.val < 567 →
    ((sourceBlock (10*35+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*35+j.val)).1 ∧
    (((sourceBlock (10*35+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*35+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_36 : ∀ j : Fin 10, 10*36+j.val < 567 →
    ((sourceBlock (10*36+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*36+j.val)).1 ∧
    (((sourceBlock (10*36+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*36+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_37 : ∀ j : Fin 10, 10*37+j.val < 567 →
    ((sourceBlock (10*37+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*37+j.val)).1 ∧
    (((sourceBlock (10*37+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*37+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_38 : ∀ j : Fin 10, 10*38+j.val < 567 →
    ((sourceBlock (10*38+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*38+j.val)).1 ∧
    (((sourceBlock (10*38+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*38+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_39 : ∀ j : Fin 10, 10*39+j.val < 567 →
    ((sourceBlock (10*39+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*39+j.val)).1 ∧
    (((sourceBlock (10*39+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*39+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_40 : ∀ j : Fin 10, 10*40+j.val < 567 →
    ((sourceBlock (10*40+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*40+j.val)).1 ∧
    (((sourceBlock (10*40+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*40+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_41 : ∀ j : Fin 10, 10*41+j.val < 567 →
    ((sourceBlock (10*41+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*41+j.val)).1 ∧
    (((sourceBlock (10*41+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*41+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_42 : ∀ j : Fin 10, 10*42+j.val < 567 →
    ((sourceBlock (10*42+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*42+j.val)).1 ∧
    (((sourceBlock (10*42+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*42+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_43 : ∀ j : Fin 10, 10*43+j.val < 567 →
    ((sourceBlock (10*43+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*43+j.val)).1 ∧
    (((sourceBlock (10*43+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*43+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_44 : ∀ j : Fin 10, 10*44+j.val < 567 →
    ((sourceBlock (10*44+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*44+j.val)).1 ∧
    (((sourceBlock (10*44+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*44+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_45 : ∀ j : Fin 10, 10*45+j.val < 567 →
    ((sourceBlock (10*45+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*45+j.val)).1 ∧
    (((sourceBlock (10*45+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*45+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_46 : ∀ j : Fin 10, 10*46+j.val < 567 →
    ((sourceBlock (10*46+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*46+j.val)).1 ∧
    (((sourceBlock (10*46+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*46+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_47 : ∀ j : Fin 10, 10*47+j.val < 567 →
    ((sourceBlock (10*47+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*47+j.val)).1 ∧
    (((sourceBlock (10*47+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*47+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_48 : ∀ j : Fin 10, 10*48+j.val < 567 →
    ((sourceBlock (10*48+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*48+j.val)).1 ∧
    (((sourceBlock (10*48+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*48+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_49 : ∀ j : Fin 10, 10*49+j.val < 567 →
    ((sourceBlock (10*49+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*49+j.val)).1 ∧
    (((sourceBlock (10*49+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*49+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_50 : ∀ j : Fin 10, 10*50+j.val < 567 →
    ((sourceBlock (10*50+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*50+j.val)).1 ∧
    (((sourceBlock (10*50+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*50+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_51 : ∀ j : Fin 10, 10*51+j.val < 567 →
    ((sourceBlock (10*51+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*51+j.val)).1 ∧
    (((sourceBlock (10*51+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*51+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_52 : ∀ j : Fin 10, 10*52+j.val < 567 →
    ((sourceBlock (10*52+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*52+j.val)).1 ∧
    (((sourceBlock (10*52+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*52+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_53 : ∀ j : Fin 10, 10*53+j.val < 567 →
    ((sourceBlock (10*53+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*53+j.val)).1 ∧
    (((sourceBlock (10*53+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*53+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_54 : ∀ j : Fin 10, 10*54+j.val < 567 →
    ((sourceBlock (10*54+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*54+j.val)).1 ∧
    (((sourceBlock (10*54+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*54+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_55 : ∀ j : Fin 10, 10*55+j.val < 567 →
    ((sourceBlock (10*55+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*55+j.val)).1 ∧
    (((sourceBlock (10*55+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*55+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 30000 in
private theorem square_chunk_56 : ∀ j : Fin 10, 10*56+j.val < 567 →
    ((sourceBlock (10*56+j.val)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (10*56+j.val)).1 ∧
    (((sourceBlock (10*56+j.val)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (10*56+j.val)).2 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem square_chunk_certificate (c : ℕ) (hc : c < 57) :
    ∀ j : Fin 10, 10*c+j.val < 567 →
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
  · exact square_chunk_32
  · exact square_chunk_33
  · exact square_chunk_34
  · exact square_chunk_35
  · exact square_chunk_36
  · exact square_chunk_37
  · exact square_chunk_38
  · exact square_chunk_39
  · exact square_chunk_40
  · exact square_chunk_41
  · exact square_chunk_42
  · exact square_chunk_43
  · exact square_chunk_44
  · exact square_chunk_45
  · exact square_chunk_46
  · exact square_chunk_47
  · exact square_chunk_48
  · exact square_chunk_49
  · exact square_chunk_50
  · exact square_chunk_51
  · exact square_chunk_52
  · exact square_chunk_53
  · exact square_chunk_54
  · exact square_chunk_55
  · exact square_chunk_56

private theorem square_block_certificate (b : ℕ) (hb : b < 567) :
    ((sourceBlock (b)).filter (fun p => decide (29 ≤ p))).length = (squareBlockStats (b)).1 ∧
    (((sourceBlock (b)).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = (squareBlockStats (b)).2 := by
  have he : 10*(b/10)+b%10 = b := by omega
  have h := square_chunk_certificate (b/10) (by omega) ⟨b%10,Nat.mod_lt _ (by decide)⟩ (show 10*(b/10)+b%10 < 567 from by omega)
  simpa only [he] using h

private theorem square_prefix_count (n : ℕ) (hn : n ≤ 567) :
    ((blockPrefix sourceBlock n).filter (fun p => decide (29 ≤ p))).length = ((List.range n).map (fun b => (squareBlockStats b).1)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PrimeTable.blockPrefix, List.filter_append, List.length_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (square_block_certificate n (by omega)).1]

set_option maxRecDepth 30000 in
theorem square_count : squarePrimes.length = 5739 := by
  rw [squarePrimes, square_prefix_count 567 (by omega)]
  decide +kernel

private theorem square_prefix_ticks (n : ℕ) (hn : n ≤ 567) :
    (((blockPrefix sourceBlock n).filter (fun p => decide (29 ≤ p))).map squareCostTicks).sum = ((List.range n).map (fun b => (squareBlockStats b).2)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PrimeTable.blockPrefix, List.filter_append, List.map_append, List.sum_append, List.range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih (by omega), (square_block_certificate n (by omega)).2]

set_option maxRecDepth 30000 in
theorem square_ticks : (squarePrimes.map squareCostTicks).sum = 31811879833934 := by
  rw [squarePrimes, square_prefix_ticks 567 (by omega)]
  decide +kernel



theorem mixed_square_sum : (∑ p ∈ squareSet, mixedSquareCost p) ≤ (32/1000 : ℝ) := by
  rw [squareSet,List.sum_toFinset _ squarePrimes_nodup]
  have h := list_upper_sum squarePrimes mixedSquareCost squareCostTicks
    (fun p hp => mixed_ticks_upper (mem_squarePrimes.mp hp).2.2.pos)
  rw [square_ticks] at h
  exact h.trans (by norm_num [scale])

end Budget
end Rung6
end SourcePower
end Goldbach
