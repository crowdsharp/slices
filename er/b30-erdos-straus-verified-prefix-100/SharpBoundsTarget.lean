/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b30-erdos-straus-verified-prefix-100/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- @donor: erdos-straus-mod24-elimination | Explicit Egyptian-fraction formulas covering all n≥2 whose residue mod 24 differs from 1. -/
section CrowdSharpDonor
namespace CrowdSharpEgyptianFractions

abbrev HasFour (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem ofCleared {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : 4*x*y*z = n*(x*y + x*z + y*z)) : HasFour n := by
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have he' : (4 : ℚ)*x*y*z = n*((x : ℚ)*y+x*z+y*z) := by exact_mod_cast he
  field_simp [hn',hx',hy',hz']
  linear_combination he'

theorem mod24 (n : ℕ) (hn : 2 ≤ n) (hm : n % 24 ≠ 1) : HasFour n := by
  by_cases h₂ : n % 2 = 0
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 2*k from ⟨n/2, by omega⟩
    exact ofCleared (by omega) (by omega : 0 < k) (by omega : 0 < 2*k)
      (by omega : 0 < 2*k) (by ring)
  by_cases h₃ : n % 3 = 0
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 3*k from ⟨n/3, by omega⟩
    exact ofCleared (by omega) (by omega : 0 < k) (by omega : 0 < 6*k)
      (by omega : 0 < 6*k) (by ring)
  by_cases h₃' : n % 3 = 2
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 3*k+2 from ⟨n/3, by omega⟩
    exact ofCleared (by positivity) (by positivity : 0 < k+1) (by positivity : 0 < 3*k+2)
      (by positivity : 0 < (3*k+2)*(k+1)) (by ring)
  by_cases h₄ : n % 4 = 3
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 4*k+3 from ⟨n/4, by omega⟩
    exact ofCleared (by positivity) (by positivity : 0 < k+1)
      (by positivity : 0 < 2*(4*k+3)*(k+1))
      (by positivity : 0 < 2*(4*k+3)*(k+1)) (by ring)
  have h₈ : n % 8 = 5 := by omega
  obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 8*k+5 from ⟨n/8, by omega⟩
  exact ofCleared (by positivity) (by positivity : 0 < 2*k+2)
    (by positivity : 0 < (8*k+5)*(k+1))
    (by positivity : 0 < (8*k+5)*(2*k+2)) (by ring)

example : HasFour 13 := mod24 13 (by decide) (by decide)

end CrowdSharpEgyptianFractions
end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- Verified prefix `[2, C]` satisfying the Erdős–Straus equation `4/n = 1/x + 1/y + 1/z`. -/
def target_pred (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ C →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

open CrowdSharpEgyptianFractions

private def denominators0 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(7,100,140), (14,196,196), (20,292,730), (25,970,4850),
    (31,1694,4774), (37,3190,4070), (44,1690,2860), (50,1930,4825),
    (55,7502,8470), (62,2169,134478), (67,10600,13400), (73,8670,37230),
    (80,5008,12520), (85,11458,57290), (92,8664,10488), (97,22330,28130),
    (104,9816,15951), (110,12990,14289), (115,21022,105110), (121,35816,42328),
    (127,38380,48260), (133,42826,51842), (140,22120,22120), (145,33466,167330),
    (152,14424,137028), (157,58750,73790)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block0 (i : Fin 26) : HasFour (24*(0+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(0+j.val)+25
      let (a,b,c) := denominators0 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators0 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators1 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(163,48026,132682), (170,22882,57205), (175,69700,97580), (182,37492,37492),
    (187,83440,104720), (194,21532,2088604), (200,43920,46800), (205,109060,114380),
    (211,67280,489520), (217,117986,133210), (224,56896,56896), (229,94952,261976),
    (235,88078,440390), (242,45012,126852), (247,145780,182780), (253,92828,1021108),
    (260,53716,134290), (265,160060,224084), (271,114586,660698), (277,183430,229910),
    (285,33870,214510), (289,117606,1999302), (295,223630,239894), (306,21618,61251),
    (307,225400,282440), (314,56205,17648370)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block1 (i : Fin 26) : HasFour (24*(26+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(26+j.val)+25
      let (a,b,c) := denominators1 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators1 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators2 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(319,224048,341968), (325,194550,505830), (332,63408,5262864), (337,271690,340370),
    (346,38332,179228), (350,139300,139300), (355,276900,425100), (361,273790,472910),
    (367,322300,403700), (374,131032,202504), (379,236028,1005108), (385,387324,401940),
    (391,350336,485248), (397,377230,472430), (404,96540,2437635), (409,261280,1505120),
    (415,275062,1375310), (421,258874,2658194), (427,457622,516670), (434,214396,214396),
    (440,210360,231396), (445,316306,1581530), (451,295364,3249004), (457,500050,626090),
    (465,111972,258860), (470,176062,440155)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block2 (i : Fin 26) : HasFour (24*(52+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(52+j.val)+25
      let (a,b,c) := denominators2 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators2 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators3 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(475,514900,720860), (481,543530,710770), (487,567940,711020), (493,633302,661606),
    (500,199300,498250), (505,407434,2037170), (512,241152,391872), (517,687610,737618),
    (524,158764,10399042), (529,388792,8942216), (535,457318,2286590), (542,168558,22839609),
    (547,727510,880670), (553,649446,1091622), (559,768152,907816), (565,654530,1212490),
    (572,296530,501820), (577,797530,998210), (583,784188,1070388), (590,320008,521560),
    (595,808180,1131452), (602,412972,412972), (607,882700,1104740), (614,256959,1309662),
    (620,306652,766630), (625,749100,1702500)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block3 (i : Fin 26) : HasFour (24*(78+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(78+j.val)+25
      let (a,b,c) := denominators3 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators3 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators4 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(636,70588,5611746), (637,972190,1216670), (644,472696,472696), (649,611948,6731428),
    (655,685654,3428270), (662,459534,547143), (667,1066000,1334000), (676,139828,908882),
    (680,368968,922420), (685,1228890,1271634), (691,866954,2386714), (697,1164130,1456730),
    (703,1117770,1601130), (710,402286,1005715), (715,1257080,1485640), (722,465690,821085),
    (727,1266580,1584860), (733,814262,5909446), (740,437044,1092610), (745,1220310,1875510),
    (752,432144,1269423), (757,1373350,1718390), (765,274410,932994), (770,676060,676060),
    (775,1560850,1641410), (781,886364,9750004)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block4 (i : Fin 26) : HasFour (24*(104+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(104+j.val)+25
      let (a,b,c) := denominators4 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators4 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators5 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(787,1484440,1857320), (794,361266,71711301), (799,1411306,2139722), (805,1479820,2071748),
    (812,751912,751912), (817,1599850,2001650), (823,1665752,1968616), (830,549958,1374895),
    (835,1588838,2235790), (841,974690,28266010), (847,1719580,2151380), (854,831796,831796),
    (860,617940,1328571), (865,1196122,5980610), (871,1900626,2158338), (877,1843630,2306510),
    (884,550524,2339727), (889,2039422,2176526), (895,1829380,2561132), (901,1944358,2437046),
    (907,2040750,2367270), (913,1329660,6737940), (920,760311,1322280), (925,1367890,6839450),
    (932,625128,2387784), (937,2104690,2632970)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block5 (i : Fin 26) : HasFour (24*(130+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(130+j.val)+25
      let (a,b,c) := denominators5 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators5 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators6 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(943,1236232,28433336), (950,853425,1297206), (955,1656578,4559170), (961,2143278,2888766),
    (967,2241700,2804300), (975,404456,2333400), (979,2525820,2582580), (985,2351786,2870290),
    (991,1616088,6873576), (997,2383030,2981030), (1003,2539596,2838372), (1010,1121100,1209900),
    (1015,2353060,3294284), (1021,2272746,3571458), (1027,2561520,3113232), (1034,681285,5821890),
    (1040,996720,1619670), (1045,2297350,3968150), (1053,680562,983034), (1057,2678650,3350690),
    (1064,1291696,1291696), (1070,914422,2286055), (1075,1847710,9238550), (1081,1904816,8526928),
    (1087,2832940,3543620), (1093,1966050,8361450)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block6 (i : Fin 26) : HasFour (24*(156+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(156+j.val)+25
      let (a,b,c) := denominators6 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators6 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators7 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(1099,3178622,3259606), (1105,2871050,3754450), (1111,1794164,19735804), (1117,2991550,3741950),
    (1126,377076,3168564), (1130,1019938,2549845), (1135,2832960,4355520), (1143,474344,542175192),
    (1147,3411240,3606168), (1153,2415116,6645892), (1159,2992918,4452878), (1165,2170162,10850810),
    (1172,1544110,1591540), (1177,3321730,4154810), (1185,520190,24657006), (1189,3459990,4135110),
    (1195,2579580,7253172), (1202,825772,496288972), (1207,3562780,4265300), (1214,1357720,2209480),
    (1219,3484638,4585878), (1225,3989580,4008900), (1232,1732192,1732192), (1237,3669190,4589270),
    (1243,2245988,24705868), (1250,1248250,3120625)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block7 (i : Fin 26) : HasFour (24*(182+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(182+j.val)+25
      let (a,b,c) := denominators7 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators7 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators8 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(1255,3857870,4602838), (1261,3669848,5013736), (1267,3849400,4814600), (1274,1852396,1852396),
    (1280,1308928,3272320), (1285,3000008,8254840), (1292,1545232,2483632), (1297,4033930,5045330),
    (1305,937620,1812732), (1309,3736362,5871426), (1315,3950260,5530364), (1322,998109,1319500098),
    (1327,4222780,5281460), (1334,1655494,2627197), (1339,4732052,4825756), (1345,4702120,4946840),
    (1351,3980046,6254358), (1357,4711504,5121200), (1363,2561030,74269870), (1370,1729468,2813980),
    (1375,4899500,5186500), (1382,1093158,377686089), (1387,4613440,5769920), (1394,1141645,38815930),
    (1399,3682168,8942408), (1405,4549770,6236514)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block8 (i : Fin 26) : HasFour (24*(208+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(208+j.val)+25
      let (a,b,c) := denominators8 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators8 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators9 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(1411,2809218,47756706), (1417,5071770,5663970), (1424,1365360,7594815), (1429,3096446,22461022),
    (1435,4704340,6586076), (1441,5250740,5850460), (1447,5021380,6279980), (1454,1775334,3766587),
    (1460,2239872,2663040), (1465,3432202,17161010), (1473,788054,1160803542), (1477,5231830,6543110),
    (1483,4796022,7536606), (1490,1773994,4434985), (1495,5374226,6681730), (1501,5688948,6358236),
    (1507,5678924,6480100), (1513,5102726,7586182), (1520,2429200,2884675), (1525,6106100,6293980),
    (1532,1346620,257877730), (1537,5665690,7085570), (1544,2680384,2763712), (1549,4359872,11995456),
    (1555,3866974,19334870), (1563,886854,12167341262)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block9 (i : Fin 26) : HasFour (24*(234+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(234+j.val)+25
      let (a,b,c) := denominators9 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators9 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators10 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(1567,5889100,7364900), (1573,6087752,7194616), (1579,3547906,52356482), (1585,4017658,20088290),
    (1592,1475752,73418662), (1597,6116830,7649630), (1603,6729450,6973050), (1610,2959180,2959180),
    (1615,6586140,7360980), (1622,1503592,1219413112), (1627,6348880,7939760), (1633,3708472,85294856),
    (1639,3905588,42961468), (1645,6182380,8655332), (1651,6498336,8238048), (1657,6585250,8235290),
    (1664,2992704,3349632), (1670,2228782,5571955), (1675,7397470,7560950), (1681,7418950,7648550),
    (1687,6825940,8536220), (1694,3276196,3276196), (1700,2771544,4075800), (1705,7085670,8548518),
    (1711,4036190,117049510), (1717,7235710,8597726)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block10 (i : Fin 26) : HasFour (24*(260+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(260+j.val)+25
      let (a,b,c) := denominators10 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators10 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators11 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(1723,4147178,86091418), (1730,2896020,4166532), (1735,6877540,9628556), (1742,1900353,19588254),
    (1747,7320280,9154280), (1755,2186808,2288520), (1760,3440760,3637920), (1765,4982242,24911210),
    (1771,8143150,8589350), (1777,7573930,9471410), (1784,1882056,52462311), (1789,5007100,28802900),
    (1795,5153086,25765430), (1802,3413274,4057203), (1807,7831900,9793940), (1813,7168602,11264946),
    (1819,7588868,10527148), (1825,5326810,26634050), (1832,1932744,221299188), (1837,8303240,9812920),
    (1844,1945416,896836776), (1850,2735410,6838525), (1855,7862020,11006828), (1862,3958612,3958612),
    (1867,8360800,10455200), (1874,2007052,1880607724)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block11 (i : Fin 26) : HasFour (24*(286+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(286+j.val)+25
      let (a,b,c) := denominators11 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators11 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators12 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(1879,6416102,17651326), (1885,6858670,15300110), (1895,756100,286561900), (1897,9333240,9866568),
    (1903,9159062,10203886), (1909,9086840,10434760), (1915,9532870,10030670), (1921,5207718,88531206),
    (1927,8906980,11138060), (1933,5317552,78464336), (1940,3008164,7520410), (1945,10032330,10136562),
    (1951,5772740,41868460), (1957,9812550,10638870), (1963,9779666,10815922), (1969,5637068,62007748),
    (1975,8686700,12948100), (1981,7606474,16744994), (1987,9470440,11842520), (1994,3665740,5962060),
    (2000,3197200,7993000), (2005,6429634,32148170), (2011,7521140,19024060), (2017,9758650,12202850),
    (2023,7700728,18701768), (2030,4705540,4705540)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block12 (i : Fin 26) : HasFour (24*(312+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(312+j.val)+25
      let (a,b,c) := denominators12 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators12 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators13 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(2035,8592672,15433440), (2042,2383012,2433055252), (2047,10051180,12568580), (2054,3201510,9727665),
    (2059,5845430,169517470), (2065,10353910,12600182), (2072,4902352,4902352), (2077,11351274,11651970),
    (2084,2498700,325455675), (2090,4761210,5237331), (2095,7019926,35099630), (2101,10559244,13286724),
    (2107,10733450,13186810), (2113,8401288,20403128), (2120,4941720,5337990), (2125,11207250,13000410),
    (2132,2794888,36333544), (2137,10954690,13698170), (2143,9664930,16693970), (2150,4262128,6931600),
    (2155,10611220,14855708), (2162,3974860,8122540), (2167,11264500,14085500), (2173,6447238,264336758),
    (2180,3798868,9497170), (2185,11620210,14066570)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block13 (i : Fin 26) : HasFour (24*(338+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(338+j.val)+25
      let (a,b,c) := denominators13 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators13 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators14 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(2193,1787244,76851492), (2197,11578630,14478230), (2203,7593358,43676678), (2209,10691560,16606040),
    (2215,8077584,34341360), (2221,6891656,143050168), (2227,11897080,14876360), (2233,10875522,17090106),
    (2240,5729920,5729920), (2245,12177778,14983130), (2252,2916324,410472603), (2257,12526350,14826270),
    (2264,2968072,209991094), (2270,4441255,8717254), (2275,12862850,14877730), (2282,5946892,5946892),
    (2287,12546940,15688820), (2293,7536918,99896838), (2299,14045636,14134252), (2305,11686350,17973150),
    (2312,3770328,16023894), (2317,13710020,14967820), (2323,11024958,20693238), (2329,14355956,14565532),
    (2335,8720758,43603790), (2341,11845460,19055740)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block14 (i : Fin 26) : HasFour (24*(364+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(364+j.val)+25
      let (a,b,c) := denominators14 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators14 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private def denominators15 (i : Fin 26) : ℕ × ℕ × ℕ :=
  ([(2347,13214080,16522880), (2354,4909267,8900914), (2360,4452376,11130940), (2365,14854350,14967150),
    (2372,5916144,7030608), (2377,13554130,16948010), (2384,5570067,7775664), (2389,8349322,85607426),
    (2395,11581262,22498630), (2405,1248130,46180810), (2407,15123500,15780292), (2414,4920990,10276185),
    (2419,14166962,17353906), (2425,9406090,47030450), (2431,14542616,17186728), (2437,14247190,17814470),
    (2444,3673144,47750872), (2450,6855100,6855100), (2455,9640294,48201470), (2461,12635844,22355724),
    (2467,14600200,18255800), (2473,15777740,16865860), (2479,13283420,21368980), (2485,16053100,16892900),
    (2491,10427326,39994838), (2497,14957530,18702530)] : List (ℕ × ℕ × ℕ))[i.val]?.getD (0,0,0)

set_option maxRecDepth 4000 in
private theorem block15 (i : Fin 26) : HasFour (24*(390+i.val)+25) := by
  have check : ∀ j : Fin 26,
      let n := 24*(390+j.val)+25
      let (a,b,c) := denominators15 j
      0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = n*(a*b+a*c+b*c) := by decide +kernel
  have h := check i
  rcases ht : denominators15 i with ⟨a,b,c⟩
  rw [ht] at h
  exact ofCleared (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem allBlocks (k : ℕ) (hk : k < 416) : HasFour (24*k+25) := by
  by_cases h0 : k < 26
  · have hi : k - 0 < 26 := by omega
    have heq : 0 + (k - 0) = k := by omega
    simpa only [heq] using block0 ⟨k - 0,hi⟩
  by_cases h1 : k < 52
  · have hi : k - 26 < 26 := by omega
    have heq : 26 + (k - 26) = k := by omega
    simpa only [heq] using block1 ⟨k - 26,hi⟩
  by_cases h2 : k < 78
  · have hi : k - 52 < 26 := by omega
    have heq : 52 + (k - 52) = k := by omega
    simpa only [heq] using block2 ⟨k - 52,hi⟩
  by_cases h3 : k < 104
  · have hi : k - 78 < 26 := by omega
    have heq : 78 + (k - 78) = k := by omega
    simpa only [heq] using block3 ⟨k - 78,hi⟩
  by_cases h4 : k < 130
  · have hi : k - 104 < 26 := by omega
    have heq : 104 + (k - 104) = k := by omega
    simpa only [heq] using block4 ⟨k - 104,hi⟩
  by_cases h5 : k < 156
  · have hi : k - 130 < 26 := by omega
    have heq : 130 + (k - 130) = k := by omega
    simpa only [heq] using block5 ⟨k - 130,hi⟩
  by_cases h6 : k < 182
  · have hi : k - 156 < 26 := by omega
    have heq : 156 + (k - 156) = k := by omega
    simpa only [heq] using block6 ⟨k - 156,hi⟩
  by_cases h7 : k < 208
  · have hi : k - 182 < 26 := by omega
    have heq : 182 + (k - 182) = k := by omega
    simpa only [heq] using block7 ⟨k - 182,hi⟩
  by_cases h8 : k < 234
  · have hi : k - 208 < 26 := by omega
    have heq : 208 + (k - 208) = k := by omega
    simpa only [heq] using block8 ⟨k - 208,hi⟩
  by_cases h9 : k < 260
  · have hi : k - 234 < 26 := by omega
    have heq : 234 + (k - 234) = k := by omega
    simpa only [heq] using block9 ⟨k - 234,hi⟩
  by_cases h10 : k < 286
  · have hi : k - 260 < 26 := by omega
    have heq : 260 + (k - 260) = k := by omega
    simpa only [heq] using block10 ⟨k - 260,hi⟩
  by_cases h11 : k < 312
  · have hi : k - 286 < 26 := by omega
    have heq : 286 + (k - 286) = k := by omega
    simpa only [heq] using block11 ⟨k - 286,hi⟩
  by_cases h12 : k < 338
  · have hi : k - 312 < 26 := by omega
    have heq : 312 + (k - 312) = k := by omega
    simpa only [heq] using block12 ⟨k - 312,hi⟩
  by_cases h13 : k < 364
  · have hi : k - 338 < 26 := by omega
    have heq : 338 + (k - 338) = k := by omega
    simpa only [heq] using block13 ⟨k - 338,hi⟩
  by_cases h14 : k < 390
  · have hi : k - 364 < 26 := by omega
    have heq : 364 + (k - 364) = k := by omega
    simpa only [heq] using block14 ⟨k - 364,hi⟩
  have hi : k - 390 < 26 := by omega
  have heq : 390 + (k - 390) = k := by omega
  simpa only [heq] using block15 ⟨k - 390,hi⟩

theorem target_bound : target_pred 10000 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn htop
  by_cases h : n % 24 = 1
  · have hN : n ≤ 10000 := by exact_mod_cast htop
    obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 24*k+25 from ⟨n/24-1, by omega⟩
    exact allBlocks k (by omega)
  · exact CrowdSharpEgyptianFractions.mod24 n hn h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
