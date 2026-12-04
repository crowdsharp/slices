import TwinJacobsthal.Pass157ScheduleData

namespace TwinJacobsthal.Pass158
open Pass102.DPMesh Pass139 Pass153 Pass157
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

private def blockDebits : List ℕ := [
  0, 0, 13635076852, 17096551273, 13387468782, 16772009065, 20118742764, 23428102951,
  19731191752, 22967082827, 26166867828, 29330958876, 25648968973, 28742888310, 31802319968, 34827656231,
  31163131566, 34121434782, 37046790948, 39939573554, 36294864786, 39123602639, 41920860394, 44686993733,
  41064270190, 43769204583, 46444056005, 49089163259, 39955197265, 42541816318, 45099683337, 47629121118,
  38495178928, 40968711194, 43414759591, 45833631738, 37091732562, 39457160417, 41796313031, 44109483619,
  35742421907, 38004494193, 40241443371, 42453548987, 34444929181, 36608173126, 38747392474, 40862853798,
  33197143771, 35265876239, 37311631717, 39334664456, 31991865627, 33970203750, 35926564144, 37861189358,
  30827431640, 32719302845, 34590149662, 36440203520, 29702253475, 31511404973, 33300441786, 35069584780,
  28614813732, 30344821475, 32055582766, 33747308424, 27563662346, 29217939500, 30853799007, 32471442136,
  26547413168, 28129218127, 29693396751, 31240141227, 25564740763, 27077184728, 28572758008, 30051644150,
  24614377373, 26060431525, 27490336714, 28904268264, 23695110061, 25077612354, 26444655117, 27796405847,
  22805778234, 24127439823, 25434300580, 26726520552, 21945212992, 23208624327, 24457864266, 25693085760,
  21115771548, 22323408148, 23517474921, 24698118063, 20316231696, 21470459625, 22611692756, 23740070847,
  19545425128, 20648506190, 21739142198, 22817466776, 18802234770, 19856331437, 20898508699, 21928894339,
  18085592273, 19092772359, 20088535728, 21073004592, 17394475636, 18356716734, 19308021915, 20248508082,
  16727906957, 17647100655, 18555818368, 19454171932, 16084950306, 16962906182, 17830826104, 18688817079,
  15464709705, 16303159130, 17131993650, 17951315665, 14866327228, 15666926972, 16458314752, 17240588572,
  14288981186, 15053316844, 15808826203, 16555603072, 13731884415, 14461473671, 15182605802, 15895370614,
  13194282660, 13890578377, 14578770406, 15258944731, 12675453026, 13339846195, 13996474088, 14645419039,
  12174702528, 12808525067, 13434906393, 14053925357, 11691366700, 12295894115, 12893290679, 13483631915,
  11224808288, 11801262208, 12370882553, 12933741663, 10774415999, 11323966588, 11866968371, 12403490653,
  10339603323, 10863371571, 11380863836, 11892146519, 9919807407, 10418867317, 10911912648, 11399007026,
  9514487989, 9989868654, 10459485230, 10923398693, 9123126386, 9575813971, 10022977525, 10464675486,
  8745224529, 9176164158, 9601809838, 10022217579, 8380304052, 8790401605, 9195425748, 9595430174,
  8027905416, 8418029240, 8803291068, 9183742377, 7687587090, 8058569631, 8424892863, 8786606138,
  7358924756, 7711564116, 8059738503, 8403495237, 7041510563, 7376571986, 7707354777, 8033904316,
  6734952417, 7053169698, 7367287043, 7677347970, 6438873301, 6740950140, 7039098418, 7333359872,
  6152910627, 6439521915, 6722369008, 7001491939, 5876715623, 6148508670, 6416695180, 6681313551,
  5609952748, 5867548456, 6121688858, 6372410789, 5352299129, 5596293111, 5836976864, 6074385728,
  5103444035, 5334407682, 5562200284, 5786855746, 4863088366, 5081569868, 5297013864, 5509452882,
  4630944169, 4837469490, 5041085433, 5241823210, 4406734175, 4601807984, 4794095358, 4983626250,
  4190191365, 4374297921, 4555736021, 4734534405, 3981058541, 4154662549, 4325711316, 4494232425,
  3779087934, 3942635352, 4103736408, 4262422379, 3584065410, 3738025912, 3889675168, 4039046842,
  3396097664, 3541013235, 3683749334, 3824337725, 3215479910, 3351866350, 3486197652, 3618503787,
  3042464400, 3170808397, 3297214577, 3421711223, 2877259526, 2998020325, 3116954016, 3234087288,
  2720033476, 2833644447, 2945532783, 3055723672, 2570917641, 2677787752, 2783033824, 2886679626,
  2430009514, 2530524724, 2629508943, 2726984605, 2297415446, 2391940008, 2485021398, 2576680788,
  2171617054, 2260494748, 2348012153, 2434189251, 2052278151, 2135833440, 2218106666, 2299116689,
  1939079539, 2017618660, 2094949551, 2171090013, 1831718107, 1905530098, 1978203546, 2049755253,
  1729905994, 1799263662, 1867548561, 1934776549, 1633369390, 1698530224, 1762680369, 1825834792,
  1541847828, 1603054856, 1663309788, 1722626751, 1455093499, 1512576098, 1569161903, 1624864248,
  1372870611, 1426845271, 1479975332, 1532273377, 1294954780, 1345625825, 1395501529, 1444593771,
  1221132462, 1268692724, 1315504136, 1361577906, 1151200402, 1195831867, 1239758354, 1282990440,
  1084965124, 1126839531, 1168050361, 1208607596, 1022242443, 1061521855, 1100176758, 1138216569,
  962857002, 999694343, 1035944037, 1071614972, 906641826, 941181388, 975168084, 1008610300,
  853438146, 885816067, 917673937, 949019666, 803094982, 833439698, 863295321, 892669309,
  755468747, 783901419, 811874198, 839394121, 710422879, 737057794, 763260359, 789037210,
  667827484, 692772435, 717311011, 741449472, 627559004, 650915649, 673890415, 696489205,
  589499899, 611364100, 632869520, 654021723, 553538352, 574000494, 594125632, 613919011,
  519567977, 538713272, 557542091, 576059378, 487487553, 505396324, 523007968, 540327145,
  457200769, 473948721, 490417780, 506612338, 428615984, 444274458, 459671220, 474810410,
  401645997, 416282210, 430672899, 444821961, 376207829, 389885103, 403332100, 416552493,
  352222516, 365000493, 377562553, 389912153, 329614912, 341549757, 353282206, 364815514,
  308313503, 319458097, 330413022, 341181343, 288250234, 298654353, 308880783, 318932408,
  269360336, 279070825, 288614898, 297995268, 251582172, 260643108, 269548232, 278300096,
  234857083, 243309926, 251616931, 259780497, 219129245, 227012985, 234760264, 242373340,
  204345532, 211696825, 218920474, 226018597, 190455388, 197308688, 204042627, 210659196,
  177410702, 183798382, 190074482, 196240873, 165165696, 171118163, 176966358, 182712038,
  153676806, 159222612, 164671008, 170023641, 142902582, 148068530, 153143505, 158129054,
  132803585, 137614823, 142341128, 146983950, 123342294, 127822410, 132223256, 136546192,
  114483011, 118654120, 122751268, 126775730, 106191778, 110074608, 113888450, 117634499,
  98436294, 102050259, 105599895, 109086320, 91185836, 94549117, 97852428, 101096816,
  84411184, 87540792, 90614511, 93633317, 78084551, 80996401, 83856175, 86664787,
  72179516, 74888484, 77548941, 80161739, 66670960, 69190946, 71665748, 74096165,
  61535001, 63878982, 66180887, 68441459, 56748942, 58929029, 61069937, 63172360,
  52291215, 54318701, 56309712, 58264894, 48141339, 50026758, 51878222, 53696334,
  44279900, 46033074, 47754642, 49445166, 40688521, 42318606, 43919276, 45491055,
  37349835, 38865368, 40353529, 41814805, 34247452, 35656392, 37039862, 38398319,
  31365935, 32675699, 33961768, 35224567, 28690767, 29908269, 31103729, 32277543,
  26208321, 27340002, 28451183, 29542232, 23905828, 24957692, 25990491, 27004569,
  21771345, 22748985, 23708898, 24651403, 19793729, 20702355, 21594500, 22470460,
  17962899, 18807365, 19636509, 20450609, 16260138, 17044962, 17815545, 18572146,
  14677178, 15406569, 16122726, 16825889, 13206260, 13884139, 14549719, 15203224,
  11840108, 12470121, 13088707, 13696076, 10571895, 11157438, 11732366, 12296873,
  9395216, 9939449, 10473822, 10998515, 8304067, 8809931, 9306637, 9794355,
  7292817, 7763048, 8224775, 8678154, 6356188, 6793330, 7222577, 7644073,
  5489231, 5895652, 6294743, 6686639, 4687306, 5065208, 5436304, 5800722,
  3946069, 4297497, 4642609, 4981523, 3261445, 3588302, 3909298, 4224541,
  2629620, 2933675, 3232292, 3525569, 2047022, 2329918, 2607767, 2880664,
  1510301, 1773565, 2032147, 2286134, 1016327, 1261378, 1502085, 1738529,
  562164, 790319, 1014444, 1234615, 145070, 357552, 566297, 771374,
  0, 0, 122022, 313099, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0]

def blockDebit (b : ℕ) : ℕ := blockDebits[b-812]?.getD 0

def debitCost (b : ℕ) : ℕ :=
  roundUp (250002 * (8*(b+1))^2 * blockDebit b * (125000*8+8*b))
    (125000^2*(8*b))

noncomputable def residualExcess (b : ℕ) : ℕ :=
  if b < 210 then highSeedCost (b-32)
  else quarterPlan.bound Pass156.refinedPlan 13 (b-32)

private noncomputable def blockCheck (b : ℕ) : Bool :=
  let need := max (Pass156.refinedPlan.upperData 13 (b/4-32)).2 (Pass146.plan.upperData 13 (b/4-32)).2
  let bound := residualExcess (b/4)
  decide (8*(b+1)*need ≤ 4402*9600016) &&
    (List.range 8).all (fun t =>
      let k := 8*b+t
      decide (6514 ≤ k → D+bound ≤ upper (k-1024)+blockDebit b))

private theorem checked_0 : (List.range 32).all (fun t => blockCheck (812+t)) = true := by
  decide +kernel

private theorem checked_32 : (List.range 32).all (fun t => blockCheck (844+t)) = true := by
  decide +kernel

private theorem checked_64 : (List.range 32).all (fun t => blockCheck (876+t)) = true := by
  decide +kernel

private theorem checked_96 : (List.range 32).all (fun t => blockCheck (908+t)) = true := by
  decide +kernel

private theorem checked_128 : (List.range 32).all (fun t => blockCheck (940+t)) = true := by
  decide +kernel

private theorem checked_160 : (List.range 32).all (fun t => blockCheck (972+t)) = true := by
  decide +kernel

private theorem checked_192 : (List.range 32).all (fun t => blockCheck (1004+t)) = true := by
  decide +kernel

private theorem checked_224 : (List.range 32).all (fun t => blockCheck (1036+t)) = true := by
  decide +kernel

private theorem checked_256 : (List.range 32).all (fun t => blockCheck (1068+t)) = true := by
  decide +kernel

private theorem checked_288 : (List.range 32).all (fun t => blockCheck (1100+t)) = true := by
  decide +kernel

private theorem checked_320 : (List.range 32).all (fun t => blockCheck (1132+t)) = true := by
  decide +kernel

private theorem checked_352 : (List.range 32).all (fun t => blockCheck (1164+t)) = true := by
  decide +kernel

private theorem checked_384 : (List.range 32).all (fun t => blockCheck (1196+t)) = true := by
  decide +kernel

private theorem checked_416 : (List.range 32).all (fun t => blockCheck (1228+t)) = true := by
  decide +kernel

private theorem checked_448 : (List.range 32).all (fun t => blockCheck (1260+t)) = true := by
  decide +kernel

private theorem checked_480 : (List.range 32).all (fun t => blockCheck (1292+t)) = true := by
  decide +kernel

private theorem checked_512 : (List.range 32).all (fun t => blockCheck (1324+t)) = true := by
  decide +kernel

private theorem checked_544 : (List.range 32).all (fun t => blockCheck (1356+t)) = true := by
  decide +kernel

private theorem checked_576 : (List.range 32).all (fun t => blockCheck (1388+t)) = true := by
  decide +kernel

private theorem checked_608 : (List.range 32).all (fun t => blockCheck (1420+t)) = true := by
  decide +kernel

private theorem checked_640 : (List.range 32).all (fun t => blockCheck (1452+t)) = true := by
  decide +kernel

private theorem checked_672 : (List.range 32).all (fun t => blockCheck (1484+t)) = true := by
  decide +kernel

private theorem checked_704 : (List.range 20).all (fun t => blockCheck (1516+t)) = true := by
  decide +kernel

private theorem block_checked {b : ℕ} (hlo : 812 ≤ b) (hhi : b < 1536) :
    blockCheck b = true := by
  by_cases h844 : b < 844
  · have h := List.all_eq_true.mp checked_0 (b-812) (List.mem_range.mpr (by omega))
    rwa [show 812+(b-812) = b by omega] at h
  by_cases h876 : b < 876
  · have h := List.all_eq_true.mp checked_32 (b-844) (List.mem_range.mpr (by omega))
    rwa [show 844+(b-844) = b by omega] at h
  by_cases h908 : b < 908
  · have h := List.all_eq_true.mp checked_64 (b-876) (List.mem_range.mpr (by omega))
    rwa [show 876+(b-876) = b by omega] at h
  by_cases h940 : b < 940
  · have h := List.all_eq_true.mp checked_96 (b-908) (List.mem_range.mpr (by omega))
    rwa [show 908+(b-908) = b by omega] at h
  by_cases h972 : b < 972
  · have h := List.all_eq_true.mp checked_128 (b-940) (List.mem_range.mpr (by omega))
    rwa [show 940+(b-940) = b by omega] at h
  by_cases h1004 : b < 1004
  · have h := List.all_eq_true.mp checked_160 (b-972) (List.mem_range.mpr (by omega))
    rwa [show 972+(b-972) = b by omega] at h
  by_cases h1036 : b < 1036
  · have h := List.all_eq_true.mp checked_192 (b-1004) (List.mem_range.mpr (by omega))
    rwa [show 1004+(b-1004) = b by omega] at h
  by_cases h1068 : b < 1068
  · have h := List.all_eq_true.mp checked_224 (b-1036) (List.mem_range.mpr (by omega))
    rwa [show 1036+(b-1036) = b by omega] at h
  by_cases h1100 : b < 1100
  · have h := List.all_eq_true.mp checked_256 (b-1068) (List.mem_range.mpr (by omega))
    rwa [show 1068+(b-1068) = b by omega] at h
  by_cases h1132 : b < 1132
  · have h := List.all_eq_true.mp checked_288 (b-1100) (List.mem_range.mpr (by omega))
    rwa [show 1100+(b-1100) = b by omega] at h
  by_cases h1164 : b < 1164
  · have h := List.all_eq_true.mp checked_320 (b-1132) (List.mem_range.mpr (by omega))
    rwa [show 1132+(b-1132) = b by omega] at h
  by_cases h1196 : b < 1196
  · have h := List.all_eq_true.mp checked_352 (b-1164) (List.mem_range.mpr (by omega))
    rwa [show 1164+(b-1164) = b by omega] at h
  by_cases h1228 : b < 1228
  · have h := List.all_eq_true.mp checked_384 (b-1196) (List.mem_range.mpr (by omega))
    rwa [show 1196+(b-1196) = b by omega] at h
  by_cases h1260 : b < 1260
  · have h := List.all_eq_true.mp checked_416 (b-1228) (List.mem_range.mpr (by omega))
    rwa [show 1228+(b-1228) = b by omega] at h
  by_cases h1292 : b < 1292
  · have h := List.all_eq_true.mp checked_448 (b-1260) (List.mem_range.mpr (by omega))
    rwa [show 1260+(b-1260) = b by omega] at h
  by_cases h1324 : b < 1324
  · have h := List.all_eq_true.mp checked_480 (b-1292) (List.mem_range.mpr (by omega))
    rwa [show 1292+(b-1292) = b by omega] at h
  by_cases h1356 : b < 1356
  · have h := List.all_eq_true.mp checked_512 (b-1324) (List.mem_range.mpr (by omega))
    rwa [show 1324+(b-1324) = b by omega] at h
  by_cases h1388 : b < 1388
  · have h := List.all_eq_true.mp checked_544 (b-1356) (List.mem_range.mpr (by omega))
    rwa [show 1356+(b-1356) = b by omega] at h
  by_cases h1420 : b < 1420
  · have h := List.all_eq_true.mp checked_576 (b-1388) (List.mem_range.mpr (by omega))
    rwa [show 1388+(b-1388) = b by omega] at h
  by_cases h1452 : b < 1452
  · have h := List.all_eq_true.mp checked_608 (b-1420) (List.mem_range.mpr (by omega))
    rwa [show 1420+(b-1420) = b by omega] at h
  by_cases h1484 : b < 1484
  · have h := List.all_eq_true.mp checked_640 (b-1452) (List.mem_range.mpr (by omega))
    rwa [show 1452+(b-1452) = b by omega] at h
  by_cases h1516 : b < 1516
  · have h := List.all_eq_true.mp checked_672 (b-1484) (List.mem_range.mpr (by omega))
    rwa [show 1484+(b-1484) = b by omega] at h
  · have h := List.all_eq_true.mp checked_704 (b-1516) (List.mem_range.mpr (by omega))
    rwa [show 1516+(b-1516) = b by omega] at h

theorem block_height {b : ℕ} (hlo : 812 ≤ b) (hhi : b < 1536) :
    8*(b+1)*max (Pass156.refinedPlan.upperData 13 (b/4-32)).2 (Pass146.plan.upperData 13 (b/4-32)).2 ≤ 4402*9600016 := by
  have h := block_checked hlo hhi
  simp only [blockCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem block_bound {b k : ℕ} (hlo : 812 ≤ b) (hhi : b < 1536)
    (hk : 6514 ≤ k) (hb : 8*b ≤ k) (ht : k < 8*(b+1)) :
    D+residualExcess (b/4) ≤ upper (k-1024)+blockDebit b := by
  have hh := block_checked hlo hhi
  simp only [blockCheck, Bool.and_eq_true, decide_eq_true_eq] at hh
  have h := List.all_eq_true.mp hh.2 (k-8*b)
    (List.mem_range.mpr (show k-8*b < 8 by omega))
  rw [show 8*b+(k-8*b)=k by omega] at h
  exact of_decide_eq_true h hk

theorem sum_debitCost_le :
    ((List.range 724).map (fun t => debitCost (812+t))).sum ≤ 609516449879649501 := by
  decide +kernel

end TwinJacobsthal.Pass158
