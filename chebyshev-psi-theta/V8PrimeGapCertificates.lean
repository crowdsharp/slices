import ChebyshevGapBasics
import ChebyshevLogCertificate
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-! The finite interval proof and its certified prime-log table from EulerCellRH. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace JacobsthalFormal.V5Transfer.PrimeGap
open scoped BigOperators
noncomputable section

def LogRowsValid (rows : List (ℕ×ℕ)) : Prop :=
  rows.all (fun r=>decide (2≤r.1) && (sharpLogPosNat r.1).any (fun v=>decide (v.hi≤r.2)))=true

instance (rows : List (ℕ×ℕ)) : Decidable (LogRowsValid rows) := by
  unfold LogRowsValid
  infer_instance

theorem log_rows_sound {rows : List (ℕ×ℕ)} (h : LogRowsValid rows) :
    ∀ r∈rows,2≤r.1 ∧ Real.log (r.1:ℝ)*10^18≤(r.2:ℝ) := by
  intro r hr
  have hc := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  refine ⟨hc.1,?_⟩
  cases he : sharpLogPosNat r.1 with
  | none => simp [he] at hc
  | some v =>
    have hv : v.hi≤r.2 := by simpa [he] using hc.2
    have hvR : (v.hi:ℝ)≤(r.2:ℝ) := by exact_mod_cast hv
    have hh := (encloses_sharpLogPosNat he).2
    change Real.log (r.1:ℝ)*1000000000000000000≤(v.hi:ℝ) at hh
    norm_num only [show (10:ℝ)^18=1000000000000000000 by norm_num]
    exact hh.trans hvR

def upperAt (rows : List (ℕ×ℕ)) (b : ℕ) : ℕ :=
  (rows.map (fun r=>(Nat.log r.1 b-1)*r.2)).sum

theorem gap_upper_at {rows : List (ℕ×ℕ)}
    (hv : LogRowsValid rows) (hnodup : (rows.map Prod.fst).Nodup)
    (hcover : ∀ p:ℕ,p≤4096 → p.Prime → p∈rows.map Prod.fst)
    {n b : ℕ} (hn : n≤16777216) (hnb : n≤b) :
    (PrimePowerSeparation.psi n-PrimePowerSeparation.theta n)*10^18≤(upperAt rows b:ℝ) := by
  have hlog := log_rows_sound hv
  have hsqrt : Nat.sqrt n≤4096 := by
    have hh := Nat.sqrt_le' n
    nlinarith
  have hsubset : (Finset.range (Nat.sqrt n+1)).filter Nat.Prime ⊆ (rows.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hp
    have hr' := Finset.mem_range.mp hr
    exact List.mem_toFinset.mpr (hcover p (by omega) hp)
  have hsum : PrimePowerSeparation.psi n-PrimePowerSeparation.theta n ≤
      (rows.map (fun r=>((Nat.log r.1 n-1:ℕ):ℝ)*Real.log (r.1:ℝ))).sum := by
    rw [PrimePowerSeparation.psi_sub_theta]
    calc
      _ ≤ ∑ p ∈ (rows.map Prod.fst).toFinset,((Nat.log p n-1:ℕ):ℝ)*Real.log (p:ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
        intro p hp _
        obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        have h2 := (hlog r hr).1
        subst p
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1≤r.1 by omega)))
      _ = _ := by rw [List.sum_toFinset _ hnodup];simp only [List.map_map,Function.comp_def]
  have hterm (r : ℕ×ℕ) (hr : r∈rows) :
      (((Nat.log r.1 n-1:ℕ):ℝ)*Real.log (r.1:ℝ))*10^18≤(((Nat.log r.1 b-1)*r.2:ℕ):ℝ) := by
    have hc : ((Nat.log r.1 n-1:ℕ):ℝ)≤((Nat.log r.1 b-1:ℕ):ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right (Nat.log_mono_right hnb) 1
    have h1 := mul_le_mul_of_nonneg_left (hlog r hr).2 (Nat.cast_nonneg (Nat.log r.1 n-1))
    have h2 := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg r.2 : (0:ℝ)≤r.2)
    push_cast
    calc
      _ = ((Nat.log r.1 n-1:ℕ):ℝ)*(Real.log (r.1:ℝ)*10^18) := by ring
      _ ≤ ((Nat.log r.1 n-1:ℕ):ℝ)*(r.2:ℝ) := h1
      _ ≤ _ := h2
  have aux (qs : List (ℕ×ℕ)) (hq : ∀ r∈qs,
      (((Nat.log r.1 n-1:ℕ):ℝ)*Real.log (r.1:ℝ))*10^18≤(((Nat.log r.1 b-1)*r.2:ℕ):ℝ)) :
      (qs.map (fun r=>((Nat.log r.1 n-1:ℕ):ℝ)*Real.log (r.1:ℝ))).sum*10^18≤(upperAt qs b:ℝ) := by
    induction qs with
    | nil => simp [upperAt]
    | cons r qs ih =>
      have ht := hq r List.mem_cons_self
      have hs := ih (fun q hq'=>hq q (List.mem_cons_of_mem _ hq'))
      simpa only [upperAt,List.map_cons,List.sum_cons,add_mul,Nat.cast_add] using add_le_add ht hs
  exact (mul_le_mul_of_nonneg_right hsum (by norm_num)).trans (aux rows hterm)

end

def CellsValid (rows : List (ℕ×ℕ)) : ℕ → List (ℕ×ℕ) → Prop
  | _, [] => True
  | start, (a,b)::cs => a=start ∧ a≤b ∧ (upperAt rows b)^2<4*a*10^36 ∧ CellsValid rows (b+1) cs

def cellsEnd : ℕ → List (ℕ×ℕ) → ℕ
  | start, [] => start
  | _, (_,b)::cs => cellsEnd (b+1) cs

theorem cells_cover {rows cs : List (ℕ×ℕ)} {start n : ℕ}
    (h : CellsValid rows start cs) (hl : start≤n) (hu : n<cellsEnd start cs) :
    ∃ a b : ℕ,a≤n ∧ n≤b ∧ (upperAt rows b)^2<4*a*10^36 := by
  induction cs generalizing start with
  | nil => simp only [cellsEnd] at hu;omega
  | cons c cs ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨he,hab,hb,ht⟩ := h
    by_cases hnb : n≤b
    · exact ⟨a,b,by omega,hnb,hb⟩
    · exact ih ht (by omega) hu

noncomputable section
theorem gap_lt_two_sqrt_of_cells {rows cs : List (ℕ×ℕ)}
    (hv : LogRowsValid rows) (hnodup : (rows.map Prod.fst).Nodup)
    (hcover : ∀ p:ℕ,p≤4096 → p.Prime → p∈rows.map Prod.fst)
    {start : ℕ} (hc : CellsValid rows start cs) {x : ℝ}
    (hx : 0≤x) (hl : start≤⌊x⌋₊) (hu : ⌊x⌋₊<cellsEnd start cs)
    (hn : ⌊x⌋₊≤16777216) : mangoldtSummatory x-primeThetaSummatory x<2*Real.sqrt x := by
  obtain ⟨a,b,ha,hb,hsq⟩ := cells_cover hc hl hu
  have h := gap_upper_at hv hnodup hcover hn hb
  rw [←mangoldtSummatory_eq_primePowerPsi,←primeThetaSummatory_eq_primePowerTheta] at h
  have hsqR : (upperAt rows b:ℝ)^2<4*(a:ℝ)*10^36 := by exact_mod_cast hsq
  have haR : (a:ℝ)≤x := (show (a:ℝ)≤(⌊x⌋₊:ℝ) by exact_mod_cast ha).trans (Nat.floor_le hx)
  have hr := Real.sq_sqrt hx
  have hnng := mangoldt_primeTheta_gap_nonneg x
  have hu0 : (0:ℝ)≤upperAt rows b := Nat.cast_nonneg _
  have hs0 := Real.sqrt_nonneg x
  by_contra hnot
  have hbnd : 2*Real.sqrt x≤mangoldtSummatory x-primeThetaSummatory x := le_of_not_gt hnot
  nlinarith [mul_self_le_mul_self (by positivity : (0:ℝ)≤2*Real.sqrt x*10^18)
    (show 2*Real.sqrt x*10^18≤(upperAt rows b:ℝ) by nlinarith [h,hbnd])]
end

set_option maxHeartbeats 0

def logRows_0 : List (ℕ×ℕ) := [(2,693147180559945349), (3,1098612288668109757), (5,1609437912434100467), (7,1945910149055313425), (11,2397895272798370691), (13,2564949357461536898), (17,2833213344056216255), (19,2944438979166440629), (23,3135494215929149874), (29,3367295829986474227), (31,3433987204485146443), (37,3610917912644224652), (41,3713572066704308031), (43,3761200115693562649), (47,3850147601710058809), (53,3970291913552122076), (59,4077537443905719688), (61,4110873864173311484), (67,4204692619390966311), (71,4262679877041315673), (73,4290459441148391381), (79,4369447852467021743), (83,4418840607796598188), (89,4488636369732140106), (97,4574710978503383086), (101,4615120516841259712), (103,4634728988229636051), (107,4672828834461906453), (109,4691347882229143979), (113,4727387818712340845), (127,4844187086458591551), (131,4875197323201151838), (137,4919980925828125208), (139,4934473933130692050), (149,5003946305945459430), (151,5017279836814924618), (157,5056245805348308344), (163,5093750200806762641), (167,5117993812416755413), (173,5153291594497779255), (179,5187385805840755301), (181,5198497031265826051), (191,5252273428046630177), (193,5262690188904885855), (197,5283203728737988811), (199,5293304824724492699), (211,5351858133476066816), (223,5407171771460119080), (227,5424950017481402992), (229,5433722003554239964), (233,5451038453565700884), (239,5476463551931510982), (241,5484796933490655312), (251,5525452939131784200), (257,5549076084895220135), (263,5572154032177764881), (269,5594711379601839435), (271,5602118820879701231), (277,5624017506187338831), (281,5638354669333746095), (283,5645446897643237955), (293,5680172609017067635), (307,5726847747587197485), (311,5739792912179234465), (313,5746203190540153543), (317,5758901773877280943), (331,5802118375377063246), (337,5820082930352362068), (347,5849324779946859538), (349,5855071922202427508), (353,5866468056933297110), (359,5883322388488279216), (367,5905361848054570614), (373,5921578419643815884), (379,5937536205082426694), (383,5948034989180646332), (389,5963579343618446636), (397,5983936280687190754), (401,5993961427306569530), (409,6013715156042802088), (419,6037870919922138091), (421,6042632833682381777), (431,6066108090103748147), (433,6070737728002490203), (439,6084499413075171709), (443,6093569770045135997), (449,6107022887742254651), (457,6124683390894205059), (461,6133398042996648877), (463,6137727054086234431), (467,6146329257668897667), (479,6171700597410915589), (487,6188264123082590149), (491,6196444127794520935), (499,6212606095751519023), (503,6220590170099739561), (509,6232448016550523097), (521,6255750041753367292), (523,6259581464064923276), (541,6293419278846481892), (547,6304448802421981578), (557,6322565239927284394), (563,6333279628139690754), (569,6343880434126331290), (571,6347389209656010586), (577,6357842266508099934), (587,6375024819828096818), (593,6385194398997725820), (599,6395261598115449718), (601,6398594934535207950), (607,6408528791059498632), (613,6418364935936211768), (617,6424869023905388180), (619,6428105272684596474), (631,6447305862541213528), (641,6463029456920670425), (643,6466144724237619775), (647,6472346294500900953), (653,6481577129276431449), (659,6490723534502507605), (661,6493753839851686671), (673,6511745329644728189), (677,6517671272912275377), (683,6526494859570790447), (691,6538139823767670281), (701,6552507887034590475), (709,6563855526532127881), (719,6577861357721047073), (727,6588926477533519749), (733,6597145701886651877), (739,6605297920948202157), (743,6610696044717759545), (751,6621405651764135125), (757,6629363253437449159), (761,6634633357861686221), (769,6645090969505644353), (773,6650279048587422343), (787,6668228248417403607), (797,6680854678790215423), (809,6695798917058492071), (811,6698268054115413305)]
theorem validLogs_0 : LogRowsValid logRows_0 := by decide +kernel

def logRows_1 : List (ℕ×ℕ) := [(821,6710523109452428622), (823,6712956200677070212), (827,6717804695023691714), (829,6720220155135295374), (839,6732210706467206576), (853,6748759547491679518), (857,6753437918597780190), (859,6755768921984255770), (863,6760414691083428344), (877,6776506992372183436), (881,6781057625936179906), (883,6783325200603960410), (887,6787844982309579888), (907,6810142450115137000), (911,6814542897259958718), (919,6823286122355687448), (929,6834108738813838914), (937,6842683282238422584), (941,6846943139585380032), (947,6853299093186078640), (953,6859614903654202508), (967,6874198495453294718), (971,6878326468291325306), (977,6884486652042783136), (983,6890609120147166946), (991,6898714534329988386), (997,6904750769961838728), (1009,6916715020353609350), (1013,6920671504248683776), (1019,6926577033222725208), (1021,6928537818164665946), (1031,6938284484016960339), (1033,6940222469119638961), (1039,6946013991099227807), (1049,6955592608396297589), (1051,6957497370876951537), (1061,6966967138613983545), (1063,6968850378341948341), (1069,6974478911025045639), (1087,6991176887121209853), (1091,6994849985833071229), (1093,6996681488176538973), (1097,7000334460275230659), (1103,7005789019253502879), (1109,7011213987350367447), (1117,7018401799069201121), (1123,7023758954738443591), (1129,7029087564149662427), (1151,7048386408721883055), (1153,7050122520269059435), (1163,7058758152518664837), (1171,7065613363597717749), (1181,7074116816197362715), (1187,7079184394609668445), (1193,7084226422097916523), (1201,7090909822079983947), (1213,7100851908944050539), (1217,7104144092987527579), (1223,7109062135687172763), (1229,7113956109566035233), (1231,7115582126184453917), (1237,7120444372392488309), (1249,7130098510125578085), (1259,7138073034044347575), (1277,7152268856032539697), (1279,7153833801578843099), (1283,7156956364615636856), (1289,7161622002939187814), (1291,7163172390846642926), (1297,7167809184316444308), (1301,7170888478512505700), (1303,7172424577124845546), (1307,7175489713624222372), (1319,7184629152717315024), (1321,7186144304522325744), (1327,7190676034332207934), (1361,7215975002651466500), (1367,7220373836723949986), (1373,7224753405767971472), (1381,7230563153409292542), (1399,7243512974665481600), (1409,7250635511898680640), (1423,7260522598089852792), (1427,7263329617476836838), (1429,7264730177929867830), (1433,7267525427828172274), (1439,7271703706887368240), (1447,7277247726631484286), (1451,7280008252884188270), (1453,7281385663570283324), (1459,7285506548522786070), (1471,7293697720601437940), (1481,7300472814267799206), (1483,7301822342137932516), (1487,7304515946460155494), (1489,7305860032684009406), (1493,7308542797539190808), (1499,7312553498102598126), (1511,7320526962272739990), (1523,7328437352895162232), (1531,7333676395657684176), (1543,7341483852363161264), (1549,7345364840416869050), (1553,7347943823148687488), (1559,7351799869057776942), (1567,7356918242356021248), (1571,7359467638255621578), (1579,7364547014255642512), (1583,7367077059881012570), (1597,7375882148215012856), (1601,7378383712996715108), (1607,7382124365737513008), (1609,7383368146992383630), (1613,7385851078125209280), (1619,7389563953677635550), (1621,7390798521735676524), (1627,7394493107219038218), (1637,7400620577371135324), (1657,7412764017426563351), (1663,7416378479192928115), (1667,7418780882750794441), (1669,7419979923661835515), (1693,7434257382133135753), (1697,7436617265234226753), (1699,7437795121671932463), (1709,7443663683115591327), (1721,7450660796211539855), (1723,7451822236527930063), (1733,7457609289715606519), (1741,7462214939768189479), (1747,7465655310134057003), (1753,7469083884921234933), (1759,7472500744737558607), (1777,7482681828154651767), (1783,7486052617863140845), (1787,7488293515159428477), (1789,7489412083508719601), (1801,7496097345175956517), (1811,7501634457883413815), (1823,7508238774678663475), (1831,7512617544674511147)]
theorem validLogs_1 : LogRowsValid logRows_1 := by decide +kernel

def logRows_2 : List (ℕ×ℕ) := [(1847,7521317980199240399), (1861,7528869256642251195), (1867,7532088143541723049), (1871,7534228326274090053), (1873,7535296702444088947), (1877,7537430036586509255), (1879,7538494999413465753), (1889,7543802867501509991), (1901,7550135342488429597), (1907,7553286605600419501), (1913,7556427969440253311), (1931,7565793282428514879), (1933,7566828479208331329), (1949,7575071699507561245), (1951,7576097340623111645), (1973,7587310506022615783), (1979,7590346945602566163), (1987,7594381242551817285), (1993,7597396320212795151), (1997,7599401333415815651), (1999,7600402334500400499), (2003,7602401335665818687), (2011,7606387389772652483), (2017,7609366537954212205), (2027,7614312146452000471), (2029,7615298339825815177), (2039,7620214770574455607), (2053,7627057417018934024), (2063,7631916513071252276), (2069,7634820677745543482), (2081,7640603826393634876), (2083,7641564441260972446), (2087,7643482907077201202), (2089,7644440761556566238), (2099,7649216319820633438), (2111,7654917047848321062), (2113,7655864017616057152), (2129,7663407664893479922), (2131,7664346632098617592), (2137,7667158255319148072), (2141,7669028288589683246), (2143,7669961995473577470), (2153,7674617497364363480), (2161,7678326356506886424), (2179,7686621334944620326), (2203,7697575346802343574), (2207,7699389406256736852), (2213,7702104340051050110), (2221,7705712823894427894), (2237,7712890961490130058), (2239,7713784616598755274), (2243,7715569534520208768), (2251,7719129840906732690), (2267,7726212650507529444), (2269,7727094484779842176), (2273,7728855823852543654), (2281,7732369222284388480), (2287,7734996194022781588), (2293,7737616282857904890), (2297,7739359202689098702), (2309,7744569809354495806), (2311,7745435610274381174), (2333,7754910272021430418), (2339,7757478766584179476), (2341,7758333467490911218), (2347,7760893195851023962), (2351,7762596048540069958), (2357,7765144902936131562), (2371,7771067086065405926), (2377,7773594467360194372), (2381,7775275846486863228), (2383,7776115477098742572), (2389,7778630147325809984), (2393,7780303087908373770), (2399,7782807262839695018), (2411,7787796878181171498), (2417,7790282380703483460), (2423,7792761720816526180), (2437,7798523053625206672), (2441,7800163070392960518), (2447,7802618063442672108), (2459,7807510042216193012), (2467,7810758116529357146), (2473,7813187267521416654), (2477,7814803429489360004), (2503,7825245291431774662), (2521,7832410927187920272), (2531,7836369760545124500), (2539,7839525581704678882), (2543,7841099765422120086), (2549,7843456404376115890), (2551,7844240718141811842), (2557,7846589975291187066), (2579,7855157005881345245), (2591,7859799180562110435), (2593,7860570785538664853), (2609,7866722285136728897), (2617,7869783902530146323), (2621,7871311203323406807), (2633,7875879159496309867), (2647,7881182202227101733), (2657,7884952945759813971), (2659,7885705391243020279), (2663,7887208585813932693), (2671,7890208213109961333), (2677,7892452043520352973), (2683,7894690850425624603), (2687,7896180608615491689), (2689,7896924656268865133), (2693,7898411092811599373), (2699,7900636613018005117), (2707,7903596289614301647), (2711,7905072849498665987), (2713,7905810312658932209), (2719,7908019444632471177), (2729,7911690520708338937), (2731,7912423121473705475), (2741,7916078096302786253), (2749,7918992488165246175), (2753,7920446505142607781), (2767,7925518979786926371), (2777,7929126487306800011), (2789,7933438387627489417), (2791,7934155233536322635), (2797,7936302693201960189), (2801,7937731775260108989), (2803,7938445551164788743), (2819,7944137491114113013), (2833,7949091499830517015), (2837,7950502434808851809), (2843,7952615111651000245), (2851,7955425088912672457), (2857,7957527402230773535), (2861,7958926493050110721), (2879,7965198290612176337), (2887,7967973179662935559), (2897,7971430997769350863), (2903,7973499964024630355), (2909,7975564658495202095), (2917,7978310969867721879), (2927,7981733286691886311)]
theorem validLogs_2 : LogRowsValid logRows_2 := by decide +kernel

def logRows_3 : List (ℕ×ℕ) := [(2939,7985824666418917813), (2953,7990576881743923131), (2957,7991930519852477677), (2963,7993957547573565701), (2969,7995980474763760263), (2971,7996653875462608105), (2999,8006034178749009549), (3001,8006700845440367577), (3011,8010027528481734293), (3019,8012680929706839263), (3023,8014004994779458517), (3037,8018625465045749229), (3041,8019941687677365107), (3049,8022568946988255239), (3061,8026496938945412967), (3067,8028455164114251995), (3079,8032360147924500835), (3083,8033658427886150821), (3089,8035602692918582167), (3109,8042056410058754273), (3119,8045267716607803721), (3121,8045908742270779893), (3137,8051022208190678607), (3163,8059276223305649301), (3167,8060540046538640257), (3169,8061171359690921205), (3181,8064950891749144573), (3187,8066835314417336875), (3191,8068089626278243971), (3203,8071843149609158605), (3209,8073714641109857333), (3217,8076204527239026809), (3221,8077447149331199287), (3229,8079927770758275673), (3251,8086717920303905803), (3253,8087332926473351915), (3257,8088561805276233951), (3259,8089175678837562003), (3271,8092851027538384371), (3299,8101374671228581902), (3301,8101980731853193492), (3307,8103796712981793262), (3313,8105609402299896340), (3319,8107418811719975090), (3323,8108623268354594758), (3329,8110427237575025420), (3331,8111027838193680130), (3343,8114623886420099088), (3347,8115819701211327088), (3359,8119398589612293222), (3361,8119993827725106140), (3371,8122964715234061204), (3373,8123557835061650722), (3389,8128290171607051816), (3391,8128880142125639092), (3407,8133587417660967042), (3413,8135346948906707518), (3433,8141189793457692536), (3449,8145839612936841386), (3457,8148156439921625010), (3461,8149312843635344730), (3463,8149890544402422438), (3467,8151044945685023910), (3469,8151621646969750184), (3491,8157943507105036510), (3499,8160232492367688506), (3511,8163656176168432718), (3517,8165363632473982930), (3527,8168202930236052472), (3529,8168769823675270544), (3533,8169902647359145694), (3539,8171599480345463856), (3541,8172164452111904208), (3547,8173857454773622308), (3557,8176672771948455676), (3559,8177234885510193152), (3571,8180600947594448920), (3581,8183397369998433178), (3583,8183955717304954288), (3593,8186742787113519208), (3607,8190631680903539470), (3613,8192293731147640696), (3617,8193400231952098422), (3623,8195057690895077706), (3631,8197263371414336260), (3637,8198914444986989510), (3643,8200562797008564270), (3659,8204945165019207286), (3671,8208219383496834768), (3673,8208764045819667788), (3677,8209852481301272480), (3691,8213652703029999046), (3697,8215276958936632390), (3701,8216358332386156452), (3709,8218517577489591278), (3719,8221210093925070516), (3727,8223358899479258888), (3733,8224967478914584316), (3739,8226573474977114196), (3761,8232440158470336866), (3767,8234034207692041544), (3769,8234564993267135906), (3779,8237214703349489442), (3793,8240912541688899410), (3797,8241966560231802798), (3803,8243545507928260134), (3821,8248267447446900426), (3823,8248790733696413270), (3833,8251403065380555566), (3847,8255048902752295598), (3851,8256088133814909364), (3853,8256607344626158062), (3863,8259199362666281780), (3877,8262816937670929604), (3881,8263848131368906782), (3889,8265907334155747760), (3907,8270525095055071058), (3911,8271548374755514594), (3917,8273081333665831780), (3919,8273591798199631934), (3923,8274611946209553040), (3929,8276140219558460238), (3931,8276649125421860796), (3943,8279697133877627650), (3947,8280711075662847588), (3967,8285765420514330612), (3989,8291295851905407100), (4001,8294299608857235502), (4003,8294799358992574092), (4007,8295798110636145030), (4013,8297294370266917198), (4019,8298788394449201582), (4021,8299285906897274492), (4027,8300776960851454636), (4049,8306225216032161594), (4051,8306719043202691032), (4057,8308199063206447708), (4073,8312135107648413054), (4079,8313607139317558926), (4091,8316544717929399040), (4093,8317033476492403476)]
theorem validLogs_3 : LogRowsValid logRows_3 := by decide +kernel

end JacobsthalFormal.V5Transfer.PrimeGap

namespace JacobsthalFormal.V8Transfer.PrimeGap
open V5Transfer.PrimeGap
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
theorem valid_append {ps qs : List (ℕ×ℕ)} (hp : LogRowsValid ps) (hq : LogRowsValid qs) :
    LogRowsValid (ps++qs) := by
  simpa only [LogRowsValid,List.all_append,Bool.and_eq_true] using And.intro hp hq

def logRows : List (ℕ×ℕ) := logRows_0++logRows_1++logRows_2++logRows_3

theorem validLogs : LogRowsValid logRows := by
  exact valid_append (ps:=logRows_0) (qs:=logRows_1++logRows_2++logRows_3) validLogs_0
    (valid_append (ps:=logRows_1) (qs:=logRows_2++logRows_3) validLogs_1
      (valid_append (ps:=logRows_2) (qs:=logRows_3) validLogs_2 validLogs_3))

theorem logRows_sorted : List.IsChain (fun a b : ℕ=>a<b) (logRows.map Prod.fst) := by decide +kernel

theorem logRows_nodup : (logRows.map Prod.fst).Nodup :=
  (List.isChain_iff_pairwise.mp logRows_sorted).nodup

def PrimeBlockChecked (j : ℕ) : Prop :=
  (List.range' (64*j) 64).all (fun p=>
    decide (p≤1) || (List.range' 2 63).any (fun q=>decide (q<p) && (p%q==0)) ||
      (logRows.map Prod.fst).contains p)=true

instance (j : ℕ) : Decidable (PrimeBlockChecked j) := by
  unfold PrimeBlockChecked
  infer_instance

theorem primeBlock_00 : PrimeBlockChecked 0 := by decide +kernel
theorem primeBlock_01 : PrimeBlockChecked 1 := by decide +kernel
theorem primeBlock_02 : PrimeBlockChecked 2 := by decide +kernel
theorem primeBlock_03 : PrimeBlockChecked 3 := by decide +kernel
theorem primeBlock_04 : PrimeBlockChecked 4 := by decide +kernel
theorem primeBlock_05 : PrimeBlockChecked 5 := by decide +kernel
theorem primeBlock_06 : PrimeBlockChecked 6 := by decide +kernel
theorem primeBlock_07 : PrimeBlockChecked 7 := by decide +kernel
theorem primeBlock_08 : PrimeBlockChecked 8 := by decide +kernel
theorem primeBlock_09 : PrimeBlockChecked 9 := by decide +kernel
theorem primeBlock_10 : PrimeBlockChecked 10 := by decide +kernel
theorem primeBlock_11 : PrimeBlockChecked 11 := by decide +kernel
theorem primeBlock_12 : PrimeBlockChecked 12 := by decide +kernel
theorem primeBlock_13 : PrimeBlockChecked 13 := by decide +kernel
theorem primeBlock_14 : PrimeBlockChecked 14 := by decide +kernel
theorem primeBlock_15 : PrimeBlockChecked 15 := by decide +kernel
theorem primeBlock_16 : PrimeBlockChecked 16 := by decide +kernel
theorem primeBlock_17 : PrimeBlockChecked 17 := by decide +kernel
theorem primeBlock_18 : PrimeBlockChecked 18 := by decide +kernel
theorem primeBlock_19 : PrimeBlockChecked 19 := by decide +kernel
theorem primeBlock_20 : PrimeBlockChecked 20 := by decide +kernel
theorem primeBlock_21 : PrimeBlockChecked 21 := by decide +kernel
theorem primeBlock_22 : PrimeBlockChecked 22 := by decide +kernel
theorem primeBlock_23 : PrimeBlockChecked 23 := by decide +kernel
theorem primeBlock_24 : PrimeBlockChecked 24 := by decide +kernel
theorem primeBlock_25 : PrimeBlockChecked 25 := by decide +kernel
theorem primeBlock_26 : PrimeBlockChecked 26 := by decide +kernel
theorem primeBlock_27 : PrimeBlockChecked 27 := by decide +kernel
theorem primeBlock_28 : PrimeBlockChecked 28 := by decide +kernel
theorem primeBlock_29 : PrimeBlockChecked 29 := by decide +kernel
theorem primeBlock_30 : PrimeBlockChecked 30 := by decide +kernel
theorem primeBlock_31 : PrimeBlockChecked 31 := by decide +kernel
theorem primeBlock_32 : PrimeBlockChecked 32 := by decide +kernel
theorem primeBlock_33 : PrimeBlockChecked 33 := by decide +kernel
theorem primeBlock_34 : PrimeBlockChecked 34 := by decide +kernel
theorem primeBlock_35 : PrimeBlockChecked 35 := by decide +kernel
theorem primeBlock_36 : PrimeBlockChecked 36 := by decide +kernel
theorem primeBlock_37 : PrimeBlockChecked 37 := by decide +kernel
theorem primeBlock_38 : PrimeBlockChecked 38 := by decide +kernel
theorem primeBlock_39 : PrimeBlockChecked 39 := by decide +kernel
theorem primeBlock_40 : PrimeBlockChecked 40 := by decide +kernel
theorem primeBlock_41 : PrimeBlockChecked 41 := by decide +kernel
theorem primeBlock_42 : PrimeBlockChecked 42 := by decide +kernel
theorem primeBlock_43 : PrimeBlockChecked 43 := by decide +kernel
theorem primeBlock_44 : PrimeBlockChecked 44 := by decide +kernel
theorem primeBlock_45 : PrimeBlockChecked 45 := by decide +kernel
theorem primeBlock_46 : PrimeBlockChecked 46 := by decide +kernel
theorem primeBlock_47 : PrimeBlockChecked 47 := by decide +kernel
theorem primeBlock_48 : PrimeBlockChecked 48 := by decide +kernel
theorem primeBlock_49 : PrimeBlockChecked 49 := by decide +kernel
theorem primeBlock_50 : PrimeBlockChecked 50 := by decide +kernel
theorem primeBlock_51 : PrimeBlockChecked 51 := by decide +kernel
theorem primeBlock_52 : PrimeBlockChecked 52 := by decide +kernel
theorem primeBlock_53 : PrimeBlockChecked 53 := by decide +kernel
theorem primeBlock_54 : PrimeBlockChecked 54 := by decide +kernel
theorem primeBlock_55 : PrimeBlockChecked 55 := by decide +kernel
theorem primeBlock_56 : PrimeBlockChecked 56 := by decide +kernel
theorem primeBlock_57 : PrimeBlockChecked 57 := by decide +kernel
theorem primeBlock_58 : PrimeBlockChecked 58 := by decide +kernel
theorem primeBlock_59 : PrimeBlockChecked 59 := by decide +kernel
theorem primeBlock_60 : PrimeBlockChecked 60 := by decide +kernel
theorem primeBlock_61 : PrimeBlockChecked 61 := by decide +kernel
theorem primeBlock_62 : PrimeBlockChecked 62 := by decide +kernel
theorem primeBlock_63 : PrimeBlockChecked 63 := by decide +kernel

theorem primeBlocks : ∀ j : Fin 64, PrimeBlockChecked j.val := by
  intro j
  fin_cases j
  · exact primeBlock_00
  · exact primeBlock_01
  · exact primeBlock_02
  · exact primeBlock_03
  · exact primeBlock_04
  · exact primeBlock_05
  · exact primeBlock_06
  · exact primeBlock_07
  · exact primeBlock_08
  · exact primeBlock_09
  · exact primeBlock_10
  · exact primeBlock_11
  · exact primeBlock_12
  · exact primeBlock_13
  · exact primeBlock_14
  · exact primeBlock_15
  · exact primeBlock_16
  · exact primeBlock_17
  · exact primeBlock_18
  · exact primeBlock_19
  · exact primeBlock_20
  · exact primeBlock_21
  · exact primeBlock_22
  · exact primeBlock_23
  · exact primeBlock_24
  · exact primeBlock_25
  · exact primeBlock_26
  · exact primeBlock_27
  · exact primeBlock_28
  · exact primeBlock_29
  · exact primeBlock_30
  · exact primeBlock_31
  · exact primeBlock_32
  · exact primeBlock_33
  · exact primeBlock_34
  · exact primeBlock_35
  · exact primeBlock_36
  · exact primeBlock_37
  · exact primeBlock_38
  · exact primeBlock_39
  · exact primeBlock_40
  · exact primeBlock_41
  · exact primeBlock_42
  · exact primeBlock_43
  · exact primeBlock_44
  · exact primeBlock_45
  · exact primeBlock_46
  · exact primeBlock_47
  · exact primeBlock_48
  · exact primeBlock_49
  · exact primeBlock_50
  · exact primeBlock_51
  · exact primeBlock_52
  · exact primeBlock_53
  · exact primeBlock_54
  · exact primeBlock_55
  · exact primeBlock_56
  · exact primeBlock_57
  · exact primeBlock_58
  · exact primeBlock_59
  · exact primeBlock_60
  · exact primeBlock_61
  · exact primeBlock_62
  · exact primeBlock_63

theorem logRows_cover (p : ℕ) (hp : p≤4096) (hprime : p.Prime) : p∈logRows.map Prod.fst := by
  have hlt : p<4096 := by
    by_contra h
    have he : p=4096 := by omega
    subst p
    norm_num at hprime
  have hj : p/64<64 := by omega
  have hk : p%64<64 := Nat.mod_lt _ (by norm_num)
  have hc := primeBlocks ⟨p/64,hj⟩
  have hm : p∈List.range' (64*(p/64)) 64 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc p hm
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff] at h
  rcases h with (hsmall | ⟨q,hq,hqlt,hmod⟩) | hmem
  · have := hprime.two_le
    omega
  · have hq2 := (List.mem_range'_1.mp hq).1
    have hd := hprime.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod)
    omega
  · exact hmem


def fastLog (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1,n => if p≤n ∧ 1<p then fastLog p fuel (n/p)+1 else 0

theorem fastLog_eq {p fuel n : ℕ} (h : Nat.log p n≤fuel) : fastLog p fuel n=Nat.log p n := by
  induction fuel generalizing n with
  | zero => simp only [fastLog];omega
  | succ fuel ih =>
    rw [fastLog]
    split_ifs with hc
    · have he := Nat.log_of_one_lt_of_le hc.2 hc.1
      have hh : Nat.log p (n/p)≤fuel := by omega
      rw [ih hh]
      exact he.symm
    · have hz : Nat.log p n=0 := Nat.log_eq_zero_iff.mpr (by omega)
      exact hz.symm

theorem log_le_24 {p n : ℕ} (hp : 2≤p) (hn : n≤16777216) : Nat.log p n≤24 := by
  by_cases hz : n=0
  · simp [hz]
  have hh : n<p^25 := by
    have hpw := Nat.pow_le_pow_left hp 25
    norm_num at hpw
    omega
  have h := Nat.log_lt_of_lt_pow hz hh
  omega

def upperFast (rows : List (ℕ×ℕ)) (b : ℕ) : ℕ :=
  (rows.map (fun r=>(fastLog r.1 24 b-1)*r.2)).sum

theorem upperFast_eq {rows : List (ℕ×ℕ)} (hv : LogRowsValid rows) {b : ℕ}
    (hb : b≤16777216) : upperFast rows b=upperAt rows b := by
  unfold upperFast upperAt
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [fastLog_eq (log_le_24 (log_rows_sound hv r hr).1 hb)]

end JacobsthalFormal.V8Transfer.PrimeGap
