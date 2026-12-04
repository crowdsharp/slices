import Goldbach.Cutoff20kWeights

/-! Certified ratio rows at the exact log(20000) cutoff. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
open FixedPoint PrimeTable RankinSeries.CoefficientData

def deletionRows : List (ℕ × Interval) := ratioRows.filter (fun t => decide (29 ≤ t.1))

theorem deletionRows_eq : deletionRows = squarePrimes.map (fun p => (p,RankinSeries.Evaluation.primeRatio p)) := by
  rw [deletionRows,ratioRows_eq,List.filter_map]
  rfl

theorem deletionRows_keys : deletionRows.map Prod.fst = squarePrimes := by
  simp [deletionRows_eq,List.map_map,Function.comp_def]

theorem deletionRows_sound {row : ℕ × Interval} (hr : row ∈ deletionRows) :
    0 < row.1 ∧ Contains scale row.2 (RankinSeries.Cutoff.ratio 20000 row.1) := by
  have hkey : row.1 ∈ squarePrimes := by
    rw [← deletionRows_keys]
    exact List.mem_map.mpr ⟨row,hr,rfl⟩
  refine ⟨(mem_squarePrimes.mp hkey).2.2.pos,?_⟩
  exact ratioRows_sound (List.mem_filter.mp hr).1

theorem deletionRows_sum (f : ℕ → ℝ) :
    (deletionRows.map (fun row => f row.1)).sum = ∑ p ∈ deletionSet, f p := by
  have h : deletionRows.map (fun row => f row.1) = squarePrimes.map f := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (fun xs : List ℕ => xs.map f) deletionRows_keys
  rw [h]
  exact (List.sum_toFinset f squarePrimes_nodup).symm

def blockWeightTicks (b : ℕ) : ℤ :=
  ([9486608494558479, 10414323457639259, 7067641037103773, 6537862478581702, 6516695975548420, 5071158023883118, 5550408930503900, 4647118438492139, 4787951246285005, 4304859156121532, 4759166812869120, 3462738863046102, 4197867504266690, 3001259130803303, 4496317865134128, 3094740642533505, 3783569833691535, 2950697877449505, 2882997938247172, 3052708313206801, 3217830302937611, 2256843997242460, 3307890516622935, 3237764239093018, 2122128330141740, 2287466668851754, 3055495690201834, 2805895819875417, 2362081558670276, 2127361289898175, 2280078279569542, 1864975029076861, 2020824654347837, 2709136581809095, 1950241950867330, 2444260623389491, 2233203543674288, 2028551205016407, 1830349165405689, 1805903789770639, 2420592580703439, 1430747275819634, 2502809880857530, 1384468938567129, 1668808933496001, 1794645565335668, 1767583825709933, 1740457437576188, 1145298260028113, 2114526243321655, 1668533143029202, 1507113004701324, 1350014113070780, 1331015758938985, 1708175846675406, 1684723245360002, 1529825296031964, 1259536807540866, 1986706281021474, 857545346551524, 1448369786967126, 1310274528972540, 1526830759066257, 1737876979365689, 913179678325995, 1238156438391252, 1110822451778947, 1316593577551269, 1298349594600821, 1386226301571181, 949061547483039, 1039275122730501, 1128636881866237, 910910561305481, 1095360731179982, 1475085260308358, 1163662853078358, 957780308619347, 943797253223789, 933081690944597, 1010115140561215, 906866246787476, 1251009688144096, 793245715475408, 696927707248404, 1029778036383113, 1099118965602713, 919124467594989, 1071077939429641, 730399167935416, 882321652361129, 947326385858231, 856699139609147, 844450160207734, 1135788262881405, 523123597899569, 957053872673478, 797509520566544, 858815242832106, 635779679361057, 763343462589079, 821647219978114, 674616703414444, 799199369218760, 654647402303583, 516809584276840, 764206616176466, 689690851352833, 616431224157536, 608027271794375, 598209805109900, 648834823573160, 580058467048723, 571807836437697, 618538193970088, 498480655281610, 435915710503802, 483453954438180, 635181810523563, 676493655395815, 460623070871909, 554678625040354, 593950045354250, 437992932482150, 622232831343193, 565020623234219, 555545259127739, 454512208141152, 401977616258152, 527179523481498, 475093537253529, 508094215124187, 374029649036059, 408157950126250, 440361194283249, 314081771484900, 461840983110487, 454075463581648, 333715282669837, 400976030869208, 356466803385643, 279099242501029, 239631957949478, 302000286211820, 394869304777283, 385491794152479, 314258087360334, 430317950985736, 360246172428437, 235099788765627, 258085660328443, 336541956493523, 327682238180920, 320689282613574, 286606603168203, 203157507817877, 322290679467094, 288875716954105, 211380187861821, 229151627951828, 265936486775759, 194164487667615, 168091359046443, 183338458279041, 236787304750673, 133840520911993, 240540303731096, 125470911570406, 155693913953624, 200696938006407, 177365002297495, 139575096835509, 134550485995766, 171777592025426, 178548627406832, 131286061776882, 100926815475462, 120477017118992, 91893164568255, 153123954736872, 103162125202732, 107737337663672, 101878134519610, 96083411683066, 89879704311494, 76215051987782, 42037748816411, 71615806743250, 29797191898237, 44000946997123, 54155478790401, 30512861250256, 42952554196851, 29907076908860, 45312111445175, 25210721174913, 12033260016510, 12763527882607, 7714630050038, 2518089984193] : List ℤ).getD b 0

def blockReciprocalTicks (b : ℕ) : ℤ :=
  ([184350940223617, 73253253677275, 28250853401542, 18795149572116, 14556283447563, 9184169811139, 8628669481878, 6227266070530, 5653685292037, 4526649762283, 4530090802443, 3018261639544, 3356674747298, 2238759319565, 3087006672843, 1990241597923, 2300993011183, 1684889854319, 1556784665685, 1562294993051, 1567465040534, 1054828864906, 1469222652992, 1372952021809, 867982263685, 896970719013, 1148734028597, 1021203142081, 829713288730, 722198570980, 748483283409, 591305891246, 623276181439, 810286925732, 564465943263, 688742935506, 612041670111, 541078797807, 475551432110, 458981981537, 598405145483, 345371461601, 589130227405, 317609805451, 374889012863, 394645662671, 380101140447, 365991074821, 236404484771, 427081224762, 330644168268, 292700222242, 257020863089, 248684596331, 313806595358, 304020853561, 270357138221, 219243282923, 339759250867, 144259506095, 239323119433, 213141517472, 244300323953, 273723184315, 141411872963, 188744712275, 166875596552, 195132263396, 189550414943, 199271652612, 134840799478, 145448017331, 155895602509, 124099880222, 146833711175, 195323267127, 152015452547, 123648565146, 120166938091, 117548821223, 125403214995, 111318838122, 151555067449, 94944903160, 82575048053, 120452426816, 126959334853, 105130820152, 121105217735, 81580696067, 97632387509, 103518382876, 92635705822, 90309482350, 120211277232, 54828100103, 99209665760, 81759747682, 87235164487, 63990479663, 75886993471, 80938526952, 65793945663, 77282508419, 62596148051, 48996037025, 71794907261, 64165672190, 56752716001, 55515501835, 54090483824, 58184306803, 51514693939, 50369037180, 53974994490, 43136651972, 37388678129, 41150159025, 53645838371, 56631171649, 38233975803, 45698139219, 48485071329, 35461454669, 49979885287, 45035403824, 43935326297, 35645915562, 31281065867, 40727244790, 36435088302, 38639410205, 28224571483, 30574229849, 32731585322, 23167451654, 33806616215, 33025825978, 24089668917, 28766026757, 25369521681, 19714468534, 16817379891, 21052664353, 27350010332, 26494607501, 21449857151, 29171914216, 24249036119, 15726110532, 17142602668, 22214680493, 21472146750, 20893042506, 18549277412, 13062634821, 20599294408, 18332614049, 13337081118, 14376705202, 16560446662, 12020964333, 10348786897, 11216175082, 14394760129, 8087172888, 14446048274, 7492251368, 9239619167, 11842788613, 10403897901, 8137471898, 7801357786, 9897215562, 10228445294, 7475929982, 5718022314, 6787374791, 5148328966, 8532319402, 5713053448, 5935710771, 5583357937, 5238448144, 4872883628, 4109671234, 2252970874, 3819450444, 1580515723, 2323293408, 2843218537, 1592991998, 2232418246, 1545534720, 2330192964, 1289601364, 612126155, 646376729, 388799190, 126288036] : List ℤ).getD b 0

set_option maxRecDepth 30000 in
private theorem tick_chunk_00 : ∀ j : Fin 10,
    (((ratioBlock (10*0+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*0+j.val) ∧
    (((ratioBlock (10*0+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*0+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_01 : ∀ j : Fin 10,
    (((ratioBlock (10*1+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*1+j.val) ∧
    (((ratioBlock (10*1+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*1+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_02 : ∀ j : Fin 10,
    (((ratioBlock (10*2+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*2+j.val) ∧
    (((ratioBlock (10*2+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*2+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_03 : ∀ j : Fin 10,
    (((ratioBlock (10*3+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*3+j.val) ∧
    (((ratioBlock (10*3+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*3+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_04 : ∀ j : Fin 10,
    (((ratioBlock (10*4+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*4+j.val) ∧
    (((ratioBlock (10*4+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*4+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_05 : ∀ j : Fin 10,
    (((ratioBlock (10*5+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*5+j.val) ∧
    (((ratioBlock (10*5+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*5+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_06 : ∀ j : Fin 10,
    (((ratioBlock (10*6+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*6+j.val) ∧
    (((ratioBlock (10*6+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*6+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_07 : ∀ j : Fin 10,
    (((ratioBlock (10*7+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*7+j.val) ∧
    (((ratioBlock (10*7+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*7+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_08 : ∀ j : Fin 10,
    (((ratioBlock (10*8+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*8+j.val) ∧
    (((ratioBlock (10*8+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*8+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_09 : ∀ j : Fin 10,
    (((ratioBlock (10*9+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*9+j.val) ∧
    (((ratioBlock (10*9+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*9+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_10 : ∀ j : Fin 10,
    (((ratioBlock (10*10+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*10+j.val) ∧
    (((ratioBlock (10*10+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*10+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_11 : ∀ j : Fin 10,
    (((ratioBlock (10*11+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*11+j.val) ∧
    (((ratioBlock (10*11+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*11+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_12 : ∀ j : Fin 10,
    (((ratioBlock (10*12+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*12+j.val) ∧
    (((ratioBlock (10*12+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*12+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_13 : ∀ j : Fin 10,
    (((ratioBlock (10*13+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*13+j.val) ∧
    (((ratioBlock (10*13+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*13+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_14 : ∀ j : Fin 10,
    (((ratioBlock (10*14+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*14+j.val) ∧
    (((ratioBlock (10*14+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*14+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_15 : ∀ j : Fin 10,
    (((ratioBlock (10*15+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*15+j.val) ∧
    (((ratioBlock (10*15+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*15+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_16 : ∀ j : Fin 10,
    (((ratioBlock (10*16+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*16+j.val) ∧
    (((ratioBlock (10*16+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*16+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_17 : ∀ j : Fin 10,
    (((ratioBlock (10*17+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*17+j.val) ∧
    (((ratioBlock (10*17+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*17+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_18 : ∀ j : Fin 10,
    (((ratioBlock (10*18+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*18+j.val) ∧
    (((ratioBlock (10*18+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*18+j.val) := by decide +kernel

set_option maxRecDepth 30000 in
private theorem tick_chunk_19 : ∀ j : Fin 10,
    (((ratioBlock (10*19+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*19+j.val) ∧
    (((ratioBlock (10*19+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*19+j.val) := by decide +kernel

private theorem tick_chunk_certificate (c : ℕ) (hc : c < 20) : ∀ j : Fin 10,
    (((ratioBlock (10*c+j.val)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (10*c+j.val) ∧
    (((ratioBlock (10*c+j.val)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (10*c+j.val) := by
  interval_cases c
  · exact tick_chunk_00
  · exact tick_chunk_01
  · exact tick_chunk_02
  · exact tick_chunk_03
  · exact tick_chunk_04
  · exact tick_chunk_05
  · exact tick_chunk_06
  · exact tick_chunk_07
  · exact tick_chunk_08
  · exact tick_chunk_09
  · exact tick_chunk_10
  · exact tick_chunk_11
  · exact tick_chunk_12
  · exact tick_chunk_13
  · exact tick_chunk_14
  · exact tick_chunk_15
  · exact tick_chunk_16
  · exact tick_chunk_17
  · exact tick_chunk_18
  · exact tick_chunk_19

private theorem tick_block_certificate (b : ℕ) (hb : b < 200) :
    (((ratioBlock (b)).filter (fun t => decide (29 ≤ t.1))).map (fun row => weightTicks scale row.2.lo)).sum = blockWeightTicks (b) ∧
    (((ratioBlock (b)).filter (fun t => decide (29 ≤ t.1))).map (reciprocalTicks scale)).sum = blockReciprocalTicks (b) := by
  have h := tick_chunk_certificate (b/10) (by omega) ⟨b%10,Nat.mod_lt _ (by decide)⟩
  have he : 10*(b/10)+b%10 = b := by omega
  simpa only [he] using h

private theorem filtered_ratio_prefix_sum (f : ℕ × Interval → ℤ) (n : ℕ) :
    (((ratioPrefix n).filter (fun t => decide (29 ≤ t.1))).map f).sum =
      ∑ b ∈ Finset.range n, (((ratioBlock b).filter (fun t => decide (29 ≤ t.1))).map f).sum := by
  induction n with
  | zero => simp [ratioPrefix]
  | succ n ih => simp only [ratioPrefix,List.filter_append,List.map_append,List.sum_append,Finset.sum_range_succ,ih]

theorem weight_sum_ticks : (deletionRows.map (fun row => weightTicks scale row.2.lo)).sum =
    255109214491735562 := by
  rw [deletionRows,ratioRows,filtered_ratio_prefix_sum]
  have h := Finset.sum_congr rfl (fun b hb => (tick_block_certificate b (Finset.mem_range.mp hb)).1)
  rw [h]
  decide +kernel

theorem reciprocal_sum_ticks : (deletionRows.map (reciprocalTicks scale)).sum =
    410590125930375 := by
  rw [deletionRows,ratioRows,filtered_ratio_prefix_sum]
  have h := Finset.sum_congr rfl (fun b hb => (tick_block_certificate b (Finset.mem_range.mp hb)).2)
  rw [h]
  decide +kernel

theorem richert_weight_sum :
    (∑ p ∈ deletionSet, richertWeight (Real.log 20000) p) ≤ (255109214491735562/1000000000000000 : ℝ) := by
  rw [← deletionRows_sum]
  have h := tick_sum_upper deletionRows (fun row => richertWeight (Real.log 20000) row.1)
    (fun row => weightTicks scale row.2.lo) (fun row hr => row_weight_upper (by norm_num [scale]) (deletionRows_sound hr).2)
  rw [weight_sum_ticks] at h
  exact h

theorem richert_reciprocal_sum :
    (∑ p ∈ deletionSet, richertWeight (Real.log 20000) p/(p : ℝ)) ≤ (410590125930375/1000000000000000 : ℝ) := by
  rw [← deletionRows_sum]
  have h := tick_sum_upper deletionRows (fun row => richertWeight (Real.log 20000) row.1/(row.1 : ℝ))
    (reciprocalTicks scale) (fun row hr => row_reciprocal_upper (by norm_num [scale])
      (deletionRows_sound hr).1 (deletionRows_sound hr).2)
  rw [reciprocal_sum_ticks] at h
  exact h

end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
