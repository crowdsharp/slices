import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Bellman's Unit-Width Forest Strip Escape Path Length Upper Bound (min_γ Len(γ) ≤ C) (`bellman-unit-strip-escape-length-cap`):
    Constructive upper bound C on the minimum length of a planar polygonal curve of minimum directional width >= 1. -/
def BellmanUnitStripEscapeLengthCapBound (C : ℝ) : Prop :=
  ∃ (m : ℕ) (w : Fin (m + 1) → Fin 2 → ℝ),
    (∀ θ : ℝ, ∃ i j : Fin (m + 1),
      1 ≤ (Real.cos θ * (w i 0 - w j 0) + Real.sin θ * (w i 1 - w j 1))) ∧
    (∑ k : Fin m,
      Real.sqrt (((w k.succ 0 - w k.castSucc 0) ^ 2) + ((w k.succ 1 - w k.castSucc 1) ^ 2))) ≤ C

end SharpBounds

namespace SharpBounds
private def pointsRow0 : Array (ℚ × ℚ) := #[((-1043589991/2000000000),0), ((-544931677/1250000000),(57527867/200000000)), ((-4349534563/10000000000),(2909215329/10000000000)), ((-4339507501/10000000000),(2941989211/10000000000)), ((-4329373423/10000000000),(371838959/1250000000)), ((-107978317/250000000),(601476441/2000000000)), ((-4308785623/10000000000),(1520000151/5000000000)), ((-2149166303/5000000000),(1536282731/5000000000))]
private def pointsRow1 : Array (ℚ × ℚ) := #[((-4287773987/10000000000),(3105077183/10000000000)), ((-267319383/625000000),(313753497/1000000000)), ((-4266341391/10000000000),(396242291/1250000000)), ((-265966759/625000000),(1601143383/5000000000)), ((-4244490757/10000000000),(3234579797/10000000000)), ((-2116704801/5000000000),(653363387/2000000000)), ((-2111112527/5000000000),(3298997699/10000000000)), ((-1052734373/2500000000),(3331121611/10000000000))]
private def pointsRow2 : Array (ℚ × ℚ) := #[((-2099773649/5000000000),(672637639/2000000000)), ((-837610971/2000000000),(1697598489/5000000000)), ((-4176460549/10000000000),(856786873/2500000000)), ((-4164764771/10000000000),(345903927/1000000000)), ((-519120989/1250000000),(3490871851/10000000000)), ((-129408449/312500000),(1761322387/5000000000)), ((-2064536267/5000000000),(222147349/625000000)), ((-1029243703/2500000000),(3586009827/10000000000))]
private def pointsRow3 : Array (ℚ × ℚ) := #[((-1026194401/2500000000),(1808800527/5000000000)), ((-818496263/2000000000),(1824565409/5000000000)), ((-255005397/625000000),(3680598677/10000000000)), ((-2033796563/5000000000),(3712004191/10000000000)), ((-101375141/250000000),(3743337983/10000000000)), ((-2021160403/5000000000),(943652151/2500000000)), ((-4029535329/10000000000),(3805824513/10000000000)), ((-1004163313/2500000000),(119905511/312500000))]
private def pointsRow4 : Array (ℚ × ℚ) := #[((-2001837499/5000000000),(1934031849/5000000000)), ((-3990600989/10000000000),(3899086131/10000000000)), ((-1988715827/5000000000),(982510809/2500000000)), ((-3964167419/10000000000),(3960934599/10000000000)), ((-3950808717/10000000000),(997939953/2500000000)), ((-3937355979/10000000000),(402251847/1000000000)), ((-3923809641/10000000000),(405321017/1000000000)), ((-195508507/500000000),(255239657/625000000))]
private def pointsRow5 : Array (ℚ × ℚ) := #[((-1948218957/5000000000),(64287361/156250000)), ((-1941306703/5000000000),(4144879551/10000000000)), ((-3868697057/10000000000),(1043824867/2500000000)), ((-1927344657/5000000000),(1051412617/2500000000)), ((-1920295311/5000000000),(4235932171/10000000000)), ((-478300179/1250000000),(4266144199/10000000000)), ((-238257637/625000000),(4296286179/10000000000)), ((-3797753357/10000000000),(4326357739/10000000000))]
private def pointsRow6 : Array (ℚ × ℚ) := #[((-3783295379/10000000000),(2178179257/5000000000)), ((-942187179/2500000000),(4386288141/10000000000)), ((-117316057/312500000),(2208073129/5000000000)), ((-3739391163/10000000000),(4445932511/10000000000)), ((-1862290597/5000000000),(1118911637/2500000000)), ((-3709684379/10000000000),(2252644009/5000000000)), ((-3694701183/10000000000),(2267428289/5000000000)), ((-459954009/1250000000),(912870377/2000000000))]
private def pointsRow7 : Array (ℚ × ℚ) := #[((-458059689/1250000000),(2296886801/5000000000)), ((-3649237973/10000000000),(2311560697/5000000000)), ((-908478481/2500000000),(1163098733/2500000000)), ((-3618505837/10000000000),(4681593887/10000000000)), ((-720602837/2000000000),(294419871/625000000)), ((-896860971/2500000000),(4739758477/10000000000)), ((-714358209/2000000000),(596090441/1250000000)), ((-889012899/2500000000),(4797621001/10000000000))]
private def pointsRow8 : Array (ℚ × ℚ) := #[((-1770115243/5000000000),(603305289/1250000000)), ((-704865639/2000000000),(971037431/2000000000)), ((-877086301/2500000000),(488385523/1000000000)), ((-1746140997/5000000000),(4912446239/10000000000)), ((-3476139047/10000000000),(308809993/625000000)), ((-216244803/625000000),(2484697943/5000000000)), ((-1721807941/5000000000),(4997753947/10000000000)), ((-1713618317/5000000000),(1256508447/2500000000))]
private def pointsRow9 : Array (ℚ × ℚ) := #[((-3410779591/10000000000),(631779391/1250000000)), ((-1697122621/5000000000),(2541178847/5000000000)), ((-135105363/400000000),(1277600303/2500000000)), ((-168047329/500000000),(1027673083/2000000000)), ((-3344183247/10000000000),(5166250037/10000000000)), ((-415918071/1250000000),(2597027409/5000000000)), ((-1655215517/5000000000),(5221779501/10000000000)), ((-164672157/500000000),(5249423831/10000000000))]
private def pointsRow10 : Array (ℚ × ℚ) := #[((-3276381377/10000000000),(5276987559/10000000000)), ((-1629623121/5000000000),(5304470439/10000000000)), ((-3242038229/10000000000),(5331872227/10000000000)), ((-403094729/1250000000),(1071838537/2000000000)), ((-64148111/200000000),(2693215789/5000000000)), ((-3189981879/10000000000),(5413588673/10000000000)), ((-634497463/2000000000),(5440663743/10000000000)), ((-3154922357/10000000000),(5467656563/10000000000))]
private def pointsRow11 : Array (ℚ × ℚ) := #[((-196080469/625000000),(5494566913/10000000000)), ((-1559791627/5000000000),(2760697287/5000000000)), ((-1550905053/5000000000),(1109627867/2000000000)), ((-3083968561/10000000000),(696850123/1250000000)), ((-1533029559/5000000000),(1400344829/2500000000)), ((-3048082277/10000000000),(5627874127/10000000000)), ((-3030038539/10000000000),(5654285219/10000000000)), ((-3011933569/10000000000),(568060489/1000000000))]
private def pointsRow12 : Array (ℚ × ℚ) := #[((-93555011/312500000),(1141368801/2000000000)), (0,1), ((93555011/312500000),(1141368801/2000000000)), ((3011933569/10000000000),(568060489/1000000000)), ((3030038539/10000000000),(5654285219/10000000000)), ((3048082277/10000000000),(5627874127/10000000000)), ((1533029559/5000000000),(1400344829/2500000000)), ((3083968561/10000000000),(696850123/1250000000))]
private def pointsRow13 : Array (ℚ × ℚ) := #[((1550905053/5000000000),(1109627867/2000000000)), ((1559791627/5000000000),(2760697287/5000000000)), ((196080469/625000000),(5494566913/10000000000)), ((3154922357/10000000000),(5467656563/10000000000)), ((634497463/2000000000),(5440663743/10000000000)), ((3189981879/10000000000),(5413588673/10000000000)), ((64148111/200000000),(2693215789/5000000000)), ((403094729/1250000000),(1071838537/2000000000))]
private def pointsRow14 : Array (ℚ × ℚ) := #[((3242038229/10000000000),(5331872227/10000000000)), ((1629623121/5000000000),(5304470439/10000000000)), ((3276381377/10000000000),(5276987559/10000000000)), ((164672157/500000000),(5249423831/10000000000)), ((1655215517/5000000000),(5221779501/10000000000)), ((415918071/1250000000),(2597027409/5000000000)), ((3344183247/10000000000),(5166250037/10000000000)), ((168047329/500000000),(1027673083/2000000000))]
private def pointsRow15 : Array (ℚ × ℚ) := #[((135105363/400000000),(1277600303/2500000000)), ((1697122621/5000000000),(2541178847/5000000000)), ((3410779591/10000000000),(631779391/1250000000)), ((1713618317/5000000000),(1256508447/2500000000)), ((1721807941/5000000000),(4997753947/10000000000)), ((216244803/625000000),(2484697943/5000000000)), ((3476139047/10000000000),(308809993/625000000)), ((1746140997/5000000000),(4912446239/10000000000))]
private def pointsRow16 : Array (ℚ × ℚ) := #[((877086301/2500000000),(488385523/1000000000)), ((704865639/2000000000),(971037431/2000000000)), ((1770115243/5000000000),(603305289/1250000000)), ((889012899/2500000000),(4797621001/10000000000)), ((714358209/2000000000),(596090441/1250000000)), ((896860971/2500000000),(4739758477/10000000000)), ((720602837/2000000000),(294419871/625000000)), ((3618505837/10000000000),(4681593887/10000000000))]
private def pointsRow17 : Array (ℚ × ℚ) := #[((908478481/2500000000),(1163098733/2500000000)), ((3649237973/10000000000),(2311560697/5000000000)), ((458059689/1250000000),(2296886801/5000000000)), ((459954009/1250000000),(912870377/2000000000)), ((3694701183/10000000000),(2267428289/5000000000)), ((3709684379/10000000000),(2252644009/5000000000)), ((1862290597/5000000000),(1118911637/2500000000)), ((3739391163/10000000000),(4445932511/10000000000))]
private def pointsRow18 : Array (ℚ × ℚ) := #[((117316057/312500000),(2208073129/5000000000)), ((942187179/2500000000),(4386288141/10000000000)), ((3783295379/10000000000),(2178179257/5000000000)), ((3797753357/10000000000),(4326357739/10000000000)), ((238257637/625000000),(4296286179/10000000000)), ((478300179/1250000000),(4266144199/10000000000)), ((1920295311/5000000000),(4235932171/10000000000)), ((1927344657/5000000000),(1051412617/2500000000))]
private def pointsRow19 : Array (ℚ × ℚ) := #[((3868697057/10000000000),(1043824867/2500000000)), ((1941306703/5000000000),(4144879551/10000000000)), ((1948218957/5000000000),(64287361/156250000)), ((195508507/500000000),(255239657/625000000)), ((3923809641/10000000000),(405321017/1000000000)), ((3937355979/10000000000),(402251847/1000000000)), ((3950808717/10000000000),(997939953/2500000000)), ((3964167419/10000000000),(3960934599/10000000000))]
private def pointsRow20 : Array (ℚ × ℚ) := #[((1988715827/5000000000),(982510809/2500000000)), ((3990600989/10000000000),(3899086131/10000000000)), ((2001837499/5000000000),(1934031849/5000000000)), ((1004163313/2500000000),(119905511/312500000)), ((4029535329/10000000000),(3805824513/10000000000)), ((2021160403/5000000000),(943652151/2500000000)), ((101375141/250000000),(3743337983/10000000000)), ((2033796563/5000000000),(3712004191/10000000000))]
private def pointsRow21 : Array (ℚ × ℚ) := #[((255005397/625000000),(3680598677/10000000000)), ((818496263/2000000000),(1824565409/5000000000)), ((1026194401/2500000000),(1808800527/5000000000)), ((1029243703/2500000000),(3586009827/10000000000)), ((2064536267/5000000000),(222147349/625000000)), ((129408449/312500000),(1761322387/5000000000)), ((519120989/1250000000),(3490871851/10000000000)), ((4164764771/10000000000),(345903927/1000000000))]
private def pointsRow22 : Array (ℚ × ℚ) := #[((4176460549/10000000000),(856786873/2500000000)), ((837610971/2000000000),(1697598489/5000000000)), ((2099773649/5000000000),(672637639/2000000000)), ((1052734373/2500000000),(3331121611/10000000000)), ((2111112527/5000000000),(3298997699/10000000000)), ((2116704801/5000000000),(653363387/2000000000)), ((4244490757/10000000000),(3234579797/10000000000)), ((265966759/625000000),(1601143383/5000000000))]
private def pointsRow23 : Array (ℚ × ℚ) := #[((4266341391/10000000000),(396242291/1250000000)), ((267319383/625000000),(313753497/1000000000)), ((4287773987/10000000000),(3105077183/10000000000)), ((2149166303/5000000000),(1536282731/5000000000)), ((4308785623/10000000000),(1520000151/5000000000)), ((107978317/250000000),(601476441/2000000000)), ((4329373423/10000000000),(371838959/1250000000)), ((4339507501/10000000000),(2941989211/10000000000))]
private def pointsRow24 : Array (ℚ × ℚ) := #[((4349534563/10000000000),(2909215329/10000000000)), ((544931677/1250000000),(57527867/200000000)), ((1043589991/2000000000),0)]
private def points : Array (Array (ℚ × ℚ)) := #[pointsRow0, pointsRow1, pointsRow2, pointsRow3, pointsRow4, pointsRow5, pointsRow6, pointsRow7, pointsRow8, pointsRow9, pointsRow10, pointsRow11, pointsRow12, pointsRow13, pointsRow14, pointsRow15, pointsRow16, pointsRow17, pointsRow18, pointsRow19, pointsRow20, pointsRow21, pointsRow22, pointsRow23, pointsRow24]
private def p (i : ℕ) : (ℚ × ℚ) := ((points[i/8]?.getD #[])[i%8]?).getD (0,0)
private def raysRow0 : Array (ℚ × ℚ) := #[(1,0), ((97866989406711/102133010593289),(29209660000000/102133010593289)), ((24453879/25546121),(7390000/25546121)), ((3818883591/3993616409),(1168375000/3993616409)), ((15267298431/15982701569),(4728250000/15982701569)), ((953685411/999439589),(298937500/999439589)), ((15250538799/15999461201),(4837750000/15999461201)), ((152420151/160079849),(48925000/160079849))]
private def raysRow1 : Array (ℚ × ℚ) := #[((15233395479/16016604521),(4947250000/16016604521)), ((118942812/125197813),(39078125/125197813)), ((15215868471/16034131529),(5056750000/16034131529)), ((3801740271/4010759729),(1277875000/4010759729)), ((607918311/642081689),(206650000/642081689)), ((949303659/1003821341),(326312500/1003821341)), ((15179663391/16070336609),(5275750000/16070336609)), ((3792593079/4019906921),(1332625000/4019906921))]
private def raysRow2 : Array (ℚ × ℚ) := #[((15160985319/16089014681),(5385250000/16089014681)), ((9469689/10061561),(3400000/10061561)), ((15141923559/16108076441),(5494750000/16108076441)), ((3783062199/4029437801),(1387375000/4029437801)), ((15122478111/16127521889),(5604250000/16127521889)), ((944538219/1008586781),(353687500/1008586781)), ((604105959/645894041),(228550000/645894041)), ((3773147631/4039352369),(1442125000/4039352369))]
private def raysRow3 : Array (ℚ × ℚ) := #[((15082436151/16167563849),(5823250000/16167563849)), ((117751452/126389173),(45921875/126389173)), ((15061839639/16188160361),(5932750000/16188160361)), ((6020559/6479441),(2395000/6479441)), ((15040859439/16209140561),(6042250000/16209140561)), ((961934819391/1038065180609),(390206000000/1038065180609)), ((38449924359/41550075641),(15748400000/41550075641)), ((960555259551/1039444740449),(397214000000/1039444740449))]
private def raysRow4 : Array (ℚ × ℚ) := #[((959856271119/1040143728881),(400718000000/1040143728881)), ((959151143679/1040848856321),(404222000000/1040848856321)), ((958439877231/1041560122769),(407726000000/1041560122769)), ((38308898871/41691101129),(16449200000/41691101129)), ((956998927311/1043001072689),(414734000000/1043001072689)), ((956269243839/1043730756161),(418238000000/1043730756161)), ((955533421359/1044466578641),(421742000000/1044466578641)), ((954791459871/1045208540129),(425246000000/1045208540129))]
private def raysRow5 : Array (ℚ × ℚ) := #[((2442351/2677649),(1097600/2677649)), ((953289119871/1046710880129),(432254000000/1046710880129)), ((952528741359/1047471258641),(435758000000/1047471258641)), ((951762223839/1048237776161),(439262000000/1048237776161)), ((950989567311/1049010432689),(442766000000/1049010432689)), ((38008430871/41991569129),(17850800000/41991569129)), ((949425837231/1050574162769),(449774000000/1050574162769)), ((948634763679/1051365236321),(453278000000/1051365236321))]
private def raysRow6 : Array (ℚ × ℚ) := #[((947837551119/1052162448881),(456782000000/1052162448881)), ((947034199551/1052965800449),(460286000000/1052965800449)), ((37848988359/42151011641),(18551600000/42151011641)), ((945409079391/1054590920609),(467294000000/1054590920609)), ((944587310799/1055412689201),(470798000000/1055412689201)), ((943759403199/1056240596801),(474302000000/1056240596801)), ((942925356591/1057074643409),(477806000000/1057074643409)), ((37683406839/42316593161),(19252400000/42316593161))]
private def raysRow7 : Array (ℚ × ℚ) := #[((941238846351/1058761153649),(484814000000/1058761153649)), ((940386382719/1059613617281),(488318000000/1059613617281)), ((939527780079/1060472219921),(491822000000/1060472219921)), ((938663038431/1061336961569),(495326000000/1061336961569)), ((37511686311/42488313689),(19953200000/42488313689)), ((936915138111/1063084861889),(502334000000/1063084861889)), ((234008121319/265991878681),(126459000000/265991878681)), ((9351431911/10648568089),(5093400000/10648568089))]
private def raysRow8 : Array (ℚ × ℚ) := #[((233561939479/266438060521),(128211000000/266438060521)), ((233336546431/266663453569),(129087000000/266663453569)), ((233109618631/266890381369),(129963000000/266890381369)), ((232881156079/267118843921),(130839000000/267118843921)), ((9306046351/10693953649),(5268600000/10693953649)), ((232419626719/267580373281),(132591000000/267580373281)), ((232186559911/267813440089),(133467000000/267813440089)), ((231951958351/268048041649),(134343000000/268048041649))]
private def raysRow9 : Array (ℚ × ℚ) := #[((231715822039/268284177961),(135219000000/268284177961)), ((9259126039/10740873961),(5443800000/10740873961)), ((231238945159/268761054841),(136971000000/268761054841)), ((230998204591/269001795409),(137847000000/269001795409)), ((230755929271/269244070729),(138723000000/269244070729)), ((230512119199/269487880801),(139599000000/269487880801)), ((368426839/431573161),(224760000/431573161)), ((230019894799/269980105201),(141351000000/269980105201))]
private def raysRow10 : Array (ℚ × ℚ) := #[((229771480471/270228519529),(142227000000/270228519529)), ((229521531391/270478468609),(143103000000/270478468609)), ((229270047559/270729952441),(143979000000/270729952441)), ((9160681159/10839318841),(5794200000/10839318841)), ((228762475639/271237524361),(145731000000/271237524361)), ((228506387551/271493612449),(146607000000/271493612449)), ((228248764711/271751235289),(147483000000/271751235289)), ((227989607119/272010392881),(148359000000/272010392881))]
private def raysRow11 : Array (ℚ × ℚ) := #[((9109156591/10890843409),(5969400000/10890843409)), ((227466687679/272533312321),(150111000000/272533312321)), ((227202925831/272797074169),(150987000000/272797074169)), ((226937629231/273062370769),(151863000000/273062370769)), ((226670797879/273329202121),(152739000000/273329202121)), ((9056097271/10943902729),(6144600000/10943902729)), ((226132530919/273867469081),(154491000000/273867469081)), ((225861095311/274138904689),(155367000000/274138904689))]
private def raysRow12 : Array (ℚ × ℚ) := #[((36094124991/43905875009),(24998800000/43905875009)), ((39981801063235667632912649916/48742942314982015458859187605),(27880638609284249275315512563/48742942314982015458859187605)), (0,1)]
private def rays : Array (Array (ℚ × ℚ)) := #[raysRow0, raysRow1, raysRow2, raysRow3, raysRow4, raysRow5, raysRow6, raysRow7, raysRow8, raysRow9, raysRow10, raysRow11, raysRow12]
private def ray (i : ℕ) : (ℚ × ℚ) := ((rays[i/8]?.getD #[])[i%8]?).getD (0,0)
private def ticksRow0 : Array ℕ := #[3001775310, 34287986, 34273450, 34255788, 34237941, 34219905, 34201685, 34183278]
private def ticksRow1 : Array ℕ := #[34164687, 34145912, 34126954, 34107813, 34088489, 34068985, 34049300, 34029434]
private def ticksRow2 : Array ℕ := #[34009388, 33989165, 33968762, 33948183, 33927426, 33906495, 33885386, 33864104]
private def ticksRow3 : Array ℕ := #[33842647, 33821018, 33799217, 33767608, 33745471, 33732795, 33710310, 33687656]
private def ticksRow4 : Array ℕ := #[33664835, 33641845, 33618689, 33595367, 33571882, 33548230, 33524414, 33500438]
private def ticksRow5 : Array ℕ := #[33476297, 33451998, 33427535, 33402914, 33378133, 33353196, 33328099, 33302848]
private def ticksRow6 : Array ℕ := #[33277440, 33251876, 33226159, 33200289, 33174265, 33148091, 33121764, 33095289]
private def ticksRow7 : Array ℕ := #[33068663, 33041891, 33014969, 32987900, 32951287, 32923936, 32905839, 32878192]
private def ticksRow8 : Array ℕ := #[32850402, 32822470, 32794398, 32766186, 32737834, 32709343, 32680716, 32651951]
private def ticksRow9 : Array ℕ := #[32623051, 32594015, 32564846, 32535542, 32506107, 32476541, 32446842, 32417015]
private def ticksRow10 : Array ℕ := #[32387059, 32356973, 32326763, 32296424, 32265960, 32235372, 32204660, 32173825]
private def ticksRow11 : Array ℕ := #[32142867, 32111790, 32080591, 32049273, 32017837, 31986283, 31945501, 31917973]
private def ticksRow12 : Array ℕ := #[5233907665, 5233907665, 31917973, 31945501, 31986283, 32017837, 32049273, 32080591]
private def ticksRow13 : Array ℕ := #[32111790, 32142867, 32173825, 32204660, 32235372, 32265960, 32296424, 32326763]
private def ticksRow14 : Array ℕ := #[32356973, 32387059, 32417015, 32446842, 32476541, 32506107, 32535542, 32564846]
private def ticksRow15 : Array ℕ := #[32594015, 32623051, 32651951, 32680716, 32709343, 32737834, 32766186, 32794398]
private def ticksRow16 : Array ℕ := #[32822470, 32850402, 32878192, 32905839, 32923936, 32951287, 32987900, 33014969]
private def ticksRow17 : Array ℕ := #[33041891, 33068663, 33095289, 33121764, 33148091, 33174265, 33200289, 33226159]
private def ticksRow18 : Array ℕ := #[33251876, 33277440, 33302848, 33328099, 33353196, 33378133, 33402914, 33427535]
private def ticksRow19 : Array ℕ := #[33451998, 33476297, 33500438, 33524414, 33548230, 33571882, 33595367, 33618689]
private def ticksRow20 : Array ℕ := #[33641845, 33664835, 33687656, 33710310, 33732795, 33745471, 33767608, 33799217]
private def ticksRow21 : Array ℕ := #[33821018, 33842647, 33864104, 33885386, 33906495, 33927426, 33948183, 33968762]
private def ticksRow22 : Array ℕ := #[33989165, 34009388, 34029434, 34049300, 34068985, 34088489, 34107813, 34126954]
private def ticksRow23 : Array ℕ := #[34145912, 34164687, 34183278, 34201685, 34219905, 34237941, 34255788, 34273450]
private def ticksRow24 : Array ℕ := #[34287986, 3001775310]
private def ticks : Array (Array ℕ) := #[ticksRow0, ticksRow1, ticksRow2, ticksRow3, ticksRow4, ticksRow5, ticksRow6, ticksRow7, ticksRow8, ticksRow9, ticksRow10, ticksRow11, ticksRow12, ticksRow13, ticksRow14, ticksRow15, ticksRow16, ticksRow17, ticksRow18, ticksRow19, ticksRow20, ticksRow21, ticksRow22, ticksRow23, ticksRow24]
private def len (i : ℕ) : ℕ := ((ticks[i/8]?.getD #[])[i%8]?).getD 0

private def geo (i : ℕ) : Prop :=
  let a := ray i
  let b := ray (i+1)
  let dx := (p (194-i)).1 - (p 0).1
  let dy := (p (194-i)).2 - (p 0).2
  a.1^2+a.2^2=1 ∧ b.1^2+b.2^2=1 ∧ 0<a.1*b.2-a.2*b.1 ∧
    1 ≤ a.1*dx+a.2*dy ∧ 1 ≤ b.1*dx+b.2*dy
private def stepOK (i : ℕ) : Prop :=
  ((p (i+1)).1-(p i).1)^2 + ((p (i+1)).2-(p i).2)^2 ≤ ((len i:ℚ)/10000000000)^2
private def symOK (i : ℕ) : Prop :=
  (p (194-i)).1 = -(p i).1 ∧ (p (194-i)).2 = (p i).2

private instance (i : ℕ) : Decidable (geo i) := by unfold geo; dsimp only; infer_instance
private instance (i : ℕ) : Decidable (stepOK i) := by unfold stepOK; infer_instance
private instance (i : ℕ) : Decidable (symOK i) := by unfold symOK; infer_instance
private theorem geoBlock0 : ∀ b : Fin 8, geo (0+b.val) := by decide +kernel
private theorem geoBlock8 : ∀ b : Fin 8, geo (8+b.val) := by decide +kernel
private theorem geoBlock16 : ∀ b : Fin 8, geo (16+b.val) := by decide +kernel
private theorem geoBlock24 : ∀ b : Fin 8, geo (24+b.val) := by decide +kernel
private theorem geoBlock32 : ∀ b : Fin 8, geo (32+b.val) := by decide +kernel
private theorem geoBlock40 : ∀ b : Fin 8, geo (40+b.val) := by decide +kernel
private theorem geoBlock48 : ∀ b : Fin 8, geo (48+b.val) := by decide +kernel
private theorem geoBlock56 : ∀ b : Fin 8, geo (56+b.val) := by decide +kernel
private theorem geoBlock64 : ∀ b : Fin 8, geo (64+b.val) := by decide +kernel
private theorem geoBlock72 : ∀ b : Fin 8, geo (72+b.val) := by decide +kernel
private theorem geoBlock80 : ∀ b : Fin 8, geo (80+b.val) := by decide +kernel
private theorem geoBlock88 : ∀ b : Fin 8, geo (88+b.val) := by decide +kernel
private theorem geoBlock96 : ∀ b : Fin 2, geo (96+b.val) := by decide +kernel
private theorem geoAll (i : ℕ) (hi : i < 98) : geo i := by
  by_cases h0 : i < 8
  · have h := geoBlock0 ⟨i-0,by omega⟩; simpa only [show 0 + (i-0) = i by omega] using h
  by_cases h8 : i < 16
  · have h := geoBlock8 ⟨i-8,by omega⟩; simpa only [show 8 + (i-8) = i by omega] using h
  by_cases h16 : i < 24
  · have h := geoBlock16 ⟨i-16,by omega⟩; simpa only [show 16 + (i-16) = i by omega] using h
  by_cases h24 : i < 32
  · have h := geoBlock24 ⟨i-24,by omega⟩; simpa only [show 24 + (i-24) = i by omega] using h
  by_cases h32 : i < 40
  · have h := geoBlock32 ⟨i-32,by omega⟩; simpa only [show 32 + (i-32) = i by omega] using h
  by_cases h40 : i < 48
  · have h := geoBlock40 ⟨i-40,by omega⟩; simpa only [show 40 + (i-40) = i by omega] using h
  by_cases h48 : i < 56
  · have h := geoBlock48 ⟨i-48,by omega⟩; simpa only [show 48 + (i-48) = i by omega] using h
  by_cases h56 : i < 64
  · have h := geoBlock56 ⟨i-56,by omega⟩; simpa only [show 56 + (i-56) = i by omega] using h
  by_cases h64 : i < 72
  · have h := geoBlock64 ⟨i-64,by omega⟩; simpa only [show 64 + (i-64) = i by omega] using h
  by_cases h72 : i < 80
  · have h := geoBlock72 ⟨i-72,by omega⟩; simpa only [show 72 + (i-72) = i by omega] using h
  by_cases h80 : i < 88
  · have h := geoBlock80 ⟨i-80,by omega⟩; simpa only [show 80 + (i-80) = i by omega] using h
  by_cases h88 : i < 96
  · have h := geoBlock88 ⟨i-88,by omega⟩; simpa only [show 88 + (i-88) = i by omega] using h
  have h := geoBlock96 ⟨i-96,by omega⟩; simpa only [show 96 + (i-96) = i by omega] using h
private theorem stepOKBlock0 : ∀ b : Fin 8, stepOK (0+b.val) := by decide +kernel
private theorem stepOKBlock8 : ∀ b : Fin 8, stepOK (8+b.val) := by decide +kernel
private theorem stepOKBlock16 : ∀ b : Fin 8, stepOK (16+b.val) := by decide +kernel
private theorem stepOKBlock24 : ∀ b : Fin 8, stepOK (24+b.val) := by decide +kernel
private theorem stepOKBlock32 : ∀ b : Fin 8, stepOK (32+b.val) := by decide +kernel
private theorem stepOKBlock40 : ∀ b : Fin 8, stepOK (40+b.val) := by decide +kernel
private theorem stepOKBlock48 : ∀ b : Fin 8, stepOK (48+b.val) := by decide +kernel
private theorem stepOKBlock56 : ∀ b : Fin 8, stepOK (56+b.val) := by decide +kernel
private theorem stepOKBlock64 : ∀ b : Fin 8, stepOK (64+b.val) := by decide +kernel
private theorem stepOKBlock72 : ∀ b : Fin 8, stepOK (72+b.val) := by decide +kernel
private theorem stepOKBlock80 : ∀ b : Fin 8, stepOK (80+b.val) := by decide +kernel
private theorem stepOKBlock88 : ∀ b : Fin 8, stepOK (88+b.val) := by decide +kernel
private theorem stepOKBlock96 : ∀ b : Fin 8, stepOK (96+b.val) := by decide +kernel
private theorem stepOKBlock104 : ∀ b : Fin 8, stepOK (104+b.val) := by decide +kernel
private theorem stepOKBlock112 : ∀ b : Fin 8, stepOK (112+b.val) := by decide +kernel
private theorem stepOKBlock120 : ∀ b : Fin 8, stepOK (120+b.val) := by decide +kernel
private theorem stepOKBlock128 : ∀ b : Fin 8, stepOK (128+b.val) := by decide +kernel
private theorem stepOKBlock136 : ∀ b : Fin 8, stepOK (136+b.val) := by decide +kernel
private theorem stepOKBlock144 : ∀ b : Fin 8, stepOK (144+b.val) := by decide +kernel
private theorem stepOKBlock152 : ∀ b : Fin 8, stepOK (152+b.val) := by decide +kernel
private theorem stepOKBlock160 : ∀ b : Fin 8, stepOK (160+b.val) := by decide +kernel
private theorem stepOKBlock168 : ∀ b : Fin 8, stepOK (168+b.val) := by decide +kernel
private theorem stepOKBlock176 : ∀ b : Fin 8, stepOK (176+b.val) := by decide +kernel
private theorem stepOKBlock184 : ∀ b : Fin 8, stepOK (184+b.val) := by decide +kernel
private theorem stepOKBlock192 : ∀ b : Fin 2, stepOK (192+b.val) := by decide +kernel
private theorem stepOKAll (i : ℕ) (hi : i < 194) : stepOK i := by
  by_cases h0 : i < 8
  · have h := stepOKBlock0 ⟨i-0,by omega⟩; simpa only [show 0 + (i-0) = i by omega] using h
  by_cases h8 : i < 16
  · have h := stepOKBlock8 ⟨i-8,by omega⟩; simpa only [show 8 + (i-8) = i by omega] using h
  by_cases h16 : i < 24
  · have h := stepOKBlock16 ⟨i-16,by omega⟩; simpa only [show 16 + (i-16) = i by omega] using h
  by_cases h24 : i < 32
  · have h := stepOKBlock24 ⟨i-24,by omega⟩; simpa only [show 24 + (i-24) = i by omega] using h
  by_cases h32 : i < 40
  · have h := stepOKBlock32 ⟨i-32,by omega⟩; simpa only [show 32 + (i-32) = i by omega] using h
  by_cases h40 : i < 48
  · have h := stepOKBlock40 ⟨i-40,by omega⟩; simpa only [show 40 + (i-40) = i by omega] using h
  by_cases h48 : i < 56
  · have h := stepOKBlock48 ⟨i-48,by omega⟩; simpa only [show 48 + (i-48) = i by omega] using h
  by_cases h56 : i < 64
  · have h := stepOKBlock56 ⟨i-56,by omega⟩; simpa only [show 56 + (i-56) = i by omega] using h
  by_cases h64 : i < 72
  · have h := stepOKBlock64 ⟨i-64,by omega⟩; simpa only [show 64 + (i-64) = i by omega] using h
  by_cases h72 : i < 80
  · have h := stepOKBlock72 ⟨i-72,by omega⟩; simpa only [show 72 + (i-72) = i by omega] using h
  by_cases h80 : i < 88
  · have h := stepOKBlock80 ⟨i-80,by omega⟩; simpa only [show 80 + (i-80) = i by omega] using h
  by_cases h88 : i < 96
  · have h := stepOKBlock88 ⟨i-88,by omega⟩; simpa only [show 88 + (i-88) = i by omega] using h
  by_cases h96 : i < 104
  · have h := stepOKBlock96 ⟨i-96,by omega⟩; simpa only [show 96 + (i-96) = i by omega] using h
  by_cases h104 : i < 112
  · have h := stepOKBlock104 ⟨i-104,by omega⟩; simpa only [show 104 + (i-104) = i by omega] using h
  by_cases h112 : i < 120
  · have h := stepOKBlock112 ⟨i-112,by omega⟩; simpa only [show 112 + (i-112) = i by omega] using h
  by_cases h120 : i < 128
  · have h := stepOKBlock120 ⟨i-120,by omega⟩; simpa only [show 120 + (i-120) = i by omega] using h
  by_cases h128 : i < 136
  · have h := stepOKBlock128 ⟨i-128,by omega⟩; simpa only [show 128 + (i-128) = i by omega] using h
  by_cases h136 : i < 144
  · have h := stepOKBlock136 ⟨i-136,by omega⟩; simpa only [show 136 + (i-136) = i by omega] using h
  by_cases h144 : i < 152
  · have h := stepOKBlock144 ⟨i-144,by omega⟩; simpa only [show 144 + (i-144) = i by omega] using h
  by_cases h152 : i < 160
  · have h := stepOKBlock152 ⟨i-152,by omega⟩; simpa only [show 152 + (i-152) = i by omega] using h
  by_cases h160 : i < 168
  · have h := stepOKBlock160 ⟨i-160,by omega⟩; simpa only [show 160 + (i-160) = i by omega] using h
  by_cases h168 : i < 176
  · have h := stepOKBlock168 ⟨i-168,by omega⟩; simpa only [show 168 + (i-168) = i by omega] using h
  by_cases h176 : i < 184
  · have h := stepOKBlock176 ⟨i-176,by omega⟩; simpa only [show 176 + (i-176) = i by omega] using h
  by_cases h184 : i < 192
  · have h := stepOKBlock184 ⟨i-184,by omega⟩; simpa only [show 184 + (i-184) = i by omega] using h
  have h := stepOKBlock192 ⟨i-192,by omega⟩; simpa only [show 192 + (i-192) = i by omega] using h
private theorem symOKBlock0 : ∀ b : Fin 8, symOK (0+b.val) := by decide +kernel
private theorem symOKBlock8 : ∀ b : Fin 8, symOK (8+b.val) := by decide +kernel
private theorem symOKBlock16 : ∀ b : Fin 8, symOK (16+b.val) := by decide +kernel
private theorem symOKBlock24 : ∀ b : Fin 8, symOK (24+b.val) := by decide +kernel
private theorem symOKBlock32 : ∀ b : Fin 8, symOK (32+b.val) := by decide +kernel
private theorem symOKBlock40 : ∀ b : Fin 8, symOK (40+b.val) := by decide +kernel
private theorem symOKBlock48 : ∀ b : Fin 8, symOK (48+b.val) := by decide +kernel
private theorem symOKBlock56 : ∀ b : Fin 8, symOK (56+b.val) := by decide +kernel
private theorem symOKBlock64 : ∀ b : Fin 8, symOK (64+b.val) := by decide +kernel
private theorem symOKBlock72 : ∀ b : Fin 8, symOK (72+b.val) := by decide +kernel
private theorem symOKBlock80 : ∀ b : Fin 8, symOK (80+b.val) := by decide +kernel
private theorem symOKBlock88 : ∀ b : Fin 8, symOK (88+b.val) := by decide +kernel
private theorem symOKBlock96 : ∀ b : Fin 8, symOK (96+b.val) := by decide +kernel
private theorem symOKBlock104 : ∀ b : Fin 8, symOK (104+b.val) := by decide +kernel
private theorem symOKBlock112 : ∀ b : Fin 8, symOK (112+b.val) := by decide +kernel
private theorem symOKBlock120 : ∀ b : Fin 8, symOK (120+b.val) := by decide +kernel
private theorem symOKBlock128 : ∀ b : Fin 8, symOK (128+b.val) := by decide +kernel
private theorem symOKBlock136 : ∀ b : Fin 8, symOK (136+b.val) := by decide +kernel
private theorem symOKBlock144 : ∀ b : Fin 8, symOK (144+b.val) := by decide +kernel
private theorem symOKBlock152 : ∀ b : Fin 8, symOK (152+b.val) := by decide +kernel
private theorem symOKBlock160 : ∀ b : Fin 8, symOK (160+b.val) := by decide +kernel
private theorem symOKBlock168 : ∀ b : Fin 8, symOK (168+b.val) := by decide +kernel
private theorem symOKBlock176 : ∀ b : Fin 8, symOK (176+b.val) := by decide +kernel
private theorem symOKBlock184 : ∀ b : Fin 8, symOK (184+b.val) := by decide +kernel
private theorem symOKBlock192 : ∀ b : Fin 3, symOK (192+b.val) := by decide +kernel
private theorem symOKAll (i : ℕ) (hi : i < 195) : symOK i := by
  by_cases h0 : i < 8
  · have h := symOKBlock0 ⟨i-0,by omega⟩; simpa only [show 0 + (i-0) = i by omega] using h
  by_cases h8 : i < 16
  · have h := symOKBlock8 ⟨i-8,by omega⟩; simpa only [show 8 + (i-8) = i by omega] using h
  by_cases h16 : i < 24
  · have h := symOKBlock16 ⟨i-16,by omega⟩; simpa only [show 16 + (i-16) = i by omega] using h
  by_cases h24 : i < 32
  · have h := symOKBlock24 ⟨i-24,by omega⟩; simpa only [show 24 + (i-24) = i by omega] using h
  by_cases h32 : i < 40
  · have h := symOKBlock32 ⟨i-32,by omega⟩; simpa only [show 32 + (i-32) = i by omega] using h
  by_cases h40 : i < 48
  · have h := symOKBlock40 ⟨i-40,by omega⟩; simpa only [show 40 + (i-40) = i by omega] using h
  by_cases h48 : i < 56
  · have h := symOKBlock48 ⟨i-48,by omega⟩; simpa only [show 48 + (i-48) = i by omega] using h
  by_cases h56 : i < 64
  · have h := symOKBlock56 ⟨i-56,by omega⟩; simpa only [show 56 + (i-56) = i by omega] using h
  by_cases h64 : i < 72
  · have h := symOKBlock64 ⟨i-64,by omega⟩; simpa only [show 64 + (i-64) = i by omega] using h
  by_cases h72 : i < 80
  · have h := symOKBlock72 ⟨i-72,by omega⟩; simpa only [show 72 + (i-72) = i by omega] using h
  by_cases h80 : i < 88
  · have h := symOKBlock80 ⟨i-80,by omega⟩; simpa only [show 80 + (i-80) = i by omega] using h
  by_cases h88 : i < 96
  · have h := symOKBlock88 ⟨i-88,by omega⟩; simpa only [show 88 + (i-88) = i by omega] using h
  by_cases h96 : i < 104
  · have h := symOKBlock96 ⟨i-96,by omega⟩; simpa only [show 96 + (i-96) = i by omega] using h
  by_cases h104 : i < 112
  · have h := symOKBlock104 ⟨i-104,by omega⟩; simpa only [show 104 + (i-104) = i by omega] using h
  by_cases h112 : i < 120
  · have h := symOKBlock112 ⟨i-112,by omega⟩; simpa only [show 112 + (i-112) = i by omega] using h
  by_cases h120 : i < 128
  · have h := symOKBlock120 ⟨i-120,by omega⟩; simpa only [show 120 + (i-120) = i by omega] using h
  by_cases h128 : i < 136
  · have h := symOKBlock128 ⟨i-128,by omega⟩; simpa only [show 128 + (i-128) = i by omega] using h
  by_cases h136 : i < 144
  · have h := symOKBlock136 ⟨i-136,by omega⟩; simpa only [show 136 + (i-136) = i by omega] using h
  by_cases h144 : i < 152
  · have h := symOKBlock144 ⟨i-144,by omega⟩; simpa only [show 144 + (i-144) = i by omega] using h
  by_cases h152 : i < 160
  · have h := symOKBlock152 ⟨i-152,by omega⟩; simpa only [show 152 + (i-152) = i by omega] using h
  by_cases h160 : i < 168
  · have h := symOKBlock160 ⟨i-160,by omega⟩; simpa only [show 160 + (i-160) = i by omega] using h
  by_cases h168 : i < 176
  · have h := symOKBlock168 ⟨i-168,by omega⟩; simpa only [show 168 + (i-168) = i by omega] using h
  by_cases h176 : i < 184
  · have h := symOKBlock176 ⟨i-176,by omega⟩; simpa only [show 176 + (i-176) = i by omega] using h
  by_cases h184 : i < 192
  · have h := symOKBlock184 ⟨i-184,by omega⟩; simpa only [show 184 + (i-184) = i by omega] using h
  have h := symOKBlock192 ⟨i-192,by omega⟩; simpa only [show 192 + (i-192) = i by omega] using h

private theorem wedge {a b x y u v dx dy : ℝ} (hunit : a^2+b^2=1)
    (hx : x^2+y^2=1) (hu : u^2+v^2=1) (hd : 0<x*v-y*u)
    (hα : 0 ≤ a*v-b*u) (hβ : 0 ≤ x*b-y*a)
    (h1 : 1 ≤ x*dx+y*dy) (h2 : 1 ≤ u*dx+v*dy) :
    1 ≤ a*dx+b*dy := by
  have e1 : a*x+b*y ≤ 1 := by nlinarith [sq_nonneg (a-x),sq_nonneg (b-y)]
  have e2 : a*u+b*v ≤ 1 := by nlinarith [sq_nonneg (a-u),sq_nonneg (b-v)]
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    (x*v-y*u)*1 = (a*v-b*u)*(a*x+b*y)+(x*b-y*a)*(a*u+b*v) := by
      rw [←hunit]; ring
    _ ≤ (a*v-b*u)*(x*dx+y*dy)+(x*b-y*a)*(u*dx+v*dy) :=
      add_le_add (mul_le_mul_of_nonneg_left (e1.trans h1) hα)
        (mul_le_mul_of_nonneg_left (e2.trans h2) hβ)
    _ = _ := by ring

private theorem crossing (f : ℕ → ℝ) (n : ℕ) (hs : 0 ≤ f 0) (he : f n ≤ 0)
    (hn : 0 < n) : ∃ i < n, 0 ≤ f i ∧ f (i+1) ≤ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 0 ≤ f n
    · exact ⟨n,by omega,h,he⟩
    · have hne : 0 < n := by
        by_cases hn0 : n=0
        · subst n; exact (h hs).elim
        · omega
      obtain ⟨i,hi,a,b⟩ := ih (le_of_not_ge h) hne
      exact ⟨i,by omega,a,b⟩

private def path (i : Fin (194+1)) : Fin 2 → ℝ := ![((p i.val).1:ℝ),((p i.val).2:ℝ)]

private theorem firstQuarter (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hunit : a^2+b^2=1) :
    ∃ i j, 1 ≤ a*(path i 0-path j 0)+b*(path i 1-path j 1) := by
  let f (k : ℕ) := ((ray k).1:ℝ)*b-((ray k).2:ℝ)*a
  have hr0 : ray 0=(1,0) := by decide
  have hrK : ray 98=(0,1) := by decide
  obtain ⟨i,hi,hl,hr⟩ := crossing f 98 (by simpa [f,hr0] using hb) (by simpa [f,hrK] using ha) (by decide)
  obtain ⟨h1,h2,h3,h4,h5⟩ := geoAll i hi
  refine ⟨⟨194-i,by omega⟩,0,?_⟩
  change 1 ≤ a*(((p (194-i)).1:ℝ)-((p 0).1:ℝ))+b*(((p (194-i)).2:ℝ)-((p 0).2:ℝ))
  apply wedge (x := ((ray i).1:ℝ)) (y := ((ray i).2:ℝ)) (u := ((ray (i+1)).1:ℝ)) (v := ((ray (i+1)).2:ℝ)) hunit
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · dsimp [f] at hr; linarith
  · exact hl
  · exact_mod_cast h4
  · exact_mod_cast h5

private theorem north (a b : ℝ) (hb : 0 ≤ b) (hunit : a^2+b^2=1) :
    ∃ i j, 1 ≤ a*(path i 0-path j 0)+b*(path i 1-path j 1) := by
  by_cases ha : 0 ≤ a
  · exact firstQuarter a b ha hb hunit
  obtain ⟨i,j,h⟩ := firstQuarter (-a) b (by linarith) hb (by nlinarith)
  let flip (k : Fin (194+1)) : Fin (194+1) := ⟨194-k.val,by omega⟩
  have flipx (k) : path (flip k) 0 = -path k 0 := by
    change ((p (194-k.val)).1:ℝ) = -((p k.val).1:ℝ)
    exact_mod_cast (symOKAll k.val k.isLt).1
  have flipy (k) : path (flip k) 1 = path k 1 := by
    change ((p (194-k.val)).2:ℝ) = ((p k.val).2:ℝ)
    exact_mod_cast (symOKAll k.val k.isLt).2
  exact ⟨flip i,flip j,by rw [flipx,flipx,flipy,flipy]; linarith⟩

set_option maxRecDepth 4096 in
private theorem totalTicks : ∑ i : Fin 194, len i = 22782922386 := by decide +kernel

theorem target_bound : BellmanUnitStripEscapeLengthCapBound (11391461193/5000000000) := by
  refine ⟨194,path,?_,?_⟩
  · intro θ
    have hu : (Real.cos θ)^2+(Real.sin θ)^2=1 := Real.cos_sq_add_sin_sq _
    by_cases h : 0 ≤ Real.sin θ
    · exact north _ _ h hu
    · obtain ⟨i,j,hp⟩ := north (-Real.cos θ) (-Real.sin θ) (by linarith) (by nlinarith)
      exact ⟨j,i,by linarith⟩
  · have bounds (i : Fin 194) :
        Real.sqrt (((path i.succ 0-path i.castSucc 0)^2)+((path i.succ 1-path i.castSucc 1)^2))
        ≤ (len i:ℝ)/10000000000 := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      change (((p (i.val+1)).1:ℝ)-((p i.val).1:ℝ))^2+(((p (i.val+1)).2:ℝ)-((p i.val).2:ℝ))^2 ≤ _
      have hQ := stepOKAll i.val i.isLt
      unfold stepOK at hQ
      have hr := (Rat.cast_le (K := ℝ)).mpr hQ
      push_cast at hr
      exact hr
    apply (Finset.sum_le_sum (fun i _ => bounds i)).trans
    rw [←Finset.sum_div,←Nat.cast_sum,totalTicks]
    norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
