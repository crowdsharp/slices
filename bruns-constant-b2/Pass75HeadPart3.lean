import Pass75Rows

namespace TwinBrunSieve.Certificate75
set_option maxRecDepth 524288
set_option maxHeartbeats 4000000

def h6HeadChunk15 : List H6FactorRow := [
  ⟨769,(2853649/200000 : ℚ),(1001145947/1000000000 : ℚ)⟩,
  ⟨773,(2859577/200000 : ℚ),(62571161/62500000 : ℚ)⟩,
  ⟨787,(14400909/1000000 : ℚ),(1001113443/1000000000 : ℚ)⟩,
  ⟨797,(7236913/500000 : ℚ),(10010961/10000000 : ℚ)⟩,
  ⟨809,(2912121/200000 : ℚ),(500537963/500000000 : ℚ)⟩,
  ⟨811,(14574993/1000000 : ℚ),(1001072629/1000000000 : ℚ)⟩,
  ⟨821,(2929323/200000 : ℚ),(1001056417/1000000000 : ℚ)⟩,
  ⟨823,(14660877/1000000 : ℚ),(250263307/250000000 : ℚ)⟩,
  ⟨827,(7344669/500000 : ℚ),(500523451/500000000 : ℚ)⟩
]

theorem h6HeadChunk15_checked : h6HeadChunk15.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk15,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk15_product : 0 ≤ (h6HeadChunk15.map H6FactorRow.upper).prod ∧
    (h6HeadChunk15.map H6FactorRow.upper).prod ≤ (504921/500000 : ℚ) := by
  norm_num [h6HeadChunk15]

def h6HeadChunk16 : List H6FactorRow := [
  ⟨829,(14703537/1000000 : ℚ),(250260941/250000000 : ℚ)⟩,
  ⟨839,(3693557/250000 : ℚ),(1001028331/1000000000 : ℚ)⟩,
  ⟨853,(14872351/1000000 : ℚ),(100100741/100000000 : ℚ)⟩,
  ⟨857,(931263/62500 : ℚ),(500500787/500000000 : ℚ)⟩,
  ⟨859,(3728527/250000 : ℚ),(1000998679/1000000000 : ℚ)⟩,
  ⟨863,(14941849/1000000 : ℚ),(500496467/500000000 : ℚ)⟩,
  ⟨877,(7519169/500000 : ℚ),(250243323/250000000 : ℚ)⟩,
  ⟨881,(15065737/1000000 : ℚ),(100096781/100000000 : ℚ)⟩,
  ⟨883,(942463/62500 : ℚ),(1000965089/1000000000 : ℚ)⟩
]

theorem h6HeadChunk16_checked : h6HeadChunk16.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk16,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk16_product : 0 ≤ (h6HeadChunk16.map H6FactorRow.upper).prod ∧
    (h6HeadChunk16.map H6FactorRow.upper).prod ≤ (201803/200000 : ℚ) := by
  norm_num [h6HeadChunk16]

def h6HeadChunk17 : List H6FactorRow := [
  ⟨887,(3021339/200000 : ℚ),(100095969/100000000 : ℚ)⟩,
  ⟨907,(7621017/500000 : ℚ),(500466749/500000000 : ℚ)⟩,
  ⟨911,(7634443/500000 : ℚ),(200185683/200000000 : ℚ)⟩,
  ⟨919,(766119/50000 : ℚ),(1000918399/1000000000 : ℚ)⟩,
  ⟨929,(3077771/200000 : ℚ),(1000906151/1000000000 : ℚ)⟩,
  ⟨937,(7720863/500000 : ℚ),(200179313/200000000 : ℚ)⟩,
  ⟨941,(15468061/1000000 : ℚ),(1000891841/1000000000 : ℚ)⟩,
  ⟨947,(3876859/250000 : ℚ),(1000884839/1000000000 : ℚ)⟩,
  ⟨953,(15546663/1000000 : ℚ),(62554871/62500000 : ℚ)⟩
]

theorem h6HeadChunk17_checked : h6HeadChunk17.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk17,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk17_product : 0 ≤ (h6HeadChunk17.map H6FactorRow.upper).prod ∧
    (h6HeadChunk17.map H6FactorRow.upper).prod ≤ (252057/250000 : ℚ) := by
  norm_num [h6HeadChunk17]

def h6HeadChunk18 : List H6FactorRow := [
  ⟨967,(7818809/500000 : ℚ),(200172441/200000000 : ℚ)⟩,
  ⟨971,(783173/50000 : ℚ),(250214451/250000000 : ℚ)⟩,
  ⟨977,(1962763/125000 : ℚ),(1000851279/1000000000 : ℚ)⟩,
  ⟨983,(3148121/200000 : ℚ),(1000844843/1000000000 : ℚ)⟩,
  ⟨991,(15791721/1000000 : ℚ),(1000836399/1000000000 : ℚ)⟩,
  ⟨997,(15829897/1000000 : ℚ),(500415083/500000000 : ℚ)⟩,
  ⟨1009,(3181167/200000 : ℚ),(20016359/20000000 : ℚ)⟩,
  ⟨1013,(3982757/250000 : ℚ),(20016279/20000000 : ℚ)⟩,
  ⟨1019,(3193741/200000 : ℚ),(1000808017/1000000000 : ℚ)⟩
]

theorem h6HeadChunk18_checked : h6HeadChunk18.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk18,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk18_product : 0 ≤ (h6HeadChunk18.map H6FactorRow.upper).prod ∧
    (h6HeadChunk18.map H6FactorRow.upper).prod ≤ (251887/250000 : ℚ) := by
  norm_num [h6HeadChunk18]

end TwinBrunSieve.Certificate75
