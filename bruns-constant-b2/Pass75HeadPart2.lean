import Pass75Rows

namespace TwinBrunSieve.Certificate75
set_option maxRecDepth 524288
set_option maxHeartbeats 4000000

def h6HeadChunk10 : List H6FactorRow := [
  ⟨467,(11687639/1000000 : ℚ),(1002136611/1000000000 : ℚ)⟩,
  ⟨479,(2361371/200000 : ℚ),(1002069683/1000000000 : ℚ)⟩,
  ⟨487,(594267/50000 : ℚ),(1002027141/1000000000 : ℚ)⟩,
  ⟨491,(2981073/250000 : ℚ),(50100323/50000000 : ℚ)⟩,
  ⟨499,(1200163/100000 : ℚ),(500983113/500000000 : ℚ)⟩,
  ⟨503,(602001/50000 : ℚ),(500973327/500000000 : ℚ)⟩,
  ⟨509,(12097263/1000000 : ℚ),(1001917949/1000000000 : ℚ)⟩,
  ⟨521,(12210547/1000000 : ℚ),(1001862787/1000000000 : ℚ)⟩,
  ⟨523,(6114637/500000 : ℚ),(62615867/62500000 : ℚ)⟩
]

theorem h6HeadChunk10_checked : h6HeadChunk10.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk10,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk10_product : 0 ≤ (h6HeadChunk10.map H6FactorRow.upper).prod ∧
    (h6HeadChunk10.map H6FactorRow.upper).prod ≤ (1017929/1000000 : ℚ) := by
  norm_num [h6HeadChunk10]

def h6HeadChunk11 : List H6FactorRow := [
  ⟨541,(495837/40000 : ℚ),(250444249/250000000 : ℚ)⟩,
  ⟨547,(6225367/500000 : ℚ),(250438161/250000000 : ℚ)⟩,
  ⟨557,(12541287/1000000 : ℚ),(31303543/31250000 : ℚ)⟩,
  ⟨563,(12595151/1000000 : ℚ),(1001690573/1000000000 : ℚ)⟩,
  ⟨569,(395271/31250 : ℚ),(200333663/200000000 : ℚ)⟩,
  ⟨571,(12666437/1000000 : ℚ),(500830507/500000000 : ℚ)⟩,
  ⟨577,(12719509/1000000 : ℚ),(1001639453/1000000000 : ℚ)⟩,
  ⟨587,(12807231/1000000 : ℚ),(1001604627/1000000000 : ℚ)⟩,
  ⟨593,(2571887/200000 : ℚ),(1001584369/1000000000 : ℚ)⟩
]

theorem h6HeadChunk11_checked : h6HeadChunk11.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk11,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk11_product : 0 ≤ (h6HeadChunk11.map H6FactorRow.upper).prod ∧
    (h6HeadChunk11.map H6FactorRow.upper).prod ≤ (1015193/1000000 : ℚ) := by
  norm_num [h6HeadChunk11]

def h6HeadChunk12 : List H6FactorRow := [
  ⟨599,(12911323/1000000 : ℚ),(1001564571/1000000000 : ℚ)⟩,
  ⟨601,(258571/20000 : ℚ),(1001558071/1000000000 : ℚ)⟩,
  ⟨607,(1622503/125000 : ℚ),(500769431/500000000 : ℚ)⟩,
  ⟨613,(6515597/500000 : ℚ),(1001520079/1000000000 : ℚ)⟩,
  ⟨617,(653257/50000 : ℚ),(500753893/500000000 : ℚ)⟩,
  ⟨619,(817629/62500 : ℚ),(1001501707/1000000000 : ℚ)⟩,
  ⟨631,(3295731/250000 : ℚ),(250366537/250000000 : ℚ)⟩,
  ⟨641,(13266099/1000000 : ℚ),(500718833/500000000 : ℚ)⟩,
  ⟨643,(166033/12500 : ℚ),(1001432089/1000000000 : ℚ)⟩
]

theorem h6HeadChunk12_checked : h6HeadChunk12.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk12,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk12_product : 0 ≤ (h6HeadChunk12.map H6FactorRow.upper).prod ∧
    (h6HeadChunk12.map H6FactorRow.upper).prod ≤ (1013609/1000000 : ℚ) := by
  norm_num [h6HeadChunk12]

def h6HeadChunk13 : List H6FactorRow := [
  ⟨647,(1331563/100000 : ℚ),(1001421053/1000000000 : ℚ)⟩,
  ⟨653,(13364887/1000000 : ℚ),(1001404787/1000000000 : ℚ)⟩,
  ⟨659,(13413873/1000000 : ℚ),(200277771/200000000 : ℚ)⟩,
  ⟨661,(6715071/500000 : ℚ),(1001383617/1000000000 : ℚ)⟩,
  ⟨673,(6763571/500000 : ℚ),(31292279/31250000 : ℚ)⟩,
  ⟨677,(3389811/250000 : ℚ),(1001342971/1000000000 : ℚ)⟩,
  ⟨683,(2721437/200000 : ℚ),(1001328283/1000000000 : ℚ)⟩,
  ⟨691,(2734143/200000 : ℚ),(250327287/250000000 : ℚ)⟩,
  ⟨701,(1374951/100000 : ℚ),(1001285923/1000000000 : ℚ)⟩
]

theorem h6HeadChunk13_checked : h6HeadChunk13.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk13,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk13_product : 0 ≤ (h6HeadChunk13.map H6FactorRow.upper).prod ∧
    (h6HeadChunk13.map H6FactorRow.upper).prod ≤ (202457/200000 : ℚ) := by
  norm_num [h6HeadChunk13]

def h6HeadChunk14 : List H6FactorRow := [
  ⟨709,(6906031/500000 : ℚ),(8010143/8000000 : ℚ)⟩,
  ⟨719,(13889659/1000000 : ℚ),(1001245953/1000000000 : ℚ)⟩,
  ⟨727,(13951271/1000000 : ℚ),(200245781/200000000 : ℚ)⟩,
  ⟨733,(6998607/500000 : ℚ),(200243279/200000000 : ℚ)⟩,
  ⟨739,(3510733/250000 : ℚ),(500602057/500000000 : ℚ)⟩,
  ⟨743,(14073287/1000000 : ℚ),(1001196051/1000000000 : ℚ)⟩,
  ⟨751,(1766713/125000 : ℚ),(1001180217/1000000000 : ℚ)⟩,
  ⟨757,(3544691/250000 : ℚ),(1001168589/1000000000 : ℚ)⟩,
  ⟨761,(2841737/200000 : ℚ),(125145119/125000000 : ℚ)⟩
]

theorem h6HeadChunk14_checked : h6HeadChunk14.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk14,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk14_product : 0 ≤ (h6HeadChunk14.map H6FactorRow.upper).prod ∧
    (h6HeadChunk14.map H6FactorRow.upper).prod ≤ (505461/500000 : ℚ) := by
  norm_num [h6HeadChunk14]

end TwinBrunSieve.Certificate75
