import Pass75Rows

namespace TwinBrunSieve.Certificate75
set_option maxRecDepth 524288
set_option maxHeartbeats 4000000

def h6HeadChunk00 : List H6FactorRow := [
  ⟨2,(329877/250000 : ℚ),(2754783341/1000000000 : ℚ)⟩,
  ⟨3,(775923/500000 : ℚ),(575536167/250000000 : ℚ)⟩,
  ⟨5,(951827/500000 : ℚ),(502604409/200000000 : ℚ)⟩,
  ⟨7,(2177907/1000000 : ℚ),(889260513/500000000 : ℚ)⟩,
  ⟨11,(2609499/1000000 : ℚ),(1356922517/1000000000 : ℚ)⟩,
  ⟨13,(697457/250000 : ℚ),(1273053821/1000000000 : ℚ)⟩,
  ⟨17,(776461/250000 : ℚ),(1180477311/1000000000 : ℚ)⟩,
  ⟨19,(405893/125000 : ℚ),(1152737667/1000000000 : ℚ)⟩,
  ⟨23,(1752513/500000 : ℚ),(1115296791/1000000000 : ℚ)⟩
]

theorem h6HeadChunk00_checked : h6HeadChunk00.all H6FactorRow.check=true := by
  decide +kernel

theorem h6HeadChunk00_product : 0 ≤ (h6HeadChunk00.map H6FactorRow.upper).prod ∧
    (h6HeadChunk00.map H6FactorRow.upper).prod ≤ (37155727/500000 : ℚ) := by
  decide +kernel

def h6HeadChunk01 : List H6FactorRow := [
  ⟨29,(3845557/1000000 : ℚ),(1082616931/1000000000 : ℚ)⟩,
  ⟨31,(987381/250000 : ℚ),(33598977/31250000 : ℚ)⟩,
  ⟨37,(4239169/1000000 : ℚ),(1058654493/1000000000 : ℚ)⟩,
  ⟨41,(220843/50000 : ℚ),(131359311/125000000 : ℚ)⟩,
  ⟨43,(4501813/1000000 : ℚ),(1047641707/1000000000 : ℚ)⟩,
  ⟨47,(2332433/500000 : ℚ),(104216929/100000000 : ℚ)⟩,
  ⟨53,(4894523/1000000 : ℚ),(51790157/50000000 : ℚ)⟩,
  ⟨59,(2554529/500000 : ℚ),(515484557/500000000 : ℚ)⟩,
  ⟨61,(5177641/1000000 : ℚ),(1029609419/1000000000 : ℚ)⟩
]

theorem h6HeadChunk01_checked : h6HeadChunk01.all H6FactorRow.check=true := by
  decide +kernel

theorem h6HeadChunk01_product : 0 ≤ (h6HeadChunk01.map H6FactorRow.upper).prod ∧
    (h6HeadChunk01.map H6FactorRow.upper).prod ≤ (777271/500000 : ℚ) := by
  decide +kernel

def h6HeadChunk02 : List H6FactorRow := [
  ⟨67,(5375637/1000000 : ℚ),(1026106697/1000000000 : ℚ)⟩,
  ⟨71,(2750891/500000 : ℚ),(1024159989/1000000000 : ℚ)⟩,
  ⟨73,(2781629/500000 : ℚ),(51164073/50000000 : ℚ)⟩,
  ⟨79,(5741837/1000000 : ℚ),(127620017/125000000 : ℚ)⟩,
  ⟨83,(5856407/1000000 : ℚ),(5098159/5000000 : ℚ)⟩,
  ⟨89,(1505553/250000 : ℚ),(1017901717/1000000000 : ℚ)⟩,
  ⟨97,(6233167/1000000 : ℚ),(203196617/200000000 : ℚ)⟩,
  ⟨101,(6334737/1000000 : ℚ),(25378923/25000000 : ℚ)⟩,
  ⟨103,(3192309/500000 : ℚ),(1014772047/1000000000 : ℚ)⟩
]

theorem h6HeadChunk02_checked : h6HeadChunk02.all H6FactorRow.check=true := by
  decide +kernel

theorem h6HeadChunk02_product : 0 ≤ (h6HeadChunk02.map H6FactorRow.upper).prod ∧
    (h6HeadChunk02.map H6FactorRow.upper).prod ≤ (1192619/1000000 : ℚ) := by
  decide +kernel

def h6HeadChunk03 : List H6FactorRow := [
  ⟨107,(810333/125000 : ℚ),(507026399/500000000 : ℚ)⟩,
  ⟨109,(408179/62500 : ℚ),(202743269/200000000 : ℚ)⟩,
  ⟨113,(1325139/200000 : ℚ),(126635647/125000000 : ℚ)⟩,
  ⟨127,(694259/100000 : ℚ),(1011237659/1000000000 : ℚ)⟩,
  ⟨131,(7029243/1000000 : ℚ),(1010793813/1000000000 : ℚ)⟩,
  ⟨137,(1431259/200000 : ℚ),(505092207/500000000 : ℚ)⟩,
  ⟨139,(3598951/500000 : ℚ),(1009994867/1000000000 : ℚ)⟩,
  ⟨149,(740073/100000 : ℚ),(1009135341/1000000000 : ℚ)⟩,
  ⟨151,(3720153/500000 : ℚ),(1008979257/1000000000 : ℚ)⟩
]

theorem h6HeadChunk03_checked : h6HeadChunk03.all H6FactorRow.check=true := by
  decide +kernel

theorem h6HeadChunk03_product : 0 ≤ (h6HeadChunk03.map H6FactorRow.upper).prod ∧
    (h6HeadChunk03.map H6FactorRow.upper).prod ≤ (221167/200000 : ℚ) := by
  decide +kernel

def h6HeadChunk04 : List H6FactorRow := [
  ⟨157,(3778591/500000 : ℚ),(1008538621/1000000000 : ℚ)⟩,
  ⟨163,(479463/62500 : ℚ),(1008135453/1000000000 : ℚ)⟩,
  ⟨167,(7746163/1000000 : ℚ),(251971319/250000000 : ℚ)⟩,
  ⟨173,(7856307/1000000 : ℚ),(1007535047/1000000000 : ℚ)⟩,
  ⟨179,(7964183/1000000 : ℚ),(62950743/62500000 : ℚ)⟩,
  ⟨181,(7999659/1000000 : ℚ),(251777417/250000000 : ℚ)⟩,
  ⟨191,(10217/1250 : ℚ),(201327101/200000000 : ℚ)⟩,
  ⟨193,(512983/62500 : ℚ),(503273733/500000000 : ℚ)⟩,
  ⟨197,(8275353/1000000 : ℚ),(1006377573/1000000000 : ℚ)⟩
]

theorem h6HeadChunk04_checked : h6HeadChunk04.all H6FactorRow.check=true := by
  decide +kernel

theorem h6HeadChunk04_product : 0 ≤ (h6HeadChunk04.map H6FactorRow.upper).prod ∧
    (h6HeadChunk04.map H6FactorRow.upper).prod ≤ (1067943/1000000 : ℚ) := by
  decide +kernel

end TwinBrunSieve.Certificate75
