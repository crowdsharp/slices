import Pass75Rows

namespace TwinBrunSieve.Certificate75
set_option maxRecDepth 524288
set_option maxHeartbeats 4000000

def h6HeadChunk05 : List H6FactorRow := [
  ⟨199,(1038607/125000 : ℚ),(1006295579/1000000000 : ℚ)⟩,
  ⟨211,(4252879/500000 : ℚ),(502920537/500000000 : ℚ)⟩,
  ⟨223,(8696049/1000000 : ℚ),(1005442527/1000000000 : ℚ)⟩,
  ⟨227,(8758109/1000000 : ℚ),(1005320421/1000000000 : ℚ)⟩,
  ⟨229,(4394447/500000 : ℚ),(1005261209/1000000000 : ℚ)⟩,
  ⟨233,(4424991/500000 : ℚ),(502573143/500000000 : ℚ)⟩,
  ⟨239,(4470223/500000 : ℚ),(502491089/500000000 : ℚ)⟩,
  ⟨241,(8970297/1000000 : ℚ),(1004929561/1000000000 : ℚ)⟩,
  ⟨251,(9117369/1000000 : ℚ),(1004680877/1000000000 : ℚ)⟩
]

theorem h6HeadChunk05_checked : h6HeadChunk05.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk05,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk05_product : 0 ≤ (h6HeadChunk05.map H6FactorRow.upper).prod ∧
    (h6HeadChunk05.map H6FactorRow.upper).prod ≤ (262233/250000 : ℚ) := by
  norm_num [h6HeadChunk05]

def h6HeadChunk06 : List H6FactorRow := [
  ⟨257,(9203929/1000000 : ℚ),(502271149/500000000 : ℚ)⟩,
  ⟨263,(4644643/500000 : ℚ),(12555137/12500000 : ℚ)⟩,
  ⟨269,(4686741/500000 : ℚ),(125535791/125000000 : ℚ)⟩,
  ⟨271,(587581/62500 : ℚ),(1004246189/1000000000 : ℚ)⟩,
  ⟨277,(1185501/125000 : ℚ),(1004129753/1000000000 : ℚ)⟩,
  ⟨281,(4769277/500000 : ℚ),(1004055291/1000000000 : ℚ)⟩,
  ⟨283,(2391413/250000 : ℚ),(251004741/250000000 : ℚ)⟩,
  ⟨293,(9699449/1000000 : ℚ),(1003845827/1000000000 : ℚ)⟩,
  ⟨307,(9882239/1000000 : ℚ),(125453127/125000000 : ℚ)⟩
]

theorem h6HeadChunk06_checked : h6HeadChunk06.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk06,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk06_product : 0 ≤ (h6HeadChunk06.map H6FactorRow.upper).prod ∧
    (h6HeadChunk06.map H6FactorRow.upper).prod ≤ (51889/50000 : ℚ) := by
  norm_num [h6HeadChunk06]

def h6HeadChunk07 : List H6FactorRow := [
  ⟨311,(9933543/1000000 : ℚ),(200713219/200000000 : ℚ)⟩,
  ⟨313,(4979523/500000 : ℚ),(1003537279/1000000000 : ℚ)⟩,
  ⟨317,(10009761/1000000 : ℚ),(15679389/15625000 : ℚ)⟩,
  ⟨331,(10184301/1000000 : ℚ),(501647887/500000000 : ℚ)⟩,
  ⟨337,(10257747/1000000 : ℚ),(1003221801/1000000000 : ℚ)⟩,
  ⟨347,(5189217/500000 : ℚ),(501552493/500000000 : ℚ)⟩,
  ⟨349,(130029/12500 : ℚ),(1003082539/1000000000 : ℚ)⟩,
  ⟨353,(5224923/500000 : ℚ),(250759629/250000000 : ℚ)⟩,
  ⟨359,(5260267/500000 : ℚ),(501487289/500000000 : ℚ)⟩
]

theorem h6HeadChunk07_checked : h6HeadChunk07.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk07,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk07_product : 0 ≤ (h6HeadChunk07.map H6FactorRow.upper).prod ∧
    (h6HeadChunk07.map H6FactorRow.upper).prod ≤ (1029687/1000000 : ℚ) := by
  norm_num [h6HeadChunk07]

def h6HeadChunk08 : List H6FactorRow := [
  ⟨367,(10613691/1000000 : ℚ),(100289303/100000000 : ℚ)⟩,
  ⟨373,(5341381/500000 : ℚ),(501417241/500000000 : ℚ)⟩,
  ⟨379,(10751169/1000000 : ℚ),(200555609/200000000 : ℚ)⟩,
  ⟨383,(5398207/500000 : ℚ),(1002741539/1000000000 : ℚ)⟩,
  ⟨389,(1357969/125000 : ℚ),(1002688383/1000000000 : ℚ)⟩,
  ⟨397,(438103/40000 : ℚ),(1002620351/1000000000 : ℚ)⟩,
  ⟨401,(10996583/1000000 : ℚ),(1002587493/1000000000 : ℚ)⟩,
  ⟨409,(11083817/1000000 : ℚ),(100252397/100000000 : ℚ)⟩,
  ⟨419,(11191431/1000000 : ℚ),(25061211/25000000 : ℚ)⟩
]

theorem h6HeadChunk08_checked : h6HeadChunk08.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk08,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk08_product : 0 ≤ (h6HeadChunk08.map H6FactorRow.upper).prod ∧
    (h6HeadChunk08.map H6FactorRow.upper).prod ≤ (128047/125000 : ℚ) := by
  norm_num [h6HeadChunk08]

def h6HeadChunk09 : List H6FactorRow := [
  ⟨421,(11212769/1000000 : ℚ),(31326057/31250000 : ℚ)⟩,
  ⟨431,(11318553/1000000 : ℚ),(501181527/500000000 : ℚ)⟩,
  ⟨433,(11339533/1000000 : ℚ),(501174673/500000000 : ℚ)⟩,
  ⟨439,(5701063/500000 : ℚ),(501154537/500000000 : ℚ)⟩,
  ⟨443,(11443569/1000000 : ℚ),(200456583/200000000 : ℚ)⟩,
  ⟨449,(2876329/250000 : ℚ),(1002244669/1000000000 : ℚ)⟩,
  ⟨457,(36209/3125 : ℚ),(125274431/125000000 : ℚ)⟩,
  ⟨461,(581367/50000 : ℚ),(200434313/200000000 : ℚ)⟩,
  ⟨463,(2911873/250000 : ℚ),(1002159799/1000000000 : ℚ)⟩
]

theorem h6HeadChunk09_checked : h6HeadChunk09.all H6FactorRow.check=true := by
  norm_num [h6HeadChunk09,H6FactorRow.check,rationalH6Factor]

theorem h6HeadChunk09_product : 0 ≤ (h6HeadChunk09.map H6FactorRow.upper).prod ∧
    (h6HeadChunk09.map H6FactorRow.upper).prod ≤ (510349/500000 : ℚ) := by
  norm_num [h6HeadChunk09]

end TwinBrunSieve.Certificate75
