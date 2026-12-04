import Pass73Fold
import BrunTitchmarsh.PrimeLogChunks47_10
import BrunTitchmarsh.PrimeLogChunks47_11
import BrunTitchmarsh.PrimeLogChunks47_12
import BrunTitchmarsh.PrimeLogChunks47_13
import BrunTitchmarsh.PrimeLogChunks47_14
import BrunTitchmarsh.PrimeLogChunks47_15
import BrunTitchmarsh.PrimeLogChunks47_8
import BrunTitchmarsh.PrimeLogChunks47_9

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem batch8 : (primeLogChunk47_64 ++ primeLogChunk47_65 ++ primeLogChunk47_66 ++ primeLogChunk47_67 ++ primeLogChunk47_68 ++ primeLogChunk47_69 ++ primeLogChunk47_70 ++ primeLogChunk47_71).foldl upperStep 660161977151072688 = 660161956828440062 := by decide +kernel
theorem batch9 : (primeLogChunk47_72 ++ primeLogChunk47_73 ++ primeLogChunk47_74 ++ primeLogChunk47_75 ++ primeLogChunk47_76 ++ primeLogChunk47_77 ++ primeLogChunk47_78 ++ primeLogChunk47_79).foldl upperStep 660161956828440062 = 660161941127856173 := by decide +kernel
theorem batch10 : (primeLogChunk47_80 ++ primeLogChunk47_81 ++ primeLogChunk47_82 ++ primeLogChunk47_83 ++ primeLogChunk47_84 ++ primeLogChunk47_85 ++ primeLogChunk47_86 ++ primeLogChunk47_87).foldl upperStep 660161941127856173 = 660161928469041451 := by decide +kernel
theorem batch11 : (primeLogChunk47_88 ++ primeLogChunk47_89 ++ primeLogChunk47_90 ++ primeLogChunk47_91 ++ primeLogChunk47_92 ++ primeLogChunk47_93 ++ primeLogChunk47_94 ++ primeLogChunk47_95).foldl upperStep 660161928469041451 = 660161918075353710 := by decide +kernel
theorem batch12 : (primeLogChunk47_96 ++ primeLogChunk47_97 ++ primeLogChunk47_98 ++ primeLogChunk47_99 ++ primeLogChunk47_100 ++ primeLogChunk47_101 ++ primeLogChunk47_102 ++ primeLogChunk47_103).foldl upperStep 660161918075353710 = 660161909286292848 := by decide +kernel
theorem batch13 : (primeLogChunk47_104 ++ primeLogChunk47_105 ++ primeLogChunk47_106 ++ primeLogChunk47_107 ++ primeLogChunk47_108 ++ primeLogChunk47_109 ++ primeLogChunk47_110 ++ primeLogChunk47_111).foldl upperStep 660161909286292848 = 660161901931266945 := by decide +kernel
theorem batch14 : (primeLogChunk47_112 ++ primeLogChunk47_113 ++ primeLogChunk47_114 ++ primeLogChunk47_115 ++ primeLogChunk47_116 ++ primeLogChunk47_117 ++ primeLogChunk47_118 ++ primeLogChunk47_119).foldl upperStep 660161901931266945 = 660161895616862253 := by decide +kernel
theorem batch15 : (primeLogChunk47_120 ++ primeLogChunk47_121 ++ primeLogChunk47_122 ++ primeLogChunk47_123 ++ primeLogChunk47_124 ++ primeLogChunk47_125 ++ primeLogChunk47_126 ++ primeLogChunk47_127).foldl upperStep 660161895616862253 = 660161890110592542 := by decide +kernel
end TwinBrunSieve.Certificate73
