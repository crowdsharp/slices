import Pass73Floor
import BrunTitchmarsh.PrimeLogChunks47_16
import BrunTitchmarsh.PrimeLogChunks47_17
import BrunTitchmarsh.PrimeLogChunks47_18
import BrunTitchmarsh.PrimeLogChunks47_19
import BrunTitchmarsh.PrimeLogChunks47_20
import BrunTitchmarsh.PrimeLogChunks47_21
import BrunTitchmarsh.PrimeLogChunks47_22
import BrunTitchmarsh.PrimeLogChunks47_23

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem lowBatch16 : (primeLogChunk47_128 ++ primeLogChunk47_129 ++ primeLogChunk47_130 ++ primeLogChunk47_131 ++ primeLogChunk47_132 ++ primeLogChunk47_133 ++ primeLogChunk47_134 ++ primeLogChunk47_135).foldl lowerStep 660161890110541789 = 660161885369577680 := by decide +kernel
theorem lowBatch17 : (primeLogChunk47_136 ++ primeLogChunk47_137 ++ primeLogChunk47_138 ++ primeLogChunk47_139 ++ primeLogChunk47_140 ++ primeLogChunk47_141 ++ primeLogChunk47_142 ++ primeLogChunk47_143).foldl lowerStep 660161885369577680 = 660161881146748297 := by decide +kernel
theorem lowBatch18 : (primeLogChunk47_144 ++ primeLogChunk47_145 ++ primeLogChunk47_146 ++ primeLogChunk47_147 ++ primeLogChunk47_148 ++ primeLogChunk47_149 ++ primeLogChunk47_150 ++ primeLogChunk47_151).foldl lowerStep 660161881146748297 = 660161877364798068 := by decide +kernel
theorem lowBatch19 : (primeLogChunk47_152 ++ primeLogChunk47_153 ++ primeLogChunk47_154 ++ primeLogChunk47_155 ++ primeLogChunk47_156 ++ primeLogChunk47_157 ++ primeLogChunk47_158 ++ primeLogChunk47_159).foldl lowerStep 660161877364798068 = 660161874012218245 := by decide +kernel
theorem lowBatch20 : (primeLogChunk47_160 ++ primeLogChunk47_161 ++ primeLogChunk47_162 ++ primeLogChunk47_163 ++ primeLogChunk47_164 ++ primeLogChunk47_165 ++ primeLogChunk47_166 ++ primeLogChunk47_167).foldl lowerStep 660161874012218245 = 660161870989341039 := by decide +kernel
theorem lowBatch21 : (primeLogChunk47_168 ++ primeLogChunk47_169 ++ primeLogChunk47_170 ++ primeLogChunk47_171 ++ primeLogChunk47_172 ++ primeLogChunk47_173 ++ primeLogChunk47_174 ++ primeLogChunk47_175).foldl lowerStep 660161870989341039 = 660161868258733977 := by decide +kernel
theorem lowBatch22 : (primeLogChunk47_176 ++ primeLogChunk47_177 ++ primeLogChunk47_178 ++ primeLogChunk47_179 ++ primeLogChunk47_180 ++ primeLogChunk47_181 ++ primeLogChunk47_182 ++ primeLogChunk47_183).foldl lowerStep 660161868258733977 = 660161865771876645 := by decide +kernel
theorem lowBatch23 : (primeLogChunk47_184 ++ primeLogChunk47_185 ++ primeLogChunk47_186 ++ primeLogChunk47_187 ++ primeLogChunk47_188 ++ primeLogChunk47_189 ++ primeLogChunk47_190 ++ primeLogChunk47_191).foldl lowerStep 660161865771876645 = 660161863503777615 := by decide +kernel
end TwinBrunSieve.Certificate73
