import Pass73Fold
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
theorem batch16 : (primeLogChunk47_128 ++ primeLogChunk47_129 ++ primeLogChunk47_130 ++ primeLogChunk47_131 ++ primeLogChunk47_132 ++ primeLogChunk47_133 ++ primeLogChunk47_134 ++ primeLogChunk47_135).foldl upperStep 660161890110592542 = 660161885369631391 := by decide +kernel
theorem batch17 : (primeLogChunk47_136 ++ primeLogChunk47_137 ++ primeLogChunk47_138 ++ primeLogChunk47_139 ++ primeLogChunk47_140 ++ primeLogChunk47_141 ++ primeLogChunk47_142 ++ primeLogChunk47_143).foldl upperStep 660161885369631391 = 660161881146804980 := by decide +kernel
theorem batch18 : (primeLogChunk47_144 ++ primeLogChunk47_145 ++ primeLogChunk47_146 ++ primeLogChunk47_147 ++ primeLogChunk47_148 ++ primeLogChunk47_149 ++ primeLogChunk47_150 ++ primeLogChunk47_151).foldl upperStep 660161881146804980 = 660161877364857734 := by decide +kernel
theorem batch19 : (primeLogChunk47_152 ++ primeLogChunk47_153 ++ primeLogChunk47_154 ++ primeLogChunk47_155 ++ primeLogChunk47_156 ++ primeLogChunk47_157 ++ primeLogChunk47_158 ++ primeLogChunk47_159).foldl upperStep 660161877364857734 = 660161874012280859 := by decide +kernel
theorem batch20 : (primeLogChunk47_160 ++ primeLogChunk47_161 ++ primeLogChunk47_162 ++ primeLogChunk47_163 ++ primeLogChunk47_164 ++ primeLogChunk47_165 ++ primeLogChunk47_166 ++ primeLogChunk47_167).foldl upperStep 660161874012280859 = 660161870989406596 := by decide +kernel
theorem batch21 : (primeLogChunk47_168 ++ primeLogChunk47_169 ++ primeLogChunk47_170 ++ primeLogChunk47_171 ++ primeLogChunk47_172 ++ primeLogChunk47_173 ++ primeLogChunk47_174 ++ primeLogChunk47_175).foldl upperStep 660161870989406596 = 660161868258802464 := by decide +kernel
theorem batch22 : (primeLogChunk47_176 ++ primeLogChunk47_177 ++ primeLogChunk47_178 ++ primeLogChunk47_179 ++ primeLogChunk47_180 ++ primeLogChunk47_181 ++ primeLogChunk47_182 ++ primeLogChunk47_183).foldl upperStep 660161868258802464 = 660161865771948060 := by decide +kernel
theorem batch23 : (primeLogChunk47_184 ++ primeLogChunk47_185 ++ primeLogChunk47_186 ++ primeLogChunk47_187 ++ primeLogChunk47_188 ++ primeLogChunk47_189 ++ primeLogChunk47_190 ++ primeLogChunk47_191).foldl upperStep 660161865771948060 = 660161863503851949 := by decide +kernel
end TwinBrunSieve.Certificate73
