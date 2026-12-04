import Pass73Floor
import BrunTitchmarsh.PrimeLogChunks47_24
import BrunTitchmarsh.PrimeLogChunks47_25
import BrunTitchmarsh.PrimeLogChunks47_26

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem lowBatch24 : (primeLogChunk47_192 ++ primeLogChunk47_193 ++ primeLogChunk47_194 ++ primeLogChunk47_195 ++ primeLogChunk47_196 ++ primeLogChunk47_197 ++ primeLogChunk47_198 ++ primeLogChunk47_199).foldl lowerStep 660161863503777615 = 660161861456290672 := by decide +kernel
theorem lowBatch25 : (primeLogChunk47_200 ++ primeLogChunk47_201 ++ primeLogChunk47_202 ++ primeLogChunk47_203 ++ primeLogChunk47_204 ++ primeLogChunk47_205 ++ primeLogChunk47_206 ++ primeLogChunk47_207).foldl lowerStep 660161861456290672 = 660161859540013257 := by decide +kernel
theorem lowBatch26 : (primeLogChunk47_208 ++ primeLogChunk47_209 ++ primeLogChunk47_210 ++ primeLogChunk47_211 ++ primeLogChunk47_212 ++ primeLogChunk47_213 ++ primeLogChunk47_214 ++ primeLogChunk47_215).foldl lowerStep 660161859540013257 = 660161857805679412 := by decide +kernel
theorem lowBatch27 : (primeLogChunk47_216 ++ primeLogChunk47_217 ++ primeLogChunk47_218 ++ primeLogChunk47_219 ++ primeLogChunk47_220 ++ primeLogChunk47_221 ++ primeLogChunk47_222 ++ primeLogChunk47_223).foldl lowerStep 660161857805679412 = 660161856178942748 := by decide +kernel
theorem lowBatch28 : (primeLogChunk47_224 ++ primeLogChunk47_225 ++ primeLogChunk47_226 ++ primeLogChunk47_227 ++ primeLogChunk47_228 ++ primeLogChunk47_229 ++ primeLogChunk47_230 ++ primeLogChunk47_231).foldl lowerStep 660161856178942748 = 660161854665657673 := by decide +kernel
theorem lowBatch29 : (primeLogChunk47_232 ++ primeLogChunk47_233 ++ primeLogChunk47_234 ++ primeLogChunk47_235 ++ primeLogChunk47_236 ++ primeLogChunk47_237 ++ primeLogChunk47_238 ++ primeLogChunk47_239).foldl lowerStep 660161854665657673 = 660161853247727897 := by decide +kernel
theorem lowBatch30 : (primeLogChunk47_240 ++ primeLogChunk47_241 ++ primeLogChunk47_242 ++ primeLogChunk47_243 ++ primeLogChunk47_244 ++ primeLogChunk47_245 ++ primeLogChunk47_246 ++ primeLogChunk47_247).foldl lowerStep 660161853247727897 = 660161851948184606 := by decide +kernel
theorem lowBatch31 : (primeLogChunk47_248 ++ primeLogChunk47_249 ++ primeLogChunk47_250 ++ primeLogChunk47_251 ++ primeLogChunk47_252 ++ primeLogChunk47_253 ++ primeLogChunk47_254 ++ primeLogChunk47_255).foldl lowerStep 660161851948184606 = 660161850734401494 := by decide +kernel
end TwinBrunSieve.Certificate73
