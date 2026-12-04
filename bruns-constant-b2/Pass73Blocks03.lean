import Pass73Fold
import BrunTitchmarsh.PrimeLogChunks47_24
import BrunTitchmarsh.PrimeLogChunks47_25
import BrunTitchmarsh.PrimeLogChunks47_26

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem batch24 : (primeLogChunk47_192 ++ primeLogChunk47_193 ++ primeLogChunk47_194 ++ primeLogChunk47_195 ++ primeLogChunk47_196 ++ primeLogChunk47_197 ++ primeLogChunk47_198 ++ primeLogChunk47_199).foldl upperStep 660161863503851949 = 660161861456367875 := by decide +kernel
theorem batch25 : (primeLogChunk47_200 ++ primeLogChunk47_201 ++ primeLogChunk47_202 ++ primeLogChunk47_203 ++ primeLogChunk47_204 ++ primeLogChunk47_205 ++ primeLogChunk47_206 ++ primeLogChunk47_207).foldl upperStep 660161861456367875 = 660161859540093374 := by decide +kernel
theorem batch26 : (primeLogChunk47_208 ++ primeLogChunk47_209 ++ primeLogChunk47_210 ++ primeLogChunk47_211 ++ primeLogChunk47_212 ++ primeLogChunk47_213 ++ primeLogChunk47_214 ++ primeLogChunk47_215).foldl upperStep 660161859540093374 = 660161857805762380 := by decide +kernel
theorem batch27 : (primeLogChunk47_216 ++ primeLogChunk47_217 ++ primeLogChunk47_218 ++ primeLogChunk47_219 ++ primeLogChunk47_220 ++ primeLogChunk47_221 ++ primeLogChunk47_222 ++ primeLogChunk47_223).foldl upperStep 660161857805762380 = 660161856179028600 := by decide +kernel
theorem batch28 : (primeLogChunk47_224 ++ primeLogChunk47_225 ++ primeLogChunk47_226 ++ primeLogChunk47_227 ++ primeLogChunk47_228 ++ primeLogChunk47_229 ++ primeLogChunk47_230 ++ primeLogChunk47_231).foldl upperStep 660161856179028600 = 660161854665746409 := by decide +kernel
theorem batch29 : (primeLogChunk47_232 ++ primeLogChunk47_233 ++ primeLogChunk47_234 ++ primeLogChunk47_235 ++ primeLogChunk47_236 ++ primeLogChunk47_237 ++ primeLogChunk47_238 ++ primeLogChunk47_239).foldl upperStep 660161854665746409 = 660161853247819533 := by decide +kernel
theorem batch30 : (primeLogChunk47_240 ++ primeLogChunk47_241 ++ primeLogChunk47_242 ++ primeLogChunk47_243 ++ primeLogChunk47_244 ++ primeLogChunk47_245 ++ primeLogChunk47_246 ++ primeLogChunk47_247).foldl upperStep 660161853247819533 = 660161851948279085 := by decide +kernel
theorem batch31 : (primeLogChunk47_248 ++ primeLogChunk47_249 ++ primeLogChunk47_250 ++ primeLogChunk47_251 ++ primeLogChunk47_252 ++ primeLogChunk47_253 ++ primeLogChunk47_254 ++ primeLogChunk47_255).foldl upperStep 660161851948279085 = 660161850734498809 := by decide +kernel
end TwinBrunSieve.Certificate73
