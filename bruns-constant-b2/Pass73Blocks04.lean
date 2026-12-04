import Pass73Fold
import BrunTitchmarsh.PrimeLogChunks47_32
import BrunTitchmarsh.PrimeLogChunks47_38
import BrunTitchmarsh.PrimeLogChunks47_39

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem batch32 : (primeLogChunk47_256 ++ primeLogChunk47_257 ++ primeLogChunk47_258 ++ primeLogChunk47_259 ++ primeLogChunk47_260 ++ primeLogChunk47_261 ++ primeLogChunk47_262 ++ primeLogChunk47_263).foldl upperStep 660161850734498809 = 660161849591249928 := by decide +kernel
theorem batch33 : (primeLogChunk47_264 ++ primeLogChunk47_265 ++ primeLogChunk47_266 ++ primeLogChunk47_267 ++ primeLogChunk47_268 ++ primeLogChunk47_269 ++ primeLogChunk47_270 ++ primeLogChunk47_271).foldl upperStep 660161849591249928 = 660161848522036584 := by decide +kernel
theorem batch34 : (primeLogChunk47_272 ++ primeLogChunk47_273 ++ primeLogChunk47_274 ++ primeLogChunk47_275 ++ primeLogChunk47_276 ++ primeLogChunk47_277 ++ primeLogChunk47_278 ++ primeLogChunk47_279).foldl upperStep 660161848522036584 = 660161847511038211 := by decide +kernel
theorem batch35 : (primeLogChunk47_280 ++ primeLogChunk47_281 ++ primeLogChunk47_282 ++ primeLogChunk47_283 ++ primeLogChunk47_284 ++ primeLogChunk47_285 ++ primeLogChunk47_286 ++ primeLogChunk47_287).foldl upperStep 660161847511038211 = 660161846573686395 := by decide +kernel
theorem batch36 : (primeLogChunk47_288 ++ primeLogChunk47_289 ++ primeLogChunk47_290 ++ primeLogChunk47_291 ++ primeLogChunk47_292 ++ primeLogChunk47_293 ++ primeLogChunk47_294 ++ primeLogChunk47_295).foldl upperStep 660161846573686395 = 660161845666681071 := by decide +kernel
theorem batch37 : (primeLogChunk47_296 ++ primeLogChunk47_297 ++ primeLogChunk47_298 ++ primeLogChunk47_299 ++ primeLogChunk47_300 ++ primeLogChunk47_301 ++ primeLogChunk47_302 ++ primeLogChunk47_303).foldl upperStep 660161845666681071 = 660161844817741579 := by decide +kernel
theorem batch38 : (primeLogChunk47_304 ++ primeLogChunk47_305 ++ primeLogChunk47_306 ++ primeLogChunk47_307 ++ primeLogChunk47_308 ++ primeLogChunk47_309 ++ primeLogChunk47_310 ++ primeLogChunk47_311).foldl upperStep 660161844817741579 = 660161844019195671 := by decide +kernel
theorem batch39 : (primeLogChunk47_312 ++ primeLogChunk47_313 ++ primeLogChunk47_314 ++ primeLogChunk47_315 ++ primeLogChunk47_316 ++ primeLogChunk47_317 ++ primeLogChunk47_318 ++ primeLogChunk47_319).foldl upperStep 660161844019195671 = 660161843264958141 := by decide +kernel
end TwinBrunSieve.Certificate73
