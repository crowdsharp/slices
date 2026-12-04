import Pass73Floor
import BrunTitchmarsh.PrimeLogChunks47_32
import BrunTitchmarsh.PrimeLogChunks47_38
import BrunTitchmarsh.PrimeLogChunks47_39

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem lowBatch32 : (primeLogChunk47_256 ++ primeLogChunk47_257 ++ primeLogChunk47_258 ++ primeLogChunk47_259 ++ primeLogChunk47_260 ++ primeLogChunk47_261 ++ primeLogChunk47_262 ++ primeLogChunk47_263).foldl lowerStep 660161850734401494 = 660161849591149768 := by decide +kernel
theorem lowBatch33 : (primeLogChunk47_264 ++ primeLogChunk47_265 ++ primeLogChunk47_266 ++ primeLogChunk47_267 ++ primeLogChunk47_268 ++ primeLogChunk47_269 ++ primeLogChunk47_270 ++ primeLogChunk47_271).foldl lowerStep 660161849591149768 = 660161848521933594 := by decide +kernel
theorem lowBatch34 : (primeLogChunk47_272 ++ primeLogChunk47_273 ++ primeLogChunk47_274 ++ primeLogChunk47_275 ++ primeLogChunk47_276 ++ primeLogChunk47_277 ++ primeLogChunk47_278 ++ primeLogChunk47_279).foldl lowerStep 660161848521933594 = 660161847510932380 := by decide +kernel
theorem lowBatch35 : (primeLogChunk47_280 ++ primeLogChunk47_281 ++ primeLogChunk47_282 ++ primeLogChunk47_283 ++ primeLogChunk47_284 ++ primeLogChunk47_285 ++ primeLogChunk47_286 ++ primeLogChunk47_287).foldl lowerStep 660161847510932380 = 660161846573577774 := by decide +kernel
theorem lowBatch36 : (primeLogChunk47_288 ++ primeLogChunk47_289 ++ primeLogChunk47_290 ++ primeLogChunk47_291 ++ primeLogChunk47_292 ++ primeLogChunk47_293 ++ primeLogChunk47_294 ++ primeLogChunk47_295).foldl lowerStep 660161846573577774 = 660161845666569594 := by decide +kernel
theorem lowBatch37 : (primeLogChunk47_296 ++ primeLogChunk47_297 ++ primeLogChunk47_298 ++ primeLogChunk47_299 ++ primeLogChunk47_300 ++ primeLogChunk47_301 ++ primeLogChunk47_302 ++ primeLogChunk47_303).foldl lowerStep 660161845666569594 = 660161844817627278 := by decide +kernel
theorem lowBatch38 : (primeLogChunk47_304 ++ primeLogChunk47_305 ++ primeLogChunk47_306 ++ primeLogChunk47_307 ++ primeLogChunk47_308 ++ primeLogChunk47_309 ++ primeLogChunk47_310 ++ primeLogChunk47_311).foldl lowerStep 660161844817627278 = 660161844019078569 := by decide +kernel
theorem lowBatch39 : (primeLogChunk47_312 ++ primeLogChunk47_313 ++ primeLogChunk47_314 ++ primeLogChunk47_315 ++ primeLogChunk47_316 ++ primeLogChunk47_317 ++ primeLogChunk47_318 ++ primeLogChunk47_319).foldl lowerStep 660161844019078569 = 660161843264838252 := by decide +kernel
end TwinBrunSieve.Certificate73
