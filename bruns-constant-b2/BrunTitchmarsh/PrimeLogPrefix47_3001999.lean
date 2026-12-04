import BrunTitchmarsh.PrimeLogPrefixSound47
import BrunTitchmarsh.PrimeLogChunks47_0
import BrunTitchmarsh.PrimeLogChunks47_1
import BrunTitchmarsh.PrimeLogChunks47_2
import BrunTitchmarsh.PrimeLogChunks47_3
import BrunTitchmarsh.PrimeLogChunks47_4
import BrunTitchmarsh.PrimeLogChunks47_5
import BrunTitchmarsh.PrimeLogChunks47_6
import BrunTitchmarsh.PrimeLogChunks47_7
import BrunTitchmarsh.PrimeLogChunks47_8
import BrunTitchmarsh.PrimeLogChunks47_9
import BrunTitchmarsh.PrimeLogChunks47_10
import BrunTitchmarsh.PrimeLogChunks47_11
import BrunTitchmarsh.PrimeLogChunks47_12
import BrunTitchmarsh.PrimeLogChunks47_13
import BrunTitchmarsh.PrimeLogChunks47_14
import BrunTitchmarsh.PrimeLogChunks47_15
import BrunTitchmarsh.PrimeLogChunks47_16
import BrunTitchmarsh.PrimeLogChunks47_17
import BrunTitchmarsh.PrimeLogChunks47_18
import BrunTitchmarsh.PrimeLogChunks47_19
import BrunTitchmarsh.PrimeLogChunks47_20
import BrunTitchmarsh.PrimeLogChunks47_21
import BrunTitchmarsh.PrimeLogChunks47_22
import BrunTitchmarsh.PrimeLogChunks47_23
import BrunTitchmarsh.PrimeLogChunks47_24
import BrunTitchmarsh.PrimeLogChunks47_25
import BrunTitchmarsh.PrimeLogChunks47_26
import BrunTitchmarsh.PrimeLogChunks47_32
import BrunTitchmarsh.PrimeLogChunks47_38
import BrunTitchmarsh.PrimeLogChunks47_39
import BrunTitchmarsh.PrimeLogChunks47_40
import BrunTitchmarsh.PrimeLogChunks47_41
import BrunTitchmarsh.PrimeLogChunks47_42
import BrunTitchmarsh.PrimeLogChunks47_43
import BrunTitchmarsh.PrimeLogChunks47_44
import BrunTitchmarsh.PrimeLogChunks47_45
import BrunTitchmarsh.PrimeLogChunks47_46
import BrunTitchmarsh.PrimeLogChunks47_47
import BrunTitchmarsh.PrimeLogChunks47_48
import BrunTitchmarsh.PrimeLogChunks47_49
import BrunTitchmarsh.PrimeLogChunks47_50
import BrunTitchmarsh.PrimeLogChunks47_51
import BrunTitchmarsh.PrimeLogChunks47_52
import BrunTitchmarsh.PrimeLogChunks47_53
import BrunTitchmarsh.PrimeLogChunks47_54
import BrunTitchmarsh.PrimeLogChunks47_55
import BrunTitchmarsh.PrimeLogChunks47_56
import BrunTitchmarsh.PrimeLogChunks47_57
import BrunTitchmarsh.PrimeLogChunks47_58
import BrunTitchmarsh.PrimeLogChunks47_59
import BrunTitchmarsh.PrimeLogChunks47_60
import BrunTitchmarsh.PrimeLogChunks47_61
import BrunTitchmarsh.PrimeLogChunks47_62
import BrunTitchmarsh.PrimeLogChunks47_63
import BrunTitchmarsh.PrimeLogChunks47_64
import BrunTitchmarsh.PrimeLogChunks47_65
import BrunTitchmarsh.PrimeLogChunks47_66
import BrunTitchmarsh.PrimeLogChunks47_67
import BrunTitchmarsh.PrimeLogChunks47_72
import BrunTitchmarsh.PrimeListAlignment47

namespace BrunTitchmarsh
open JacobsthalLean JacobsthalFormal
set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
attribute [local irreducible] primeLogTerm47 coprimeBasePrimes primePowerCorrection primeLogChunk47_0 primeLogChunk47_1 primeLogChunk47_2 primeLogChunk47_3 primeLogChunk47_4 primeLogChunk47_5 primeLogChunk47_6 primeLogChunk47_7 primeLogChunk47_8 primeLogChunk47_9 primeLogChunk47_10 primeLogChunk47_11 primeLogChunk47_12 primeLogChunk47_13 primeLogChunk47_14 primeLogChunk47_15 primeLogChunk47_16 primeLogChunk47_17 primeLogChunk47_18 primeLogChunk47_19 primeLogChunk47_20 primeLogChunk47_21 primeLogChunk47_22 primeLogChunk47_23 primeLogChunk47_24 primeLogChunk47_25 primeLogChunk47_26 primeLogChunk47_27 primeLogChunk47_28 primeLogChunk47_29 primeLogChunk47_30 primeLogChunk47_31 primeLogChunk47_32 primeLogChunk47_33 primeLogChunk47_34 primeLogChunk47_35 primeLogChunk47_36 primeLogChunk47_37 primeLogChunk47_38 primeLogChunk47_39 primeLogChunk47_40 primeLogChunk47_41 primeLogChunk47_42 primeLogChunk47_43 primeLogChunk47_44 primeLogChunk47_45 primeLogChunk47_46 primeLogChunk47_47 primeLogChunk47_48 primeLogChunk47_49 primeLogChunk47_50 primeLogChunk47_51 primeLogChunk47_52 primeLogChunk47_53 primeLogChunk47_54 primeLogChunk47_55 primeLogChunk47_56 primeLogChunk47_57 primeLogChunk47_58 primeLogChunk47_59 primeLogChunk47_60 primeLogChunk47_61 primeLogChunk47_62 primeLogChunk47_63 primeLogChunk47_64 primeLogChunk47_65 primeLogChunk47_66 primeLogChunk47_67 primeLogChunk47_68 primeLogChunk47_69 primeLogChunk47_70 primeLogChunk47_71 primeLogChunk47_72 primeLogChunk47_73 primeLogChunk47_74 primeLogChunk47_75 primeLogChunk47_76 primeLogChunk47_77 primeLogChunk47_78 primeLogChunk47_79 primeLogChunk47_80 primeLogChunk47_81 primeLogChunk47_82 primeLogChunk47_83 primeLogChunk47_84 primeLogChunk47_85 primeLogChunk47_86 primeLogChunk47_87 primeLogChunk47_88 primeLogChunk47_89 primeLogChunk47_90 primeLogChunk47_91 primeLogChunk47_92 primeLogChunk47_93 primeLogChunk47_94 primeLogChunk47_95 primeLogChunk47_96 primeLogChunk47_97 primeLogChunk47_98 primeLogChunk47_99 primeLogChunk47_100 primeLogChunk47_101 primeLogChunk47_102 primeLogChunk47_103 primeLogChunk47_104 primeLogChunk47_105 primeLogChunk47_106 primeLogChunk47_107 primeLogChunk47_108 primeLogChunk47_109 primeLogChunk47_110 primeLogChunk47_111 primeLogChunk47_112 primeLogChunk47_113 primeLogChunk47_114 primeLogChunk47_115 primeLogChunk47_116 primeLogChunk47_117 primeLogChunk47_118 primeLogChunk47_119 primeLogChunk47_120 primeLogChunk47_121 primeLogChunk47_122 primeLogChunk47_123 primeLogChunk47_124 primeLogChunk47_125 primeLogChunk47_126 primeLogChunk47_127 primeLogChunk47_128 primeLogChunk47_129 primeLogChunk47_130 primeLogChunk47_131 primeLogChunk47_132 primeLogChunk47_133 primeLogChunk47_134 primeLogChunk47_135 primeLogChunk47_136 primeLogChunk47_137 primeLogChunk47_138 primeLogChunk47_139 primeLogChunk47_140 primeLogChunk47_141 primeLogChunk47_142 primeLogChunk47_143 primeLogChunk47_144 primeLogChunk47_145 primeLogChunk47_146 primeLogChunk47_147 primeLogChunk47_148 primeLogChunk47_149 primeLogChunk47_150 primeLogChunk47_151 primeLogChunk47_152 primeLogChunk47_153 primeLogChunk47_154 primeLogChunk47_155 primeLogChunk47_156 primeLogChunk47_157 primeLogChunk47_158 primeLogChunk47_159 primeLogChunk47_160 primeLogChunk47_161 primeLogChunk47_162 primeLogChunk47_163 primeLogChunk47_164 primeLogChunk47_165 primeLogChunk47_166 primeLogChunk47_167 primeLogChunk47_168 primeLogChunk47_169 primeLogChunk47_170 primeLogChunk47_171 primeLogChunk47_172 primeLogChunk47_173 primeLogChunk47_174 primeLogChunk47_175 primeLogChunk47_176 primeLogChunk47_177 primeLogChunk47_178 primeLogChunk47_179 primeLogChunk47_180 primeLogChunk47_181 primeLogChunk47_182 primeLogChunk47_183 primeLogChunk47_184 primeLogChunk47_185 primeLogChunk47_186 primeLogChunk47_187 primeLogChunk47_188 primeLogChunk47_189 primeLogChunk47_190 primeLogChunk47_191 primeLogChunk47_192 primeLogChunk47_193 primeLogChunk47_194 primeLogChunk47_195 primeLogChunk47_196 primeLogChunk47_197 primeLogChunk47_198 primeLogChunk47_199 primeLogChunk47_200 primeLogChunk47_201 primeLogChunk47_202 primeLogChunk47_203 primeLogChunk47_204 primeLogChunk47_205 primeLogChunk47_206 primeLogChunk47_207 primeLogChunk47_208 primeLogChunk47_209 primeLogChunk47_210 primeLogChunk47_211 primeLogChunk47_212 primeLogChunk47_213 primeLogChunk47_214 primeLogChunk47_215 primeLogChunk47_216 primeLogChunk47_217 primeLogChunk47_218 primeLogChunk47_219 primeLogChunk47_220 primeLogChunk47_221 primeLogChunk47_222 primeLogChunk47_223 primeLogChunk47_224 primeLogChunk47_225 primeLogChunk47_226 primeLogChunk47_227 primeLogChunk47_228 primeLogChunk47_229 primeLogChunk47_230 primeLogChunk47_231 primeLogChunk47_232 primeLogChunk47_233 primeLogChunk47_234 primeLogChunk47_235 primeLogChunk47_236 primeLogChunk47_237 primeLogChunk47_238 primeLogChunk47_239 primeLogChunk47_240 primeLogChunk47_241 primeLogChunk47_242 primeLogChunk47_243 primeLogChunk47_244 primeLogChunk47_245 primeLogChunk47_246 primeLogChunk47_247 primeLogChunk47_248 primeLogChunk47_249 primeLogChunk47_250 primeLogChunk47_251 primeLogChunk47_252 primeLogChunk47_253 primeLogChunk47_254 primeLogChunk47_255 primeLogChunk47_256 primeLogChunk47_257 primeLogChunk47_258 primeLogChunk47_259 primeLogChunk47_260 primeLogChunk47_261 primeLogChunk47_262 primeLogChunk47_263 primeLogChunk47_264 primeLogChunk47_265 primeLogChunk47_266 primeLogChunk47_267 primeLogChunk47_268 primeLogChunk47_269 primeLogChunk47_270 primeLogChunk47_271 primeLogChunk47_272 primeLogChunk47_273 primeLogChunk47_274 primeLogChunk47_275 primeLogChunk47_276 primeLogChunk47_277 primeLogChunk47_278 primeLogChunk47_279 primeLogChunk47_280 primeLogChunk47_281 primeLogChunk47_282 primeLogChunk47_283 primeLogChunk47_284 primeLogChunk47_285 primeLogChunk47_286 primeLogChunk47_287 primeLogChunk47_288 primeLogChunk47_289 primeLogChunk47_290 primeLogChunk47_291 primeLogChunk47_292 primeLogChunk47_293 primeLogChunk47_294 primeLogChunk47_295 primeLogChunk47_296 primeLogChunk47_297 primeLogChunk47_298 primeLogChunk47_299 primeLogChunk47_300 primeLogChunk47_301 primeLogChunk47_302 primeLogChunk47_303 primeLogChunk47_304 primeLogChunk47_305 primeLogChunk47_306 primeLogChunk47_307 primeLogChunk47_308 primeLogChunk47_309 primeLogChunk47_310 primeLogChunk47_311 primeLogChunk47_312 primeLogChunk47_313 primeLogChunk47_314 primeLogChunk47_315 primeLogChunk47_316 primeLogChunk47_317 primeLogChunk47_318 primeLogChunk47_319 primeLogChunk47_320 primeLogChunk47_321 primeLogChunk47_322 primeLogChunk47_323 primeLogChunk47_324 primeLogChunk47_325 primeLogChunk47_326 primeLogChunk47_327 primeLogChunk47_328 primeLogChunk47_329 primeLogChunk47_330 primeLogChunk47_331 primeLogChunk47_332 primeLogChunk47_333 primeLogChunk47_334 primeLogChunk47_335 primeLogChunk47_336 primeLogChunk47_337 primeLogChunk47_338 primeLogChunk47_339 primeLogChunk47_340 primeLogChunk47_341 primeLogChunk47_342 primeLogChunk47_343 primeLogChunk47_344 primeLogChunk47_345 primeLogChunk47_346 primeLogChunk47_347 primeLogChunk47_348 primeLogChunk47_349 primeLogChunk47_350 primeLogChunk47_351 primeLogChunk47_352 primeLogChunk47_353 primeLogChunk47_354 primeLogChunk47_355 primeLogChunk47_356 primeLogChunk47_357 primeLogChunk47_358 primeLogChunk47_359 primeLogChunk47_360 primeLogChunk47_361 primeLogChunk47_362 primeLogChunk47_363 primeLogChunk47_364 primeLogChunk47_365 primeLogChunk47_366 primeLogChunk47_367 primeLogChunk47_368 primeLogChunk47_369 primeLogChunk47_370 primeLogChunk47_371 primeLogChunk47_372 primeLogChunk47_373 primeLogChunk47_374 primeLogChunk47_375 primeLogChunk47_376 primeLogChunk47_377 primeLogChunk47_378 primeLogChunk47_379 primeLogChunk47_380 primeLogChunk47_381 primeLogChunk47_382 primeLogChunk47_383 primeLogChunk47_384 primeLogChunk47_385 primeLogChunk47_386 primeLogChunk47_387 primeLogChunk47_388 primeLogChunk47_389 primeLogChunk47_390 primeLogChunk47_391 primeLogChunk47_392 primeLogChunk47_393 primeLogChunk47_394 primeLogChunk47_395 primeLogChunk47_396 primeLogChunk47_397 primeLogChunk47_398 primeLogChunk47_399 primeLogChunk47_400 primeLogChunk47_401 primeLogChunk47_402 primeLogChunk47_403 primeLogChunk47_404 primeLogChunk47_405 primeLogChunk47_406 primeLogChunk47_407 primeLogChunk47_408 primeLogChunk47_409 primeLogChunk47_410 primeLogChunk47_411 primeLogChunk47_412 primeLogChunk47_413 primeLogChunk47_414 primeLogChunk47_415 primeLogChunk47_416 primeLogChunk47_417 primeLogChunk47_418 primeLogChunk47_419 primeLogChunk47_420 primeLogChunk47_421 primeLogChunk47_422 primeLogChunk47_423 primeLogChunk47_424 primeLogChunk47_425 primeLogChunk47_426 primeLogChunk47_427 primeLogChunk47_428 primeLogChunk47_429 primeLogChunk47_430 primeLogChunk47_431 primeLogChunk47_432 primeLogChunk47_433 primeLogChunk47_434 primeLogChunk47_435 primeLogChunk47_436 primeLogChunk47_437 primeLogChunk47_438 primeLogChunk47_439 primeLogChunk47_440 primeLogChunk47_441 primeLogChunk47_442 primeLogChunk47_443 primeLogChunk47_444 primeLogChunk47_445 primeLogChunk47_446 primeLogChunk47_447 primeLogChunk47_448 primeLogChunk47_449 primeLogChunk47_450 primeLogChunk47_451 primeLogChunk47_452 primeLogChunk47_453 primeLogChunk47_454 primeLogChunk47_455 primeLogChunk47_456 primeLogChunk47_457 primeLogChunk47_458 primeLogChunk47_459 primeLogChunk47_460 primeLogChunk47_461 primeLogChunk47_462 primeLogChunk47_463 primeLogChunk47_464 primeLogChunk47_465 primeLogChunk47_466 primeLogChunk47_467 primeLogChunk47_468 primeLogChunk47_469 primeLogChunk47_470 primeLogChunk47_471 primeLogChunk47_472 primeLogChunk47_473 primeLogChunk47_474 primeLogChunk47_475 primeLogChunk47_476 primeLogChunk47_477 primeLogChunk47_478 primeLogChunk47_479 primeLogChunk47_480 primeLogChunk47_481 primeLogChunk47_482 primeLogChunk47_483 primeLogChunk47_484 primeLogChunk47_485 primeLogChunk47_486 primeLogChunk47_487 primeLogChunk47_488 primeLogChunk47_489 primeLogChunk47_490 primeLogChunk47_491 primeLogChunk47_492 primeLogChunk47_493 primeLogChunk47_494 primeLogChunk47_495 primeLogChunk47_496 primeLogChunk47_497 primeLogChunk47_498 primeLogChunk47_499 primeLogChunk47_500 primeLogChunk47_501 primeLogChunk47_502 primeLogChunk47_503 primeLogChunk47_504 primeLogChunk47_505 primeLogChunk47_506 primeLogChunk47_507 primeLogChunk47_508 primeLogChunk47_509 primeLogChunk47_510 primeLogChunk47_511 primeLogChunk47_512 primeLogChunk47_513 primeLogChunk47_514 primeLogChunk47_515 primeLogChunk47_516 primeLogChunk47_517 primeLogChunk47_518 primeLogChunk47_519 primeLogChunk47_520 primeLogChunk47_521 primeLogChunk47_522 primeLogChunk47_523 primeLogChunk47_524 primeLogChunk47_525 primeLogChunk47_526 primeLogChunk47_527 primeLogChunk47_528 primeLogChunk47_529 primeLogChunk47_530 primeLogChunk47_531 primeLogChunk47_532 primeLogChunk47_533 primeLogChunk47_534 primeLogChunk47_535 primeLogChunk47_536 primeLogChunk47_537 primeLogChunk47_538 primeLogChunk47_539 primeLogChunk47_540 primeLogChunk47_541 primeLogChunk47_542 primeLogChunk47_543 primeLogChunk47_544 primeLogChunk47_545 primeLogChunk47_546 primeLogChunk47_547 primeLogChunk47_548 primeLogChunk47_549 primeLogChunk47_550 primeLogChunk47_551 primeLogChunk47_552 primeLogChunk47_553 primeLogChunk47_554 primeLogChunk47_555 primeLogChunk47_556 primeLogChunk47_557 primeLogChunk47_558 primeLogChunk47_559 primeLogChunk47_560 primeLogChunk47_561 primeLogChunk47_562 primeLogChunk47_563 primeLogChunk47_564 primeLogChunk47_565 primeLogChunk47_566 primeLogChunk47_567 primeLogChunk47_568 primeLogChunk47_569 primeLogChunk47_570 primeLogChunk47_571 primeLogChunk47_572 primeLogChunk47_573 primeLogChunk47_574 primeLogChunk47_575 primeLogChunk47_576 primeLogChunk47_577 primeLogChunk47_578 primeLogChunk47_579 primeLogChunk47_580 primeLogChunk47_581 primeLogChunk47_582 primeLogChunk47_583 primeLogChunk47_584 primeLogChunk47_585 primeLogChunk47_586 primeLogChunk47_587 primeLogChunk47_588 primeLogChunk47_589 primeLogChunk47_590 primeLogChunk47_591 primeLogChunk47_592 primeLogChunk47_593 primeLogChunk47_594 primeLogChunk47_595 primeLogChunk47_596 primeLogChunk47_597 primeLogChunk47_598 primeLogChunk47_599 primeLogChunk47_600 primeLogChunk47_601 primeLogChunk47_602 primeLogChunk47_603
theorem primeLogChunkSound47_3001999_0 : Encloses primeLogChunkIv47_0 ((primeLogChunk47_0.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_0) (v := primeLogChunkIv47_0) (by
    have hall : primeLogChunk47_0.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_0
theorem primeLogChunkSound47_3001999_1 : Encloses primeLogChunkIv47_1 ((primeLogChunk47_1.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_1) (v := primeLogChunkIv47_1) (by
    have hall : primeLogChunk47_1.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_1
theorem primeLogChunkSound47_3001999_2 : Encloses primeLogChunkIv47_2 ((primeLogChunk47_2.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_2) (v := primeLogChunkIv47_2) (by
    have hall : primeLogChunk47_2.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_2
theorem primeLogChunkSound47_3001999_3 : Encloses primeLogChunkIv47_3 ((primeLogChunk47_3.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_3) (v := primeLogChunkIv47_3) (by
    have hall : primeLogChunk47_3.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_3
theorem primeLogChunkSound47_3001999_4 : Encloses primeLogChunkIv47_4 ((primeLogChunk47_4.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_4) (v := primeLogChunkIv47_4) (by
    have hall : primeLogChunk47_4.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_4
theorem primeLogChunkSound47_3001999_5 : Encloses primeLogChunkIv47_5 ((primeLogChunk47_5.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_5) (v := primeLogChunkIv47_5) (by
    have hall : primeLogChunk47_5.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_5
theorem primeLogChunkSound47_3001999_6 : Encloses primeLogChunkIv47_6 ((primeLogChunk47_6.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_6) (v := primeLogChunkIv47_6) (by
    have hall : primeLogChunk47_6.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_6
theorem primeLogChunkSound47_3001999_7 : Encloses primeLogChunkIv47_7 ((primeLogChunk47_7.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_7) (v := primeLogChunkIv47_7) (by
    have hall : primeLogChunk47_7.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_7

def primeLogGroup47_3001999_0 : List ℕ := primeLogChunk47_0 ++ primeLogChunk47_1 ++ primeLogChunk47_2 ++ primeLogChunk47_3 ++ primeLogChunk47_4 ++ primeLogChunk47_5 ++ primeLogChunk47_6 ++ primeLogChunk47_7
theorem primeLogGroupSound47_3001999_0 : Encloses (⟨755329525683998569,755329525684001587⟩ : NIV) ((primeLogGroup47_3001999_0.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_0 (primeLogSum47_append primeLogChunkSound47_3001999_1 (primeLogSum47_append primeLogChunkSound47_3001999_2 (primeLogSum47_append primeLogChunkSound47_3001999_3 (primeLogSum47_append primeLogChunkSound47_3001999_4 (primeLogSum47_append primeLogChunkSound47_3001999_5 (primeLogSum47_append primeLogChunkSound47_3001999_6 primeLogChunkSound47_3001999_7)))))))
  have hv : (NIV.add primeLogChunkIv47_0 (NIV.add primeLogChunkIv47_1 (NIV.add primeLogChunkIv47_2 (NIV.add primeLogChunkIv47_3 (NIV.add primeLogChunkIv47_4 (NIV.add primeLogChunkIv47_5 (NIV.add primeLogChunkIv47_6 primeLogChunkIv47_7))))))) = (⟨755329525683998569,755329525684001587⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_0, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_8 : Encloses primeLogChunkIv47_8 ((primeLogChunk47_8.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_8) (v := primeLogChunkIv47_8) (by
    have hall : primeLogChunk47_8.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_8
theorem primeLogChunkSound47_3001999_9 : Encloses primeLogChunkIv47_9 ((primeLogChunk47_9.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_9) (v := primeLogChunkIv47_9) (by
    have hall : primeLogChunk47_9.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_9
theorem primeLogChunkSound47_3001999_10 : Encloses primeLogChunkIv47_10 ((primeLogChunk47_10.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_10) (v := primeLogChunkIv47_10) (by
    have hall : primeLogChunk47_10.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_10
theorem primeLogChunkSound47_3001999_11 : Encloses primeLogChunkIv47_11 ((primeLogChunk47_11.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_11) (v := primeLogChunkIv47_11) (by
    have hall : primeLogChunk47_11.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_11
theorem primeLogChunkSound47_3001999_12 : Encloses primeLogChunkIv47_12 ((primeLogChunk47_12.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_12) (v := primeLogChunkIv47_12) (by
    have hall : primeLogChunk47_12.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_12
theorem primeLogChunkSound47_3001999_13 : Encloses primeLogChunkIv47_13 ((primeLogChunk47_13.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_13) (v := primeLogChunkIv47_13) (by
    have hall : primeLogChunk47_13.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_13
theorem primeLogChunkSound47_3001999_14 : Encloses primeLogChunkIv47_14 ((primeLogChunk47_14.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_14) (v := primeLogChunkIv47_14) (by
    have hall : primeLogChunk47_14.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_14
theorem primeLogChunkSound47_3001999_15 : Encloses primeLogChunkIv47_15 ((primeLogChunk47_15.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_15) (v := primeLogChunkIv47_15) (by
    have hall : primeLogChunk47_15.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_15

def primeLogGroup47_3001999_1 : List ℕ := primeLogChunk47_8 ++ primeLogChunk47_9 ++ primeLogChunk47_10 ++ primeLogChunk47_11 ++ primeLogChunk47_12 ++ primeLogChunk47_13 ++ primeLogChunk47_14 ++ primeLogChunk47_15
theorem primeLogGroupSound47_3001999_1 : Encloses (⟨22184218842133,22184218845865⟩ : NIV) ((primeLogGroup47_3001999_1.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_8 (primeLogSum47_append primeLogChunkSound47_3001999_9 (primeLogSum47_append primeLogChunkSound47_3001999_10 (primeLogSum47_append primeLogChunkSound47_3001999_11 (primeLogSum47_append primeLogChunkSound47_3001999_12 (primeLogSum47_append primeLogChunkSound47_3001999_13 (primeLogSum47_append primeLogChunkSound47_3001999_14 primeLogChunkSound47_3001999_15)))))))
  have hv : (NIV.add primeLogChunkIv47_8 (NIV.add primeLogChunkIv47_9 (NIV.add primeLogChunkIv47_10 (NIV.add primeLogChunkIv47_11 (NIV.add primeLogChunkIv47_12 (NIV.add primeLogChunkIv47_13 (NIV.add primeLogChunkIv47_14 primeLogChunkIv47_15))))))) = (⟨22184218842133,22184218845865⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_1, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_16 : Encloses primeLogChunkIv47_16 ((primeLogChunk47_16.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_16) (v := primeLogChunkIv47_16) (by
    have hall : primeLogChunk47_16.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_16
theorem primeLogChunkSound47_3001999_17 : Encloses primeLogChunkIv47_17 ((primeLogChunk47_17.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_17) (v := primeLogChunkIv47_17) (by
    have hall : primeLogChunk47_17.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_17
theorem primeLogChunkSound47_3001999_18 : Encloses primeLogChunkIv47_18 ((primeLogChunk47_18.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_18) (v := primeLogChunkIv47_18) (by
    have hall : primeLogChunk47_18.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_18
theorem primeLogChunkSound47_3001999_19 : Encloses primeLogChunkIv47_19 ((primeLogChunk47_19.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_19) (v := primeLogChunkIv47_19) (by
    have hall : primeLogChunk47_19.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_19
theorem primeLogChunkSound47_3001999_20 : Encloses primeLogChunkIv47_20 ((primeLogChunk47_20.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_20) (v := primeLogChunkIv47_20) (by
    have hall : primeLogChunk47_20.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_20
theorem primeLogChunkSound47_3001999_21 : Encloses primeLogChunkIv47_21 ((primeLogChunk47_21.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_21) (v := primeLogChunkIv47_21) (by
    have hall : primeLogChunk47_21.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_21
theorem primeLogChunkSound47_3001999_22 : Encloses primeLogChunkIv47_22 ((primeLogChunk47_22.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_22) (v := primeLogChunkIv47_22) (by
    have hall : primeLogChunk47_22.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_22
theorem primeLogChunkSound47_3001999_23 : Encloses primeLogChunkIv47_23 ((primeLogChunk47_23.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_23) (v := primeLogChunkIv47_23) (by
    have hall : primeLogChunk47_23.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_23

def primeLogGroup47_3001999_2 : List ℕ := primeLogChunk47_16 ++ primeLogChunk47_17 ++ primeLogChunk47_18 ++ primeLogChunk47_19 ++ primeLogChunk47_20 ++ primeLogChunk47_21 ++ primeLogChunk47_22 ++ primeLogChunk47_23
theorem primeLogGroupSound47_3001999_2 : Encloses (⟨5566471071684,5566471075197⟩ : NIV) ((primeLogGroup47_3001999_2.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_16 (primeLogSum47_append primeLogChunkSound47_3001999_17 (primeLogSum47_append primeLogChunkSound47_3001999_18 (primeLogSum47_append primeLogChunkSound47_3001999_19 (primeLogSum47_append primeLogChunkSound47_3001999_20 (primeLogSum47_append primeLogChunkSound47_3001999_21 (primeLogSum47_append primeLogChunkSound47_3001999_22 primeLogChunkSound47_3001999_23)))))))
  have hv : (NIV.add primeLogChunkIv47_16 (NIV.add primeLogChunkIv47_17 (NIV.add primeLogChunkIv47_18 (NIV.add primeLogChunkIv47_19 (NIV.add primeLogChunkIv47_20 (NIV.add primeLogChunkIv47_21 (NIV.add primeLogChunkIv47_22 primeLogChunkIv47_23))))))) = (⟨5566471071684,5566471075197⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_2, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_24 : Encloses primeLogChunkIv47_24 ((primeLogChunk47_24.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_24) (v := primeLogChunkIv47_24) (by
    have hall : primeLogChunk47_24.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_24
theorem primeLogChunkSound47_3001999_25 : Encloses primeLogChunkIv47_25 ((primeLogChunk47_25.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_25) (v := primeLogChunkIv47_25) (by
    have hall : primeLogChunk47_25.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_25
theorem primeLogChunkSound47_3001999_26 : Encloses primeLogChunkIv47_26 ((primeLogChunk47_26.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_26) (v := primeLogChunkIv47_26) (by
    have hall : primeLogChunk47_26.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_26
theorem primeLogChunkSound47_3001999_27 : Encloses primeLogChunkIv47_27 ((primeLogChunk47_27.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_27) (v := primeLogChunkIv47_27) (by
    have hall : primeLogChunk47_27.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_27
theorem primeLogChunkSound47_3001999_28 : Encloses primeLogChunkIv47_28 ((primeLogChunk47_28.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_28) (v := primeLogChunkIv47_28) (by
    have hall : primeLogChunk47_28.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_28
theorem primeLogChunkSound47_3001999_29 : Encloses primeLogChunkIv47_29 ((primeLogChunk47_29.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_29) (v := primeLogChunkIv47_29) (by
    have hall : primeLogChunk47_29.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_29
theorem primeLogChunkSound47_3001999_30 : Encloses primeLogChunkIv47_30 ((primeLogChunk47_30.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_30) (v := primeLogChunkIv47_30) (by
    have hall : primeLogChunk47_30.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_30
theorem primeLogChunkSound47_3001999_31 : Encloses primeLogChunkIv47_31 ((primeLogChunk47_31.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_31) (v := primeLogChunkIv47_31) (by
    have hall : primeLogChunk47_31.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_31

def primeLogGroup47_3001999_3 : List ℕ := primeLogChunk47_24 ++ primeLogChunk47_25 ++ primeLogChunk47_26 ++ primeLogChunk47_27 ++ primeLogChunk47_28 ++ primeLogChunk47_29 ++ primeLogChunk47_30 ++ primeLogChunk47_31
theorem primeLogGroupSound47_3001999_3 : Encloses (⟨2543917680660,2543917684070⟩ : NIV) ((primeLogGroup47_3001999_3.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_24 (primeLogSum47_append primeLogChunkSound47_3001999_25 (primeLogSum47_append primeLogChunkSound47_3001999_26 (primeLogSum47_append primeLogChunkSound47_3001999_27 (primeLogSum47_append primeLogChunkSound47_3001999_28 (primeLogSum47_append primeLogChunkSound47_3001999_29 (primeLogSum47_append primeLogChunkSound47_3001999_30 primeLogChunkSound47_3001999_31)))))))
  have hv : (NIV.add primeLogChunkIv47_24 (NIV.add primeLogChunkIv47_25 (NIV.add primeLogChunkIv47_26 (NIV.add primeLogChunkIv47_27 (NIV.add primeLogChunkIv47_28 (NIV.add primeLogChunkIv47_29 (NIV.add primeLogChunkIv47_30 primeLogChunkIv47_31))))))) = (⟨2543917680660,2543917684070⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_3, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_32 : Encloses primeLogChunkIv47_32 ((primeLogChunk47_32.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_32) (v := primeLogChunkIv47_32) (by
    have hall : primeLogChunk47_32.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_32
theorem primeLogChunkSound47_3001999_33 : Encloses primeLogChunkIv47_33 ((primeLogChunk47_33.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_33) (v := primeLogChunkIv47_33) (by
    have hall : primeLogChunk47_33.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_33
theorem primeLogChunkSound47_3001999_34 : Encloses primeLogChunkIv47_34 ((primeLogChunk47_34.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_34) (v := primeLogChunkIv47_34) (by
    have hall : primeLogChunk47_34.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_34
theorem primeLogChunkSound47_3001999_35 : Encloses primeLogChunkIv47_35 ((primeLogChunk47_35.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_35) (v := primeLogChunkIv47_35) (by
    have hall : primeLogChunk47_35.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_35
theorem primeLogChunkSound47_3001999_36 : Encloses primeLogChunkIv47_36 ((primeLogChunk47_36.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_36) (v := primeLogChunkIv47_36) (by
    have hall : primeLogChunk47_36.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_36
theorem primeLogChunkSound47_3001999_37 : Encloses primeLogChunkIv47_37 ((primeLogChunk47_37.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_37) (v := primeLogChunkIv47_37) (by
    have hall : primeLogChunk47_37.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_37
theorem primeLogChunkSound47_3001999_38 : Encloses primeLogChunkIv47_38 ((primeLogChunk47_38.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_38) (v := primeLogChunkIv47_38) (by
    have hall : primeLogChunk47_38.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_38
theorem primeLogChunkSound47_3001999_39 : Encloses primeLogChunkIv47_39 ((primeLogChunk47_39.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_39) (v := primeLogChunkIv47_39) (by
    have hall : primeLogChunk47_39.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_39

def primeLogGroup47_3001999_4 : List ℕ := primeLogChunk47_32 ++ primeLogChunk47_33 ++ primeLogChunk47_34 ++ primeLogChunk47_35 ++ primeLogChunk47_36 ++ primeLogChunk47_37 ++ primeLogChunk47_38 ++ primeLogChunk47_39
theorem primeLogGroupSound47_3001999_4 : Encloses (⟨1445154029322,1445154032628⟩ : NIV) ((primeLogGroup47_3001999_4.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_32 (primeLogSum47_append primeLogChunkSound47_3001999_33 (primeLogSum47_append primeLogChunkSound47_3001999_34 (primeLogSum47_append primeLogChunkSound47_3001999_35 (primeLogSum47_append primeLogChunkSound47_3001999_36 (primeLogSum47_append primeLogChunkSound47_3001999_37 (primeLogSum47_append primeLogChunkSound47_3001999_38 primeLogChunkSound47_3001999_39)))))))
  have hv : (NIV.add primeLogChunkIv47_32 (NIV.add primeLogChunkIv47_33 (NIV.add primeLogChunkIv47_34 (NIV.add primeLogChunkIv47_35 (NIV.add primeLogChunkIv47_36 (NIV.add primeLogChunkIv47_37 (NIV.add primeLogChunkIv47_38 primeLogChunkIv47_39))))))) = (⟨1445154029322,1445154032628⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_4, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_40 : Encloses primeLogChunkIv47_40 ((primeLogChunk47_40.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_40) (v := primeLogChunkIv47_40) (by
    have hall : primeLogChunk47_40.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_40
theorem primeLogChunkSound47_3001999_41 : Encloses primeLogChunkIv47_41 ((primeLogChunk47_41.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_41) (v := primeLogChunkIv47_41) (by
    have hall : primeLogChunk47_41.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_41
theorem primeLogChunkSound47_3001999_42 : Encloses primeLogChunkIv47_42 ((primeLogChunk47_42.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_42) (v := primeLogChunkIv47_42) (by
    have hall : primeLogChunk47_42.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_42
theorem primeLogChunkSound47_3001999_43 : Encloses primeLogChunkIv47_43 ((primeLogChunk47_43.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_43) (v := primeLogChunkIv47_43) (by
    have hall : primeLogChunk47_43.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_43
theorem primeLogChunkSound47_3001999_44 : Encloses primeLogChunkIv47_44 ((primeLogChunk47_44.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_44) (v := primeLogChunkIv47_44) (by
    have hall : primeLogChunk47_44.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_44
theorem primeLogChunkSound47_3001999_45 : Encloses primeLogChunkIv47_45 ((primeLogChunk47_45.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_45) (v := primeLogChunkIv47_45) (by
    have hall : primeLogChunk47_45.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_45
theorem primeLogChunkSound47_3001999_46 : Encloses primeLogChunkIv47_46 ((primeLogChunk47_46.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_46) (v := primeLogChunkIv47_46) (by
    have hall : primeLogChunk47_46.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_46
theorem primeLogChunkSound47_3001999_47 : Encloses primeLogChunkIv47_47 ((primeLogChunk47_47.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_47) (v := primeLogChunkIv47_47) (by
    have hall : primeLogChunk47_47.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_47

def primeLogGroup47_3001999_5 : List ℕ := primeLogChunk47_40 ++ primeLogChunk47_41 ++ primeLogChunk47_42 ++ primeLogChunk47_43 ++ primeLogChunk47_44 ++ primeLogChunk47_45 ++ primeLogChunk47_46 ++ primeLogChunk47_47
theorem primeLogGroupSound47_3001999_5 : Encloses (⟨945253727309,945253730587⟩ : NIV) ((primeLogGroup47_3001999_5.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_40 (primeLogSum47_append primeLogChunkSound47_3001999_41 (primeLogSum47_append primeLogChunkSound47_3001999_42 (primeLogSum47_append primeLogChunkSound47_3001999_43 (primeLogSum47_append primeLogChunkSound47_3001999_44 (primeLogSum47_append primeLogChunkSound47_3001999_45 (primeLogSum47_append primeLogChunkSound47_3001999_46 primeLogChunkSound47_3001999_47)))))))
  have hv : (NIV.add primeLogChunkIv47_40 (NIV.add primeLogChunkIv47_41 (NIV.add primeLogChunkIv47_42 (NIV.add primeLogChunkIv47_43 (NIV.add primeLogChunkIv47_44 (NIV.add primeLogChunkIv47_45 (NIV.add primeLogChunkIv47_46 primeLogChunkIv47_47))))))) = (⟨945253727309,945253730587⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_5, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_48 : Encloses primeLogChunkIv47_48 ((primeLogChunk47_48.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_48) (v := primeLogChunkIv47_48) (by
    have hall : primeLogChunk47_48.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_48
theorem primeLogChunkSound47_3001999_49 : Encloses primeLogChunkIv47_49 ((primeLogChunk47_49.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_49) (v := primeLogChunkIv47_49) (by
    have hall : primeLogChunk47_49.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_49
theorem primeLogChunkSound47_3001999_50 : Encloses primeLogChunkIv47_50 ((primeLogChunk47_50.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_50) (v := primeLogChunkIv47_50) (by
    have hall : primeLogChunk47_50.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_50
theorem primeLogChunkSound47_3001999_51 : Encloses primeLogChunkIv47_51 ((primeLogChunk47_51.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_51) (v := primeLogChunkIv47_51) (by
    have hall : primeLogChunk47_51.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_51
theorem primeLogChunkSound47_3001999_52 : Encloses primeLogChunkIv47_52 ((primeLogChunk47_52.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_52) (v := primeLogChunkIv47_52) (by
    have hall : primeLogChunk47_52.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_52
theorem primeLogChunkSound47_3001999_53 : Encloses primeLogChunkIv47_53 ((primeLogChunk47_53.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_53) (v := primeLogChunkIv47_53) (by
    have hall : primeLogChunk47_53.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_53
theorem primeLogChunkSound47_3001999_54 : Encloses primeLogChunkIv47_54 ((primeLogChunk47_54.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_54) (v := primeLogChunkIv47_54) (by
    have hall : primeLogChunk47_54.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_54
theorem primeLogChunkSound47_3001999_55 : Encloses primeLogChunkIv47_55 ((primeLogChunk47_55.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_55) (v := primeLogChunkIv47_55) (by
    have hall : primeLogChunk47_55.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_55

def primeLogGroup47_3001999_6 : List ℕ := primeLogChunk47_48 ++ primeLogChunk47_49 ++ primeLogChunk47_50 ++ primeLogChunk47_51 ++ primeLogChunk47_52 ++ primeLogChunk47_53 ++ primeLogChunk47_54 ++ primeLogChunk47_55
theorem primeLogGroupSound47_3001999_6 : Encloses (⟨657009139256,657009142464⟩ : NIV) ((primeLogGroup47_3001999_6.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_48 (primeLogSum47_append primeLogChunkSound47_3001999_49 (primeLogSum47_append primeLogChunkSound47_3001999_50 (primeLogSum47_append primeLogChunkSound47_3001999_51 (primeLogSum47_append primeLogChunkSound47_3001999_52 (primeLogSum47_append primeLogChunkSound47_3001999_53 (primeLogSum47_append primeLogChunkSound47_3001999_54 primeLogChunkSound47_3001999_55)))))))
  have hv : (NIV.add primeLogChunkIv47_48 (NIV.add primeLogChunkIv47_49 (NIV.add primeLogChunkIv47_50 (NIV.add primeLogChunkIv47_51 (NIV.add primeLogChunkIv47_52 (NIV.add primeLogChunkIv47_53 (NIV.add primeLogChunkIv47_54 primeLogChunkIv47_55))))))) = (⟨657009139256,657009142464⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_6, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_56 : Encloses primeLogChunkIv47_56 ((primeLogChunk47_56.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_56) (v := primeLogChunkIv47_56) (by
    have hall : primeLogChunk47_56.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_56
theorem primeLogChunkSound47_3001999_57 : Encloses primeLogChunkIv47_57 ((primeLogChunk47_57.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_57) (v := primeLogChunkIv47_57) (by
    have hall : primeLogChunk47_57.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_57
theorem primeLogChunkSound47_3001999_58 : Encloses primeLogChunkIv47_58 ((primeLogChunk47_58.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_58) (v := primeLogChunkIv47_58) (by
    have hall : primeLogChunk47_58.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_58
theorem primeLogChunkSound47_3001999_59 : Encloses primeLogChunkIv47_59 ((primeLogChunk47_59.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_59) (v := primeLogChunkIv47_59) (by
    have hall : primeLogChunk47_59.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_59
theorem primeLogChunkSound47_3001999_60 : Encloses primeLogChunkIv47_60 ((primeLogChunk47_60.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_60) (v := primeLogChunkIv47_60) (by
    have hall : primeLogChunk47_60.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_60
theorem primeLogChunkSound47_3001999_61 : Encloses primeLogChunkIv47_61 ((primeLogChunk47_61.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_61) (v := primeLogChunkIv47_61) (by
    have hall : primeLogChunk47_61.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_61
theorem primeLogChunkSound47_3001999_62 : Encloses primeLogChunkIv47_62 ((primeLogChunk47_62.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_62) (v := primeLogChunkIv47_62) (by
    have hall : primeLogChunk47_62.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_62
theorem primeLogChunkSound47_3001999_63 : Encloses primeLogChunkIv47_63 ((primeLogChunk47_63.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_63) (v := primeLogChunkIv47_63) (by
    have hall : primeLogChunk47_63.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_63

def primeLogGroup47_3001999_7 : List ℕ := primeLogChunk47_56 ++ primeLogChunk47_57 ++ primeLogChunk47_58 ++ primeLogChunk47_59 ++ primeLogChunk47_60 ++ primeLogChunk47_61 ++ primeLogChunk47_62 ++ primeLogChunk47_63
theorem primeLogGroupSound47_3001999_7 : Encloses (⟨431666242390,431666245160⟩ : NIV) ((primeLogGroup47_3001999_7.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_56 (primeLogSum47_append primeLogChunkSound47_3001999_57 (primeLogSum47_append primeLogChunkSound47_3001999_58 (primeLogSum47_append primeLogChunkSound47_3001999_59 (primeLogSum47_append primeLogChunkSound47_3001999_60 (primeLogSum47_append primeLogChunkSound47_3001999_61 (primeLogSum47_append primeLogChunkSound47_3001999_62 primeLogChunkSound47_3001999_63)))))))
  have hv : (NIV.add primeLogChunkIv47_56 (NIV.add primeLogChunkIv47_57 (NIV.add primeLogChunkIv47_58 (NIV.add primeLogChunkIv47_59 (NIV.add primeLogChunkIv47_60 (NIV.add primeLogChunkIv47_61 (NIV.add primeLogChunkIv47_62 primeLogChunkIv47_63))))))) = (⟨431666242390,431666245160⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_7, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_64 : Encloses primeLogChunkIv47_64 ((primeLogChunk47_64.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_64) (v := primeLogChunkIv47_64) (by
    have hall : primeLogChunk47_64.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_64
theorem primeLogChunkSound47_3001999_65 : Encloses primeLogChunkIv47_65 ((primeLogChunk47_65.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_65) (v := primeLogChunkIv47_65) (by
    have hall : primeLogChunk47_65.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_65
theorem primeLogChunkSound47_3001999_66 : Encloses primeLogChunkIv47_66 ((primeLogChunk47_66.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_66) (v := primeLogChunkIv47_66) (by
    have hall : primeLogChunk47_66.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_66
theorem primeLogChunkSound47_3001999_67 : Encloses primeLogChunkIv47_67 ((primeLogChunk47_67.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_67) (v := primeLogChunkIv47_67) (by
    have hall : primeLogChunk47_67.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_67
theorem primeLogChunkSound47_3001999_68 : Encloses primeLogChunkIv47_68 ((primeLogChunk47_68.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_68) (v := primeLogChunkIv47_68) (by
    have hall : primeLogChunk47_68.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_68
theorem primeLogChunkSound47_3001999_69 : Encloses primeLogChunkIv47_69 ((primeLogChunk47_69.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_69) (v := primeLogChunkIv47_69) (by
    have hall : primeLogChunk47_69.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_69
theorem primeLogChunkSound47_3001999_70 : Encloses primeLogChunkIv47_70 ((primeLogChunk47_70.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_70) (v := primeLogChunkIv47_70) (by
    have hall : primeLogChunk47_70.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_70
theorem primeLogChunkSound47_3001999_71 : Encloses primeLogChunkIv47_71 ((primeLogChunk47_71.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_71) (v := primeLogChunkIv47_71) (by
    have hall : primeLogChunk47_71.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_71

def primeLogGroup47_3001999_8 : List ℕ := primeLogChunk47_64 ++ primeLogChunk47_65 ++ primeLogChunk47_66 ++ primeLogChunk47_67 ++ primeLogChunk47_68 ++ primeLogChunk47_69 ++ primeLogChunk47_70 ++ primeLogChunk47_71
theorem primeLogGroupSound47_3001999_8 : Encloses (⟨390308785636,390308788814⟩ : NIV) ((primeLogGroup47_3001999_8.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_64 (primeLogSum47_append primeLogChunkSound47_3001999_65 (primeLogSum47_append primeLogChunkSound47_3001999_66 (primeLogSum47_append primeLogChunkSound47_3001999_67 (primeLogSum47_append primeLogChunkSound47_3001999_68 (primeLogSum47_append primeLogChunkSound47_3001999_69 (primeLogSum47_append primeLogChunkSound47_3001999_70 primeLogChunkSound47_3001999_71)))))))
  have hv : (NIV.add primeLogChunkIv47_64 (NIV.add primeLogChunkIv47_65 (NIV.add primeLogChunkIv47_66 (NIV.add primeLogChunkIv47_67 (NIV.add primeLogChunkIv47_68 (NIV.add primeLogChunkIv47_69 (NIV.add primeLogChunkIv47_70 primeLogChunkIv47_71))))))) = (⟨390308785636,390308788814⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_8, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_72 : Encloses primeLogChunkIv47_72 ((primeLogChunk47_72.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_72) (v := primeLogChunkIv47_72) (by
    have hall : primeLogChunk47_72.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_72
theorem primeLogChunkSound47_3001999_73 : Encloses primeLogChunkIv47_73 ((primeLogChunk47_73.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_73) (v := primeLogChunkIv47_73) (by
    have hall : primeLogChunk47_73.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_73
theorem primeLogChunkSound47_3001999_74 : Encloses primeLogChunkIv47_74 ((primeLogChunk47_74.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_74) (v := primeLogChunkIv47_74) (by
    have hall : primeLogChunk47_74.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_74
theorem primeLogChunkSound47_3001999_75 : Encloses primeLogChunkIv47_75 ((primeLogChunk47_75.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_75) (v := primeLogChunkIv47_75) (by
    have hall : primeLogChunk47_75.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_75
theorem primeLogChunkSound47_3001999_76 : Encloses primeLogChunkIv47_76 ((primeLogChunk47_76.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_76) (v := primeLogChunkIv47_76) (by
    have hall : primeLogChunk47_76.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_76
theorem primeLogChunkSound47_3001999_77 : Encloses primeLogChunkIv47_77 ((primeLogChunk47_77.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_77) (v := primeLogChunkIv47_77) (by
    have hall : primeLogChunk47_77.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_77
theorem primeLogChunkSound47_3001999_78 : Encloses primeLogChunkIv47_78 ((primeLogChunk47_78.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_78) (v := primeLogChunkIv47_78) (by
    have hall : primeLogChunk47_78.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_78
theorem primeLogChunkSound47_3001999_79 : Encloses primeLogChunkIv47_79 ((primeLogChunk47_79.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_79) (v := primeLogChunkIv47_79) (by
    have hall : primeLogChunk47_79.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_79

def primeLogGroup47_3001999_9 : List ℕ := primeLogChunk47_72 ++ primeLogChunk47_73 ++ primeLogChunk47_74 ++ primeLogChunk47_75 ++ primeLogChunk47_76 ++ primeLogChunk47_77 ++ primeLogChunk47_78 ++ primeLogChunk47_79
theorem primeLogGroupSound47_3001999_9 : Encloses (⟨304337735089,304337738194⟩ : NIV) ((primeLogGroup47_3001999_9.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_72 (primeLogSum47_append primeLogChunkSound47_3001999_73 (primeLogSum47_append primeLogChunkSound47_3001999_74 (primeLogSum47_append primeLogChunkSound47_3001999_75 (primeLogSum47_append primeLogChunkSound47_3001999_76 (primeLogSum47_append primeLogChunkSound47_3001999_77 (primeLogSum47_append primeLogChunkSound47_3001999_78 primeLogChunkSound47_3001999_79)))))))
  have hv : (NIV.add primeLogChunkIv47_72 (NIV.add primeLogChunkIv47_73 (NIV.add primeLogChunkIv47_74 (NIV.add primeLogChunkIv47_75 (NIV.add primeLogChunkIv47_76 (NIV.add primeLogChunkIv47_77 (NIV.add primeLogChunkIv47_78 primeLogChunkIv47_79))))))) = (⟨304337735089,304337738194⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_9, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_80 : Encloses primeLogChunkIv47_80 ((primeLogChunk47_80.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_80) (v := primeLogChunkIv47_80) (by
    have hall : primeLogChunk47_80.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_80
theorem primeLogChunkSound47_3001999_81 : Encloses primeLogChunkIv47_81 ((primeLogChunk47_81.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_81) (v := primeLogChunkIv47_81) (by
    have hall : primeLogChunk47_81.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_81
theorem primeLogChunkSound47_3001999_82 : Encloses primeLogChunkIv47_82 ((primeLogChunk47_82.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_82) (v := primeLogChunkIv47_82) (by
    have hall : primeLogChunk47_82.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_82
theorem primeLogChunkSound47_3001999_83 : Encloses primeLogChunkIv47_83 ((primeLogChunk47_83.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_83) (v := primeLogChunkIv47_83) (by
    have hall : primeLogChunk47_83.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_83
theorem primeLogChunkSound47_3001999_84 : Encloses primeLogChunkIv47_84 ((primeLogChunk47_84.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_84) (v := primeLogChunkIv47_84) (by
    have hall : primeLogChunk47_84.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_84
theorem primeLogChunkSound47_3001999_85 : Encloses primeLogChunkIv47_85 ((primeLogChunk47_85.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_85) (v := primeLogChunkIv47_85) (by
    have hall : primeLogChunk47_85.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_85
theorem primeLogChunkSound47_3001999_86 : Encloses primeLogChunkIv47_86 ((primeLogChunk47_86.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_86) (v := primeLogChunkIv47_86) (by
    have hall : primeLogChunk47_86.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_86
theorem primeLogChunkSound47_3001999_87 : Encloses primeLogChunkIv47_87 ((primeLogChunk47_87.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_87) (v := primeLogChunkIv47_87) (by
    have hall : primeLogChunk47_87.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_87

def primeLogGroup47_3001999_10 : List ℕ := primeLogChunk47_80 ++ primeLogChunk47_81 ++ primeLogChunk47_82 ++ primeLogChunk47_83 ++ primeLogChunk47_84 ++ primeLogChunk47_85 ++ primeLogChunk47_86 ++ primeLogChunk47_87
theorem primeLogGroupSound47_3001999_10 : Encloses (⟨247398550906,247398553996⟩ : NIV) ((primeLogGroup47_3001999_10.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_80 (primeLogSum47_append primeLogChunkSound47_3001999_81 (primeLogSum47_append primeLogChunkSound47_3001999_82 (primeLogSum47_append primeLogChunkSound47_3001999_83 (primeLogSum47_append primeLogChunkSound47_3001999_84 (primeLogSum47_append primeLogChunkSound47_3001999_85 (primeLogSum47_append primeLogChunkSound47_3001999_86 primeLogChunkSound47_3001999_87)))))))
  have hv : (NIV.add primeLogChunkIv47_80 (NIV.add primeLogChunkIv47_81 (NIV.add primeLogChunkIv47_82 (NIV.add primeLogChunkIv47_83 (NIV.add primeLogChunkIv47_84 (NIV.add primeLogChunkIv47_85 (NIV.add primeLogChunkIv47_86 primeLogChunkIv47_87))))))) = (⟨247398550906,247398553996⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_10, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_88 : Encloses primeLogChunkIv47_88 ((primeLogChunk47_88.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_88) (v := primeLogChunkIv47_88) (by
    have hall : primeLogChunk47_88.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_88
theorem primeLogChunkSound47_3001999_89 : Encloses primeLogChunkIv47_89 ((primeLogChunk47_89.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_89) (v := primeLogChunkIv47_89) (by
    have hall : primeLogChunk47_89.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_89
theorem primeLogChunkSound47_3001999_90 : Encloses primeLogChunkIv47_90 ((primeLogChunk47_90.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_90) (v := primeLogChunkIv47_90) (by
    have hall : primeLogChunk47_90.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_90
theorem primeLogChunkSound47_3001999_91 : Encloses primeLogChunkIv47_91 ((primeLogChunk47_91.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_91) (v := primeLogChunkIv47_91) (by
    have hall : primeLogChunk47_91.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_91
theorem primeLogChunkSound47_3001999_92 : Encloses primeLogChunkIv47_92 ((primeLogChunk47_92.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_92) (v := primeLogChunkIv47_92) (by
    have hall : primeLogChunk47_92.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_92
theorem primeLogChunkSound47_3001999_93 : Encloses primeLogChunkIv47_93 ((primeLogChunk47_93.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_93) (v := primeLogChunkIv47_93) (by
    have hall : primeLogChunk47_93.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_93
theorem primeLogChunkSound47_3001999_94 : Encloses primeLogChunkIv47_94 ((primeLogChunk47_94.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_94) (v := primeLogChunkIv47_94) (by
    have hall : primeLogChunk47_94.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_94
theorem primeLogChunkSound47_3001999_95 : Encloses primeLogChunkIv47_95 ((primeLogChunk47_95.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_95) (v := primeLogChunkIv47_95) (by
    have hall : primeLogChunk47_95.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_95

def primeLogGroup47_3001999_11 : List ℕ := primeLogChunk47_88 ++ primeLogChunk47_89 ++ primeLogChunk47_90 ++ primeLogChunk47_91 ++ primeLogChunk47_92 ++ primeLogChunk47_93 ++ primeLogChunk47_94 ++ primeLogChunk47_95
theorem primeLogGroupSound47_3001999_11 : Encloses (⟨204622934772,204622937838⟩ : NIV) ((primeLogGroup47_3001999_11.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_88 (primeLogSum47_append primeLogChunkSound47_3001999_89 (primeLogSum47_append primeLogChunkSound47_3001999_90 (primeLogSum47_append primeLogChunkSound47_3001999_91 (primeLogSum47_append primeLogChunkSound47_3001999_92 (primeLogSum47_append primeLogChunkSound47_3001999_93 (primeLogSum47_append primeLogChunkSound47_3001999_94 primeLogChunkSound47_3001999_95)))))))
  have hv : (NIV.add primeLogChunkIv47_88 (NIV.add primeLogChunkIv47_89 (NIV.add primeLogChunkIv47_90 (NIV.add primeLogChunkIv47_91 (NIV.add primeLogChunkIv47_92 (NIV.add primeLogChunkIv47_93 (NIV.add primeLogChunkIv47_94 primeLogChunkIv47_95))))))) = (⟨204622934772,204622937838⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_11, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_96 : Encloses primeLogChunkIv47_96 ((primeLogChunk47_96.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_96) (v := primeLogChunkIv47_96) (by
    have hall : primeLogChunk47_96.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_96
theorem primeLogChunkSound47_3001999_97 : Encloses primeLogChunkIv47_97 ((primeLogChunk47_97.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_97) (v := primeLogChunkIv47_97) (by
    have hall : primeLogChunk47_97.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_97
theorem primeLogChunkSound47_3001999_98 : Encloses primeLogChunkIv47_98 ((primeLogChunk47_98.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_98) (v := primeLogChunkIv47_98) (by
    have hall : primeLogChunk47_98.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_98
theorem primeLogChunkSound47_3001999_99 : Encloses primeLogChunkIv47_99 ((primeLogChunk47_99.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_99) (v := primeLogChunkIv47_99) (by
    have hall : primeLogChunk47_99.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_99
theorem primeLogChunkSound47_3001999_100 : Encloses primeLogChunkIv47_100 ((primeLogChunk47_100.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_100) (v := primeLogChunkIv47_100) (by
    have hall : primeLogChunk47_100.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_100
theorem primeLogChunkSound47_3001999_101 : Encloses primeLogChunkIv47_101 ((primeLogChunk47_101.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_101) (v := primeLogChunkIv47_101) (by
    have hall : primeLogChunk47_101.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_101
theorem primeLogChunkSound47_3001999_102 : Encloses primeLogChunkIv47_102 ((primeLogChunk47_102.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_102) (v := primeLogChunkIv47_102) (by
    have hall : primeLogChunk47_102.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_102
theorem primeLogChunkSound47_3001999_103 : Encloses primeLogChunkIv47_103 ((primeLogChunk47_103.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_103) (v := primeLogChunkIv47_103) (by
    have hall : primeLogChunk47_103.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_103

def primeLogGroup47_3001999_12 : List ℕ := primeLogChunk47_96 ++ primeLogChunk47_97 ++ primeLogChunk47_98 ++ primeLogChunk47_99 ++ primeLogChunk47_100 ++ primeLogChunk47_101 ++ primeLogChunk47_102 ++ primeLogChunk47_103
theorem primeLogGroupSound47_3001999_12 : Encloses (⟨174195366615,174195369702⟩ : NIV) ((primeLogGroup47_3001999_12.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_96 (primeLogSum47_append primeLogChunkSound47_3001999_97 (primeLogSum47_append primeLogChunkSound47_3001999_98 (primeLogSum47_append primeLogChunkSound47_3001999_99 (primeLogSum47_append primeLogChunkSound47_3001999_100 (primeLogSum47_append primeLogChunkSound47_3001999_101 (primeLogSum47_append primeLogChunkSound47_3001999_102 primeLogChunkSound47_3001999_103)))))))
  have hv : (NIV.add primeLogChunkIv47_96 (NIV.add primeLogChunkIv47_97 (NIV.add primeLogChunkIv47_98 (NIV.add primeLogChunkIv47_99 (NIV.add primeLogChunkIv47_100 (NIV.add primeLogChunkIv47_101 (NIV.add primeLogChunkIv47_102 primeLogChunkIv47_103))))))) = (⟨174195366615,174195369702⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_12, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_104 : Encloses primeLogChunkIv47_104 ((primeLogChunk47_104.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_104) (v := primeLogChunkIv47_104) (by
    have hall : primeLogChunk47_104.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_104
theorem primeLogChunkSound47_3001999_105 : Encloses primeLogChunkIv47_105 ((primeLogChunk47_105.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_105) (v := primeLogChunkIv47_105) (by
    have hall : primeLogChunk47_105.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_105
theorem primeLogChunkSound47_3001999_106 : Encloses primeLogChunkIv47_106 ((primeLogChunk47_106.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_106) (v := primeLogChunkIv47_106) (by
    have hall : primeLogChunk47_106.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_106
theorem primeLogChunkSound47_3001999_107 : Encloses primeLogChunkIv47_107 ((primeLogChunk47_107.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_107) (v := primeLogChunkIv47_107) (by
    have hall : primeLogChunk47_107.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_107
theorem primeLogChunkSound47_3001999_108 : Encloses primeLogChunkIv47_108 ((primeLogChunk47_108.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_108) (v := primeLogChunkIv47_108) (by
    have hall : primeLogChunk47_108.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_108
theorem primeLogChunkSound47_3001999_109 : Encloses primeLogChunkIv47_109 ((primeLogChunk47_109.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_109) (v := primeLogChunkIv47_109) (by
    have hall : primeLogChunk47_109.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_109
theorem primeLogChunkSound47_3001999_110 : Encloses primeLogChunkIv47_110 ((primeLogChunk47_110.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_110) (v := primeLogChunkIv47_110) (by
    have hall : primeLogChunk47_110.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_110
theorem primeLogChunkSound47_3001999_111 : Encloses primeLogChunkIv47_111 ((primeLogChunk47_111.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_111) (v := primeLogChunkIv47_111) (by
    have hall : primeLogChunk47_111.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_111

def primeLogGroup47_3001999_13 : List ℕ := primeLogChunk47_104 ++ primeLogChunk47_105 ++ primeLogChunk47_106 ++ primeLogChunk47_107 ++ primeLogChunk47_108 ++ primeLogChunk47_109 ++ primeLogChunk47_110 ++ primeLogChunk47_111
theorem primeLogGroupSound47_3001999_13 : Encloses (⟨146664758368,146664761399⟩ : NIV) ((primeLogGroup47_3001999_13.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_104 (primeLogSum47_append primeLogChunkSound47_3001999_105 (primeLogSum47_append primeLogChunkSound47_3001999_106 (primeLogSum47_append primeLogChunkSound47_3001999_107 (primeLogSum47_append primeLogChunkSound47_3001999_108 (primeLogSum47_append primeLogChunkSound47_3001999_109 (primeLogSum47_append primeLogChunkSound47_3001999_110 primeLogChunkSound47_3001999_111)))))))
  have hv : (NIV.add primeLogChunkIv47_104 (NIV.add primeLogChunkIv47_105 (NIV.add primeLogChunkIv47_106 (NIV.add primeLogChunkIv47_107 (NIV.add primeLogChunkIv47_108 (NIV.add primeLogChunkIv47_109 (NIV.add primeLogChunkIv47_110 primeLogChunkIv47_111))))))) = (⟨146664758368,146664761399⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_13, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_112 : Encloses primeLogChunkIv47_112 ((primeLogChunk47_112.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_112) (v := primeLogChunkIv47_112) (by
    have hall : primeLogChunk47_112.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_112
theorem primeLogChunkSound47_3001999_113 : Encloses primeLogChunkIv47_113 ((primeLogChunk47_113.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_113) (v := primeLogChunkIv47_113) (by
    have hall : primeLogChunk47_113.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_113
theorem primeLogChunkSound47_3001999_114 : Encloses primeLogChunkIv47_114 ((primeLogChunk47_114.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_114) (v := primeLogChunkIv47_114) (by
    have hall : primeLogChunk47_114.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_114
theorem primeLogChunkSound47_3001999_115 : Encloses primeLogChunkIv47_115 ((primeLogChunk47_115.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_115) (v := primeLogChunkIv47_115) (by
    have hall : primeLogChunk47_115.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_115
theorem primeLogChunkSound47_3001999_116 : Encloses primeLogChunkIv47_116 ((primeLogChunk47_116.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_116) (v := primeLogChunkIv47_116) (by
    have hall : primeLogChunk47_116.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_116
theorem primeLogChunkSound47_3001999_117 : Encloses primeLogChunkIv47_117 ((primeLogChunk47_117.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_117) (v := primeLogChunkIv47_117) (by
    have hall : primeLogChunk47_117.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_117
theorem primeLogChunkSound47_3001999_118 : Encloses primeLogChunkIv47_118 ((primeLogChunk47_118.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_118) (v := primeLogChunkIv47_118) (by
    have hall : primeLogChunk47_118.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_118
theorem primeLogChunkSound47_3001999_119 : Encloses primeLogChunkIv47_119 ((primeLogChunk47_119.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_119) (v := primeLogChunkIv47_119) (by
    have hall : primeLogChunk47_119.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_119

def primeLogGroup47_3001999_14 : List ℕ := primeLogChunk47_112 ++ primeLogChunk47_113 ++ primeLogChunk47_114 ++ primeLogChunk47_115 ++ primeLogChunk47_116 ++ primeLogChunk47_117 ++ primeLogChunk47_118 ++ primeLogChunk47_119
theorem primeLogGroupSound47_3001999_14 : Encloses (⟨126623581347,126623584365⟩ : NIV) ((primeLogGroup47_3001999_14.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_112 (primeLogSum47_append primeLogChunkSound47_3001999_113 (primeLogSum47_append primeLogChunkSound47_3001999_114 (primeLogSum47_append primeLogChunkSound47_3001999_115 (primeLogSum47_append primeLogChunkSound47_3001999_116 (primeLogSum47_append primeLogChunkSound47_3001999_117 (primeLogSum47_append primeLogChunkSound47_3001999_118 primeLogChunkSound47_3001999_119)))))))
  have hv : (NIV.add primeLogChunkIv47_112 (NIV.add primeLogChunkIv47_113 (NIV.add primeLogChunkIv47_114 (NIV.add primeLogChunkIv47_115 (NIV.add primeLogChunkIv47_116 (NIV.add primeLogChunkIv47_117 (NIV.add primeLogChunkIv47_118 primeLogChunkIv47_119))))))) = (⟨126623581347,126623584365⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_14, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_120 : Encloses primeLogChunkIv47_120 ((primeLogChunk47_120.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_120) (v := primeLogChunkIv47_120) (by
    have hall : primeLogChunk47_120.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_120
theorem primeLogChunkSound47_3001999_121 : Encloses primeLogChunkIv47_121 ((primeLogChunk47_121.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_121) (v := primeLogChunkIv47_121) (by
    have hall : primeLogChunk47_121.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_121
theorem primeLogChunkSound47_3001999_122 : Encloses primeLogChunkIv47_122 ((primeLogChunk47_122.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_122) (v := primeLogChunkIv47_122) (by
    have hall : primeLogChunk47_122.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_122
theorem primeLogChunkSound47_3001999_123 : Encloses primeLogChunkIv47_123 ((primeLogChunk47_123.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_123) (v := primeLogChunkIv47_123) (by
    have hall : primeLogChunk47_123.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_123
theorem primeLogChunkSound47_3001999_124 : Encloses primeLogChunkIv47_124 ((primeLogChunk47_124.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_124) (v := primeLogChunkIv47_124) (by
    have hall : primeLogChunk47_124.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_124
theorem primeLogChunkSound47_3001999_125 : Encloses primeLogChunkIv47_125 ((primeLogChunk47_125.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_125) (v := primeLogChunkIv47_125) (by
    have hall : primeLogChunk47_125.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_125
theorem primeLogChunkSound47_3001999_126 : Encloses primeLogChunkIv47_126 ((primeLogChunk47_126.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_126) (v := primeLogChunkIv47_126) (by
    have hall : primeLogChunk47_126.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_126
theorem primeLogChunkSound47_3001999_127 : Encloses primeLogChunkIv47_127 ((primeLogChunk47_127.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_127) (v := primeLogChunkIv47_127) (by
    have hall : primeLogChunk47_127.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_127

def primeLogGroup47_3001999_15 : List ℕ := primeLogChunk47_120 ++ primeLogChunk47_121 ++ primeLogChunk47_122 ++ primeLogChunk47_123 ++ primeLogChunk47_124 ++ primeLogChunk47_125 ++ primeLogChunk47_126 ++ primeLogChunk47_127
theorem primeLogGroupSound47_3001999_15 : Encloses (⟨110990933914,110990936933⟩ : NIV) ((primeLogGroup47_3001999_15.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_120 (primeLogSum47_append primeLogChunkSound47_3001999_121 (primeLogSum47_append primeLogChunkSound47_3001999_122 (primeLogSum47_append primeLogChunkSound47_3001999_123 (primeLogSum47_append primeLogChunkSound47_3001999_124 (primeLogSum47_append primeLogChunkSound47_3001999_125 (primeLogSum47_append primeLogChunkSound47_3001999_126 primeLogChunkSound47_3001999_127)))))))
  have hv : (NIV.add primeLogChunkIv47_120 (NIV.add primeLogChunkIv47_121 (NIV.add primeLogChunkIv47_122 (NIV.add primeLogChunkIv47_123 (NIV.add primeLogChunkIv47_124 (NIV.add primeLogChunkIv47_125 (NIV.add primeLogChunkIv47_126 primeLogChunkIv47_127))))))) = (⟨110990933914,110990936933⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_15, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_128 : Encloses primeLogChunkIv47_128 ((primeLogChunk47_128.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_128) (v := primeLogChunkIv47_128) (by
    have hall : primeLogChunk47_128.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_128
theorem primeLogChunkSound47_3001999_129 : Encloses primeLogChunkIv47_129 ((primeLogChunk47_129.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_129) (v := primeLogChunkIv47_129) (by
    have hall : primeLogChunk47_129.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_129
theorem primeLogChunkSound47_3001999_130 : Encloses primeLogChunkIv47_130 ((primeLogChunk47_130.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_130) (v := primeLogChunkIv47_130) (by
    have hall : primeLogChunk47_130.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_130
theorem primeLogChunkSound47_3001999_131 : Encloses primeLogChunkIv47_131 ((primeLogChunk47_131.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_131) (v := primeLogChunkIv47_131) (by
    have hall : primeLogChunk47_131.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_131
theorem primeLogChunkSound47_3001999_132 : Encloses primeLogChunkIv47_132 ((primeLogChunk47_132.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_132) (v := primeLogChunkIv47_132) (by
    have hall : primeLogChunk47_132.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_132
theorem primeLogChunkSound47_3001999_133 : Encloses primeLogChunkIv47_133 ((primeLogChunk47_133.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_133) (v := primeLogChunkIv47_133) (by
    have hall : primeLogChunk47_133.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_133
theorem primeLogChunkSound47_3001999_134 : Encloses primeLogChunkIv47_134 ((primeLogChunk47_134.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_134) (v := primeLogChunkIv47_134) (by
    have hall : primeLogChunk47_134.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_134
theorem primeLogChunkSound47_3001999_135 : Encloses primeLogChunkIv47_135 ((primeLogChunk47_135.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_135) (v := primeLogChunkIv47_135) (by
    have hall : primeLogChunk47_135.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_135

def primeLogGroup47_3001999_16 : List ℕ := primeLogChunk47_128 ++ primeLogChunk47_129 ++ primeLogChunk47_130 ++ primeLogChunk47_131 ++ primeLogChunk47_132 ++ primeLogChunk47_133 ++ primeLogChunk47_134 ++ primeLogChunk47_135
theorem primeLogGroupSound47_3001999_16 : Encloses (⟨96028841887,96028844845⟩ : NIV) ((primeLogGroup47_3001999_16.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_128 (primeLogSum47_append primeLogChunkSound47_3001999_129 (primeLogSum47_append primeLogChunkSound47_3001999_130 (primeLogSum47_append primeLogChunkSound47_3001999_131 (primeLogSum47_append primeLogChunkSound47_3001999_132 (primeLogSum47_append primeLogChunkSound47_3001999_133 (primeLogSum47_append primeLogChunkSound47_3001999_134 primeLogChunkSound47_3001999_135)))))))
  have hv : (NIV.add primeLogChunkIv47_128 (NIV.add primeLogChunkIv47_129 (NIV.add primeLogChunkIv47_130 (NIV.add primeLogChunkIv47_131 (NIV.add primeLogChunkIv47_132 (NIV.add primeLogChunkIv47_133 (NIV.add primeLogChunkIv47_134 primeLogChunkIv47_135))))))) = (⟨96028841887,96028844845⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_16, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_136 : Encloses primeLogChunkIv47_136 ((primeLogChunk47_136.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_136) (v := primeLogChunkIv47_136) (by
    have hall : primeLogChunk47_136.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_136
theorem primeLogChunkSound47_3001999_137 : Encloses primeLogChunkIv47_137 ((primeLogChunk47_137.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_137) (v := primeLogChunkIv47_137) (by
    have hall : primeLogChunk47_137.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_137
theorem primeLogChunkSound47_3001999_138 : Encloses primeLogChunkIv47_138 ((primeLogChunk47_138.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_138) (v := primeLogChunkIv47_138) (by
    have hall : primeLogChunk47_138.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_138
theorem primeLogChunkSound47_3001999_139 : Encloses primeLogChunkIv47_139 ((primeLogChunk47_139.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_139) (v := primeLogChunkIv47_139) (by
    have hall : primeLogChunk47_139.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_139
theorem primeLogChunkSound47_3001999_140 : Encloses primeLogChunkIv47_140 ((primeLogChunk47_140.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_140) (v := primeLogChunkIv47_140) (by
    have hall : primeLogChunk47_140.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_140
theorem primeLogChunkSound47_3001999_141 : Encloses primeLogChunkIv47_141 ((primeLogChunk47_141.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_141) (v := primeLogChunkIv47_141) (by
    have hall : primeLogChunk47_141.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_141
theorem primeLogChunkSound47_3001999_142 : Encloses primeLogChunkIv47_142 ((primeLogChunk47_142.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_142) (v := primeLogChunkIv47_142) (by
    have hall : primeLogChunk47_142.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_142
theorem primeLogChunkSound47_3001999_143 : Encloses primeLogChunkIv47_143 ((primeLogChunk47_143.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_143) (v := primeLogChunkIv47_143) (by
    have hall : primeLogChunk47_143.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_143

def primeLogGroup47_3001999_17 : List ℕ := primeLogChunk47_136 ++ primeLogChunk47_137 ++ primeLogChunk47_138 ++ primeLogChunk47_139 ++ primeLogChunk47_140 ++ primeLogChunk47_141 ++ primeLogChunk47_142 ++ primeLogChunk47_143
theorem primeLogGroupSound47_3001999_17 : Encloses (⟨85919471088,85919474060⟩ : NIV) ((primeLogGroup47_3001999_17.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_136 (primeLogSum47_append primeLogChunkSound47_3001999_137 (primeLogSum47_append primeLogChunkSound47_3001999_138 (primeLogSum47_append primeLogChunkSound47_3001999_139 (primeLogSum47_append primeLogChunkSound47_3001999_140 (primeLogSum47_append primeLogChunkSound47_3001999_141 (primeLogSum47_append primeLogChunkSound47_3001999_142 primeLogChunkSound47_3001999_143)))))))
  have hv : (NIV.add primeLogChunkIv47_136 (NIV.add primeLogChunkIv47_137 (NIV.add primeLogChunkIv47_138 (NIV.add primeLogChunkIv47_139 (NIV.add primeLogChunkIv47_140 (NIV.add primeLogChunkIv47_141 (NIV.add primeLogChunkIv47_142 primeLogChunkIv47_143))))))) = (⟨85919471088,85919474060⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_17, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_144 : Encloses primeLogChunkIv47_144 ((primeLogChunk47_144.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_144) (v := primeLogChunkIv47_144) (by
    have hall : primeLogChunk47_144.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_144
theorem primeLogChunkSound47_3001999_145 : Encloses primeLogChunkIv47_145 ((primeLogChunk47_145.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_145) (v := primeLogChunkIv47_145) (by
    have hall : primeLogChunk47_145.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_145
theorem primeLogChunkSound47_3001999_146 : Encloses primeLogChunkIv47_146 ((primeLogChunk47_146.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_146) (v := primeLogChunkIv47_146) (by
    have hall : primeLogChunk47_146.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_146
theorem primeLogChunkSound47_3001999_147 : Encloses primeLogChunkIv47_147 ((primeLogChunk47_147.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_147) (v := primeLogChunkIv47_147) (by
    have hall : primeLogChunk47_147.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_147
theorem primeLogChunkSound47_3001999_148 : Encloses primeLogChunkIv47_148 ((primeLogChunk47_148.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_148) (v := primeLogChunkIv47_148) (by
    have hall : primeLogChunk47_148.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_148
theorem primeLogChunkSound47_3001999_149 : Encloses primeLogChunkIv47_149 ((primeLogChunk47_149.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_149) (v := primeLogChunkIv47_149) (by
    have hall : primeLogChunk47_149.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_149
theorem primeLogChunkSound47_3001999_150 : Encloses primeLogChunkIv47_150 ((primeLogChunk47_150.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_150) (v := primeLogChunkIv47_150) (by
    have hall : primeLogChunk47_150.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_150
theorem primeLogChunkSound47_3001999_151 : Encloses primeLogChunkIv47_151 ((primeLogChunk47_151.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_151) (v := primeLogChunkIv47_151) (by
    have hall : primeLogChunk47_151.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_151

def primeLogGroup47_3001999_18 : List ℕ := primeLogChunk47_144 ++ primeLogChunk47_145 ++ primeLogChunk47_146 ++ primeLogChunk47_147 ++ primeLogChunk47_148 ++ primeLogChunk47_149 ++ primeLogChunk47_150 ++ primeLogChunk47_151
theorem primeLogGroupSound47_3001999_18 : Encloses (⟨77275742273,77275745256⟩ : NIV) ((primeLogGroup47_3001999_18.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_144 (primeLogSum47_append primeLogChunkSound47_3001999_145 (primeLogSum47_append primeLogChunkSound47_3001999_146 (primeLogSum47_append primeLogChunkSound47_3001999_147 (primeLogSum47_append primeLogChunkSound47_3001999_148 (primeLogSum47_append primeLogChunkSound47_3001999_149 (primeLogSum47_append primeLogChunkSound47_3001999_150 primeLogChunkSound47_3001999_151)))))))
  have hv : (NIV.add primeLogChunkIv47_144 (NIV.add primeLogChunkIv47_145 (NIV.add primeLogChunkIv47_146 (NIV.add primeLogChunkIv47_147 (NIV.add primeLogChunkIv47_148 (NIV.add primeLogChunkIv47_149 (NIV.add primeLogChunkIv47_150 primeLogChunkIv47_151))))))) = (⟨77275742273,77275745256⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_18, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_152 : Encloses primeLogChunkIv47_152 ((primeLogChunk47_152.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_152) (v := primeLogChunkIv47_152) (by
    have hall : primeLogChunk47_152.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_152
theorem primeLogChunkSound47_3001999_153 : Encloses primeLogChunkIv47_153 ((primeLogChunk47_153.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_153) (v := primeLogChunkIv47_153) (by
    have hall : primeLogChunk47_153.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_153
theorem primeLogChunkSound47_3001999_154 : Encloses primeLogChunkIv47_154 ((primeLogChunk47_154.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_154) (v := primeLogChunkIv47_154) (by
    have hall : primeLogChunk47_154.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_154
theorem primeLogChunkSound47_3001999_155 : Encloses primeLogChunkIv47_155 ((primeLogChunk47_155.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_155) (v := primeLogChunkIv47_155) (by
    have hall : primeLogChunk47_155.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_155
theorem primeLogChunkSound47_3001999_156 : Encloses primeLogChunkIv47_156 ((primeLogChunk47_156.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_156) (v := primeLogChunkIv47_156) (by
    have hall : primeLogChunk47_156.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_156
theorem primeLogChunkSound47_3001999_157 : Encloses primeLogChunkIv47_157 ((primeLogChunk47_157.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_157) (v := primeLogChunkIv47_157) (by
    have hall : primeLogChunk47_157.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_157
theorem primeLogChunkSound47_3001999_158 : Encloses primeLogChunkIv47_158 ((primeLogChunk47_158.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_158) (v := primeLogChunkIv47_158) (by
    have hall : primeLogChunk47_158.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_158
theorem primeLogChunkSound47_3001999_159 : Encloses primeLogChunkIv47_159 ((primeLogChunk47_159.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_159) (v := primeLogChunkIv47_159) (by
    have hall : primeLogChunk47_159.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_159

def primeLogGroup47_3001999_19 : List ℕ := primeLogChunk47_152 ++ primeLogChunk47_153 ++ primeLogChunk47_154 ++ primeLogChunk47_155 ++ primeLogChunk47_156 ++ primeLogChunk47_157 ++ primeLogChunk47_158 ++ primeLogChunk47_159
theorem primeLogGroupSound47_3001999_19 : Encloses (⟨68778703117,68778706065⟩ : NIV) ((primeLogGroup47_3001999_19.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_152 (primeLogSum47_append primeLogChunkSound47_3001999_153 (primeLogSum47_append primeLogChunkSound47_3001999_154 (primeLogSum47_append primeLogChunkSound47_3001999_155 (primeLogSum47_append primeLogChunkSound47_3001999_156 (primeLogSum47_append primeLogChunkSound47_3001999_157 (primeLogSum47_append primeLogChunkSound47_3001999_158 primeLogChunkSound47_3001999_159)))))))
  have hv : (NIV.add primeLogChunkIv47_152 (NIV.add primeLogChunkIv47_153 (NIV.add primeLogChunkIv47_154 (NIV.add primeLogChunkIv47_155 (NIV.add primeLogChunkIv47_156 (NIV.add primeLogChunkIv47_157 (NIV.add primeLogChunkIv47_158 primeLogChunkIv47_159))))))) = (⟨68778703117,68778706065⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_19, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_160 : Encloses primeLogChunkIv47_160 ((primeLogChunk47_160.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_160) (v := primeLogChunkIv47_160) (by
    have hall : primeLogChunk47_160.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_160
theorem primeLogChunkSound47_3001999_161 : Encloses primeLogChunkIv47_161 ((primeLogChunk47_161.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_161) (v := primeLogChunkIv47_161) (by
    have hall : primeLogChunk47_161.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_161
theorem primeLogChunkSound47_3001999_162 : Encloses primeLogChunkIv47_162 ((primeLogChunk47_162.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_162) (v := primeLogChunkIv47_162) (by
    have hall : primeLogChunk47_162.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_162
theorem primeLogChunkSound47_3001999_163 : Encloses primeLogChunkIv47_163 ((primeLogChunk47_163.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_163) (v := primeLogChunkIv47_163) (by
    have hall : primeLogChunk47_163.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_163
theorem primeLogChunkSound47_3001999_164 : Encloses primeLogChunkIv47_164 ((primeLogChunk47_164.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_164) (v := primeLogChunkIv47_164) (by
    have hall : primeLogChunk47_164.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_164
theorem primeLogChunkSound47_3001999_165 : Encloses primeLogChunkIv47_165 ((primeLogChunk47_165.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_165) (v := primeLogChunkIv47_165) (by
    have hall : primeLogChunk47_165.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_165
theorem primeLogChunkSound47_3001999_166 : Encloses primeLogChunkIv47_166 ((primeLogChunk47_166.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_166) (v := primeLogChunkIv47_166) (by
    have hall : primeLogChunk47_166.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_166
theorem primeLogChunkSound47_3001999_167 : Encloses primeLogChunkIv47_167 ((primeLogChunk47_167.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_167) (v := primeLogChunkIv47_167) (by
    have hall : primeLogChunk47_167.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_167

def primeLogGroup47_3001999_20 : List ℕ := primeLogChunk47_160 ++ primeLogChunk47_161 ++ primeLogChunk47_162 ++ primeLogChunk47_163 ++ primeLogChunk47_164 ++ primeLogChunk47_165 ++ primeLogChunk47_166 ++ primeLogChunk47_167
theorem primeLogGroupSound47_3001999_20 : Encloses (⟨62248016008,62248018951⟩ : NIV) ((primeLogGroup47_3001999_20.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_160 (primeLogSum47_append primeLogChunkSound47_3001999_161 (primeLogSum47_append primeLogChunkSound47_3001999_162 (primeLogSum47_append primeLogChunkSound47_3001999_163 (primeLogSum47_append primeLogChunkSound47_3001999_164 (primeLogSum47_append primeLogChunkSound47_3001999_165 (primeLogSum47_append primeLogChunkSound47_3001999_166 primeLogChunkSound47_3001999_167)))))))
  have hv : (NIV.add primeLogChunkIv47_160 (NIV.add primeLogChunkIv47_161 (NIV.add primeLogChunkIv47_162 (NIV.add primeLogChunkIv47_163 (NIV.add primeLogChunkIv47_164 (NIV.add primeLogChunkIv47_165 (NIV.add primeLogChunkIv47_166 primeLogChunkIv47_167))))))) = (⟨62248016008,62248018951⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_20, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_168 : Encloses primeLogChunkIv47_168 ((primeLogChunk47_168.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_168) (v := primeLogChunkIv47_168) (by
    have hall : primeLogChunk47_168.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_168
theorem primeLogChunkSound47_3001999_169 : Encloses primeLogChunkIv47_169 ((primeLogChunk47_169.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_169) (v := primeLogChunkIv47_169) (by
    have hall : primeLogChunk47_169.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_169
theorem primeLogChunkSound47_3001999_170 : Encloses primeLogChunkIv47_170 ((primeLogChunk47_170.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_170) (v := primeLogChunkIv47_170) (by
    have hall : primeLogChunk47_170.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_170
theorem primeLogChunkSound47_3001999_171 : Encloses primeLogChunkIv47_171 ((primeLogChunk47_171.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_171) (v := primeLogChunkIv47_171) (by
    have hall : primeLogChunk47_171.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_171
theorem primeLogChunkSound47_3001999_172 : Encloses primeLogChunkIv47_172 ((primeLogChunk47_172.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_172) (v := primeLogChunkIv47_172) (by
    have hall : primeLogChunk47_172.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_172
theorem primeLogChunkSound47_3001999_173 : Encloses primeLogChunkIv47_173 ((primeLogChunk47_173.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_173) (v := primeLogChunkIv47_173) (by
    have hall : primeLogChunk47_173.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_173
theorem primeLogChunkSound47_3001999_174 : Encloses primeLogChunkIv47_174 ((primeLogChunk47_174.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_174) (v := primeLogChunkIv47_174) (by
    have hall : primeLogChunk47_174.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_174
theorem primeLogChunkSound47_3001999_175 : Encloses primeLogChunkIv47_175 ((primeLogChunk47_175.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_175) (v := primeLogChunkIv47_175) (by
    have hall : primeLogChunk47_175.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_175

def primeLogGroup47_3001999_21 : List ℕ := primeLogChunk47_168 ++ primeLogChunk47_169 ++ primeLogChunk47_170 ++ primeLogChunk47_171 ++ primeLogChunk47_172 ++ primeLogChunk47_173 ++ primeLogChunk47_174 ++ primeLogChunk47_175
theorem primeLogGroupSound47_3001999_21 : Encloses (⟨56430708250,56430711180⟩ : NIV) ((primeLogGroup47_3001999_21.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_168 (primeLogSum47_append primeLogChunkSound47_3001999_169 (primeLogSum47_append primeLogChunkSound47_3001999_170 (primeLogSum47_append primeLogChunkSound47_3001999_171 (primeLogSum47_append primeLogChunkSound47_3001999_172 (primeLogSum47_append primeLogChunkSound47_3001999_173 (primeLogSum47_append primeLogChunkSound47_3001999_174 primeLogChunkSound47_3001999_175)))))))
  have hv : (NIV.add primeLogChunkIv47_168 (NIV.add primeLogChunkIv47_169 (NIV.add primeLogChunkIv47_170 (NIV.add primeLogChunkIv47_171 (NIV.add primeLogChunkIv47_172 (NIV.add primeLogChunkIv47_173 (NIV.add primeLogChunkIv47_174 primeLogChunkIv47_175))))))) = (⟨56430708250,56430711180⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_21, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_176 : Encloses primeLogChunkIv47_176 ((primeLogChunk47_176.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_176) (v := primeLogChunkIv47_176) (by
    have hall : primeLogChunk47_176.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_176
theorem primeLogChunkSound47_3001999_177 : Encloses primeLogChunkIv47_177 ((primeLogChunk47_177.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_177) (v := primeLogChunkIv47_177) (by
    have hall : primeLogChunk47_177.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_177
theorem primeLogChunkSound47_3001999_178 : Encloses primeLogChunkIv47_178 ((primeLogChunk47_178.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_178) (v := primeLogChunkIv47_178) (by
    have hall : primeLogChunk47_178.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_178
theorem primeLogChunkSound47_3001999_179 : Encloses primeLogChunkIv47_179 ((primeLogChunk47_179.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_179) (v := primeLogChunkIv47_179) (by
    have hall : primeLogChunk47_179.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_179
theorem primeLogChunkSound47_3001999_180 : Encloses primeLogChunkIv47_180 ((primeLogChunk47_180.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_180) (v := primeLogChunkIv47_180) (by
    have hall : primeLogChunk47_180.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_180
theorem primeLogChunkSound47_3001999_181 : Encloses primeLogChunkIv47_181 ((primeLogChunk47_181.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_181) (v := primeLogChunkIv47_181) (by
    have hall : primeLogChunk47_181.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_181
theorem primeLogChunkSound47_3001999_182 : Encloses primeLogChunkIv47_182 ((primeLogChunk47_182.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_182) (v := primeLogChunkIv47_182) (by
    have hall : primeLogChunk47_182.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_182
theorem primeLogChunkSound47_3001999_183 : Encloses primeLogChunkIv47_183 ((primeLogChunk47_183.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_183) (v := primeLogChunkIv47_183) (by
    have hall : primeLogChunk47_183.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_183

def primeLogGroup47_3001999_22 : List ℕ := primeLogChunk47_176 ++ primeLogChunk47_177 ++ primeLogChunk47_178 ++ primeLogChunk47_179 ++ primeLogChunk47_180 ++ primeLogChunk47_181 ++ primeLogChunk47_182 ++ primeLogChunk47_183
theorem primeLogGroupSound47_3001999_22 : Encloses (⟨51568283972,51568286900⟩ : NIV) ((primeLogGroup47_3001999_22.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_176 (primeLogSum47_append primeLogChunkSound47_3001999_177 (primeLogSum47_append primeLogChunkSound47_3001999_178 (primeLogSum47_append primeLogChunkSound47_3001999_179 (primeLogSum47_append primeLogChunkSound47_3001999_180 (primeLogSum47_append primeLogChunkSound47_3001999_181 (primeLogSum47_append primeLogChunkSound47_3001999_182 primeLogChunkSound47_3001999_183)))))))
  have hv : (NIV.add primeLogChunkIv47_176 (NIV.add primeLogChunkIv47_177 (NIV.add primeLogChunkIv47_178 (NIV.add primeLogChunkIv47_179 (NIV.add primeLogChunkIv47_180 (NIV.add primeLogChunkIv47_181 (NIV.add primeLogChunkIv47_182 primeLogChunkIv47_183))))))) = (⟨51568283972,51568286900⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_22, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_184 : Encloses primeLogChunkIv47_184 ((primeLogChunk47_184.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_184) (v := primeLogChunkIv47_184) (by
    have hall : primeLogChunk47_184.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_184
theorem primeLogChunkSound47_3001999_185 : Encloses primeLogChunkIv47_185 ((primeLogChunk47_185.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_185) (v := primeLogChunkIv47_185) (by
    have hall : primeLogChunk47_185.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_185
theorem primeLogChunkSound47_3001999_186 : Encloses primeLogChunkIv47_186 ((primeLogChunk47_186.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_186) (v := primeLogChunkIv47_186) (by
    have hall : primeLogChunk47_186.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_186
theorem primeLogChunkSound47_3001999_187 : Encloses primeLogChunkIv47_187 ((primeLogChunk47_187.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_187) (v := primeLogChunkIv47_187) (by
    have hall : primeLogChunk47_187.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_187
theorem primeLogChunkSound47_3001999_188 : Encloses primeLogChunkIv47_188 ((primeLogChunk47_188.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_188) (v := primeLogChunkIv47_188) (by
    have hall : primeLogChunk47_188.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_188
theorem primeLogChunkSound47_3001999_189 : Encloses primeLogChunkIv47_189 ((primeLogChunk47_189.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_189) (v := primeLogChunkIv47_189) (by
    have hall : primeLogChunk47_189.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_189
theorem primeLogChunkSound47_3001999_190 : Encloses primeLogChunkIv47_190 ((primeLogChunk47_190.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_190) (v := primeLogChunkIv47_190) (by
    have hall : primeLogChunk47_190.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_190
theorem primeLogChunkSound47_3001999_191 : Encloses primeLogChunkIv47_191 ((primeLogChunk47_191.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_191) (v := primeLogChunkIv47_191) (by
    have hall : primeLogChunk47_191.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_191

def primeLogGroup47_3001999_23 : List ℕ := primeLogChunk47_184 ++ primeLogChunk47_185 ++ primeLogChunk47_186 ++ primeLogChunk47_187 ++ primeLogChunk47_188 ++ primeLogChunk47_189 ++ primeLogChunk47_190 ++ primeLogChunk47_191
theorem primeLogGroupSound47_3001999_23 : Encloses (⟨47184975219,47184978138⟩ : NIV) ((primeLogGroup47_3001999_23.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_184 (primeLogSum47_append primeLogChunkSound47_3001999_185 (primeLogSum47_append primeLogChunkSound47_3001999_186 (primeLogSum47_append primeLogChunkSound47_3001999_187 (primeLogSum47_append primeLogChunkSound47_3001999_188 (primeLogSum47_append primeLogChunkSound47_3001999_189 (primeLogSum47_append primeLogChunkSound47_3001999_190 primeLogChunkSound47_3001999_191)))))))
  have hv : (NIV.add primeLogChunkIv47_184 (NIV.add primeLogChunkIv47_185 (NIV.add primeLogChunkIv47_186 (NIV.add primeLogChunkIv47_187 (NIV.add primeLogChunkIv47_188 (NIV.add primeLogChunkIv47_189 (NIV.add primeLogChunkIv47_190 primeLogChunkIv47_191))))))) = (⟨47184975219,47184978138⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_23, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_192 : Encloses primeLogChunkIv47_192 ((primeLogChunk47_192.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_192) (v := primeLogChunkIv47_192) (by
    have hall : primeLogChunk47_192.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_192
theorem primeLogChunkSound47_3001999_193 : Encloses primeLogChunkIv47_193 ((primeLogChunk47_193.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_193) (v := primeLogChunkIv47_193) (by
    have hall : primeLogChunk47_193.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_193
theorem primeLogChunkSound47_3001999_194 : Encloses primeLogChunkIv47_194 ((primeLogChunk47_194.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_194) (v := primeLogChunkIv47_194) (by
    have hall : primeLogChunk47_194.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_194
theorem primeLogChunkSound47_3001999_195 : Encloses primeLogChunkIv47_195 ((primeLogChunk47_195.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_195) (v := primeLogChunkIv47_195) (by
    have hall : primeLogChunk47_195.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_195
theorem primeLogChunkSound47_3001999_196 : Encloses primeLogChunkIv47_196 ((primeLogChunk47_196.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_196) (v := primeLogChunkIv47_196) (by
    have hall : primeLogChunk47_196.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_196
theorem primeLogChunkSound47_3001999_197 : Encloses primeLogChunkIv47_197 ((primeLogChunk47_197.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_197) (v := primeLogChunkIv47_197) (by
    have hall : primeLogChunk47_197.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_197
theorem primeLogChunkSound47_3001999_198 : Encloses primeLogChunkIv47_198 ((primeLogChunk47_198.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_198) (v := primeLogChunkIv47_198) (by
    have hall : primeLogChunk47_198.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_198
theorem primeLogChunkSound47_3001999_199 : Encloses primeLogChunkIv47_199 ((primeLogChunk47_199.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_199) (v := primeLogChunkIv47_199) (by
    have hall : primeLogChunk47_199.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_199

def primeLogGroup47_3001999_24 : List ℕ := primeLogChunk47_192 ++ primeLogChunk47_193 ++ primeLogChunk47_194 ++ primeLogChunk47_195 ++ primeLogChunk47_196 ++ primeLogChunk47_197 ++ primeLogChunk47_198 ++ primeLogChunk47_199
theorem primeLogGroupSound47_3001999_24 : Encloses (⟨42727351956,42727354825⟩ : NIV) ((primeLogGroup47_3001999_24.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_192 (primeLogSum47_append primeLogChunkSound47_3001999_193 (primeLogSum47_append primeLogChunkSound47_3001999_194 (primeLogSum47_append primeLogChunkSound47_3001999_195 (primeLogSum47_append primeLogChunkSound47_3001999_196 (primeLogSum47_append primeLogChunkSound47_3001999_197 (primeLogSum47_append primeLogChunkSound47_3001999_198 primeLogChunkSound47_3001999_199)))))))
  have hv : (NIV.add primeLogChunkIv47_192 (NIV.add primeLogChunkIv47_193 (NIV.add primeLogChunkIv47_194 (NIV.add primeLogChunkIv47_195 (NIV.add primeLogChunkIv47_196 (NIV.add primeLogChunkIv47_197 (NIV.add primeLogChunkIv47_198 primeLogChunkIv47_199))))))) = (⟨42727351956,42727354825⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_24, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_200 : Encloses primeLogChunkIv47_200 ((primeLogChunk47_200.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_200) (v := primeLogChunkIv47_200) (by
    have hall : primeLogChunk47_200.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_200
theorem primeLogChunkSound47_3001999_201 : Encloses primeLogChunkIv47_201 ((primeLogChunk47_201.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_201) (v := primeLogChunkIv47_201) (by
    have hall : primeLogChunk47_201.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_201
theorem primeLogChunkSound47_3001999_202 : Encloses primeLogChunkIv47_202 ((primeLogChunk47_202.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_202) (v := primeLogChunkIv47_202) (by
    have hall : primeLogChunk47_202.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_202
theorem primeLogChunkSound47_3001999_203 : Encloses primeLogChunkIv47_203 ((primeLogChunk47_203.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_203) (v := primeLogChunkIv47_203) (by
    have hall : primeLogChunk47_203.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_203
theorem primeLogChunkSound47_3001999_204 : Encloses primeLogChunkIv47_204 ((primeLogChunk47_204.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_204) (v := primeLogChunkIv47_204) (by
    have hall : primeLogChunk47_204.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_204
theorem primeLogChunkSound47_3001999_205 : Encloses primeLogChunkIv47_205 ((primeLogChunk47_205.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_205) (v := primeLogChunkIv47_205) (by
    have hall : primeLogChunk47_205.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_205
theorem primeLogChunkSound47_3001999_206 : Encloses primeLogChunkIv47_206 ((primeLogChunk47_206.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_206) (v := primeLogChunkIv47_206) (by
    have hall : primeLogChunk47_206.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_206
theorem primeLogChunkSound47_3001999_207 : Encloses primeLogChunkIv47_207 ((primeLogChunk47_207.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_207) (v := primeLogChunkIv47_207) (by
    have hall : primeLogChunk47_207.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_207

def primeLogGroup47_3001999_25 : List ℕ := primeLogChunk47_200 ++ primeLogChunk47_201 ++ primeLogChunk47_202 ++ primeLogChunk47_203 ++ primeLogChunk47_204 ++ primeLogChunk47_205 ++ primeLogChunk47_206 ++ primeLogChunk47_207
theorem primeLogGroupSound47_3001999_25 : Encloses (⟨40107986667,40107989581⟩ : NIV) ((primeLogGroup47_3001999_25.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_200 (primeLogSum47_append primeLogChunkSound47_3001999_201 (primeLogSum47_append primeLogChunkSound47_3001999_202 (primeLogSum47_append primeLogChunkSound47_3001999_203 (primeLogSum47_append primeLogChunkSound47_3001999_204 (primeLogSum47_append primeLogChunkSound47_3001999_205 (primeLogSum47_append primeLogChunkSound47_3001999_206 primeLogChunkSound47_3001999_207)))))))
  have hv : (NIV.add primeLogChunkIv47_200 (NIV.add primeLogChunkIv47_201 (NIV.add primeLogChunkIv47_202 (NIV.add primeLogChunkIv47_203 (NIV.add primeLogChunkIv47_204 (NIV.add primeLogChunkIv47_205 (NIV.add primeLogChunkIv47_206 primeLogChunkIv47_207))))))) = (⟨40107986667,40107989581⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_25, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_208 : Encloses primeLogChunkIv47_208 ((primeLogChunk47_208.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_208) (v := primeLogChunkIv47_208) (by
    have hall : primeLogChunk47_208.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_208
theorem primeLogChunkSound47_3001999_209 : Encloses primeLogChunkIv47_209 ((primeLogChunk47_209.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_209) (v := primeLogChunkIv47_209) (by
    have hall : primeLogChunk47_209.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_209
theorem primeLogChunkSound47_3001999_210 : Encloses primeLogChunkIv47_210 ((primeLogChunk47_210.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_210) (v := primeLogChunkIv47_210) (by
    have hall : primeLogChunk47_210.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_210
theorem primeLogChunkSound47_3001999_211 : Encloses primeLogChunkIv47_211 ((primeLogChunk47_211.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_211) (v := primeLogChunkIv47_211) (by
    have hall : primeLogChunk47_211.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_211
theorem primeLogChunkSound47_3001999_212 : Encloses primeLogChunkIv47_212 ((primeLogChunk47_212.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_212) (v := primeLogChunkIv47_212) (by
    have hall : primeLogChunk47_212.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_212
theorem primeLogChunkSound47_3001999_213 : Encloses primeLogChunkIv47_213 ((primeLogChunk47_213.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_213) (v := primeLogChunkIv47_213) (by
    have hall : primeLogChunk47_213.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_213
theorem primeLogChunkSound47_3001999_214 : Encloses primeLogChunkIv47_214 ((primeLogChunk47_214.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_214) (v := primeLogChunkIv47_214) (by
    have hall : primeLogChunk47_214.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_214
theorem primeLogChunkSound47_3001999_215 : Encloses primeLogChunkIv47_215 ((primeLogChunk47_215.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_215) (v := primeLogChunkIv47_215) (by
    have hall : primeLogChunk47_215.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_215

def primeLogGroup47_3001999_26 : List ℕ := primeLogChunk47_208 ++ primeLogChunk47_209 ++ primeLogChunk47_210 ++ primeLogChunk47_211 ++ primeLogChunk47_212 ++ primeLogChunk47_213 ++ primeLogChunk47_214 ++ primeLogChunk47_215
theorem primeLogGroupSound47_3001999_26 : Encloses (⟨36402234197,36402237048⟩ : NIV) ((primeLogGroup47_3001999_26.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_208 (primeLogSum47_append primeLogChunkSound47_3001999_209 (primeLogSum47_append primeLogChunkSound47_3001999_210 (primeLogSum47_append primeLogChunkSound47_3001999_211 (primeLogSum47_append primeLogChunkSound47_3001999_212 (primeLogSum47_append primeLogChunkSound47_3001999_213 (primeLogSum47_append primeLogChunkSound47_3001999_214 primeLogChunkSound47_3001999_215)))))))
  have hv : (NIV.add primeLogChunkIv47_208 (NIV.add primeLogChunkIv47_209 (NIV.add primeLogChunkIv47_210 (NIV.add primeLogChunkIv47_211 (NIV.add primeLogChunkIv47_212 (NIV.add primeLogChunkIv47_213 (NIV.add primeLogChunkIv47_214 primeLogChunkIv47_215))))))) = (⟨36402234197,36402237048⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_26, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_216 : Encloses primeLogChunkIv47_216 ((primeLogChunk47_216.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_216) (v := primeLogChunkIv47_216) (by
    have hall : primeLogChunk47_216.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_216
theorem primeLogChunkSound47_3001999_217 : Encloses primeLogChunkIv47_217 ((primeLogChunk47_217.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_217) (v := primeLogChunkIv47_217) (by
    have hall : primeLogChunk47_217.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_217
theorem primeLogChunkSound47_3001999_218 : Encloses primeLogChunkIv47_218 ((primeLogChunk47_218.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_218) (v := primeLogChunkIv47_218) (by
    have hall : primeLogChunk47_218.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_218
theorem primeLogChunkSound47_3001999_219 : Encloses primeLogChunkIv47_219 ((primeLogChunk47_219.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_219) (v := primeLogChunkIv47_219) (by
    have hall : primeLogChunk47_219.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_219
theorem primeLogChunkSound47_3001999_220 : Encloses primeLogChunkIv47_220 ((primeLogChunk47_220.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_220) (v := primeLogChunkIv47_220) (by
    have hall : primeLogChunk47_220.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_220
theorem primeLogChunkSound47_3001999_221 : Encloses primeLogChunkIv47_221 ((primeLogChunk47_221.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_221) (v := primeLogChunkIv47_221) (by
    have hall : primeLogChunk47_221.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_221
theorem primeLogChunkSound47_3001999_222 : Encloses primeLogChunkIv47_222 ((primeLogChunk47_222.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_222) (v := primeLogChunkIv47_222) (by
    have hall : primeLogChunk47_222.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_222
theorem primeLogChunkSound47_3001999_223 : Encloses primeLogChunkIv47_223 ((primeLogChunk47_223.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_223) (v := primeLogChunkIv47_223) (by
    have hall : primeLogChunk47_223.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_223

def primeLogGroup47_3001999_27 : List ℕ := primeLogChunk47_216 ++ primeLogChunk47_217 ++ primeLogChunk47_218 ++ primeLogChunk47_219 ++ primeLogChunk47_220 ++ primeLogChunk47_221 ++ primeLogChunk47_222 ++ primeLogChunk47_223
theorem primeLogGroupSound47_3001999_27 : Encloses (⟨34236971910,34236974794⟩ : NIV) ((primeLogGroup47_3001999_27.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_216 (primeLogSum47_append primeLogChunkSound47_3001999_217 (primeLogSum47_append primeLogChunkSound47_3001999_218 (primeLogSum47_append primeLogChunkSound47_3001999_219 (primeLogSum47_append primeLogChunkSound47_3001999_220 (primeLogSum47_append primeLogChunkSound47_3001999_221 (primeLogSum47_append primeLogChunkSound47_3001999_222 primeLogChunkSound47_3001999_223)))))))
  have hv : (NIV.add primeLogChunkIv47_216 (NIV.add primeLogChunkIv47_217 (NIV.add primeLogChunkIv47_218 (NIV.add primeLogChunkIv47_219 (NIV.add primeLogChunkIv47_220 (NIV.add primeLogChunkIv47_221 (NIV.add primeLogChunkIv47_222 primeLogChunkIv47_223))))))) = (⟨34236971910,34236974794⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_27, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_224 : Encloses primeLogChunkIv47_224 ((primeLogChunk47_224.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_224) (v := primeLogChunkIv47_224) (by
    have hall : primeLogChunk47_224.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_224
theorem primeLogChunkSound47_3001999_225 : Encloses primeLogChunkIv47_225 ((primeLogChunk47_225.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_225) (v := primeLogChunkIv47_225) (by
    have hall : primeLogChunk47_225.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_225
theorem primeLogChunkSound47_3001999_226 : Encloses primeLogChunkIv47_226 ((primeLogChunk47_226.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_226) (v := primeLogChunkIv47_226) (by
    have hall : primeLogChunk47_226.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_226
theorem primeLogChunkSound47_3001999_227 : Encloses primeLogChunkIv47_227 ((primeLogChunk47_227.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_227) (v := primeLogChunkIv47_227) (by
    have hall : primeLogChunk47_227.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_227
theorem primeLogChunkSound47_3001999_228 : Encloses primeLogChunkIv47_228 ((primeLogChunk47_228.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_228) (v := primeLogChunkIv47_228) (by
    have hall : primeLogChunk47_228.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_228
theorem primeLogChunkSound47_3001999_229 : Encloses primeLogChunkIv47_229 ((primeLogChunk47_229.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_229) (v := primeLogChunkIv47_229) (by
    have hall : primeLogChunk47_229.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_229
theorem primeLogChunkSound47_3001999_230 : Encloses primeLogChunkIv47_230 ((primeLogChunk47_230.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_230) (v := primeLogChunkIv47_230) (by
    have hall : primeLogChunk47_230.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_230
theorem primeLogChunkSound47_3001999_231 : Encloses primeLogChunkIv47_231 ((primeLogChunk47_231.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_231) (v := primeLogChunkIv47_231) (by
    have hall : primeLogChunk47_231.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_231

def primeLogGroup47_3001999_28 : List ℕ := primeLogChunk47_224 ++ primeLogChunk47_225 ++ primeLogChunk47_226 ++ primeLogChunk47_227 ++ primeLogChunk47_228 ++ primeLogChunk47_229 ++ primeLogChunk47_230 ++ primeLogChunk47_231
theorem primeLogGroupSound47_3001999_28 : Encloses (⟨31932094971,31932097855⟩ : NIV) ((primeLogGroup47_3001999_28.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_224 (primeLogSum47_append primeLogChunkSound47_3001999_225 (primeLogSum47_append primeLogChunkSound47_3001999_226 (primeLogSum47_append primeLogChunkSound47_3001999_227 (primeLogSum47_append primeLogChunkSound47_3001999_228 (primeLogSum47_append primeLogChunkSound47_3001999_229 (primeLogSum47_append primeLogChunkSound47_3001999_230 primeLogChunkSound47_3001999_231)))))))
  have hv : (NIV.add primeLogChunkIv47_224 (NIV.add primeLogChunkIv47_225 (NIV.add primeLogChunkIv47_226 (NIV.add primeLogChunkIv47_227 (NIV.add primeLogChunkIv47_228 (NIV.add primeLogChunkIv47_229 (NIV.add primeLogChunkIv47_230 primeLogChunkIv47_231))))))) = (⟨31932094971,31932097855⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_28, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_232 : Encloses primeLogChunkIv47_232 ((primeLogChunk47_232.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_232) (v := primeLogChunkIv47_232) (by
    have hall : primeLogChunk47_232.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_232
theorem primeLogChunkSound47_3001999_233 : Encloses primeLogChunkIv47_233 ((primeLogChunk47_233.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_233) (v := primeLogChunkIv47_233) (by
    have hall : primeLogChunk47_233.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_233
theorem primeLogChunkSound47_3001999_234 : Encloses primeLogChunkIv47_234 ((primeLogChunk47_234.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_234) (v := primeLogChunkIv47_234) (by
    have hall : primeLogChunk47_234.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_234
theorem primeLogChunkSound47_3001999_235 : Encloses primeLogChunkIv47_235 ((primeLogChunk47_235.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_235) (v := primeLogChunkIv47_235) (by
    have hall : primeLogChunk47_235.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_235
theorem primeLogChunkSound47_3001999_236 : Encloses primeLogChunkIv47_236 ((primeLogChunk47_236.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_236) (v := primeLogChunkIv47_236) (by
    have hall : primeLogChunk47_236.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_236
theorem primeLogChunkSound47_3001999_237 : Encloses primeLogChunkIv47_237 ((primeLogChunk47_237.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_237) (v := primeLogChunkIv47_237) (by
    have hall : primeLogChunk47_237.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_237
theorem primeLogChunkSound47_3001999_238 : Encloses primeLogChunkIv47_238 ((primeLogChunk47_238.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_238) (v := primeLogChunkIv47_238) (by
    have hall : primeLogChunk47_238.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_238
theorem primeLogChunkSound47_3001999_239 : Encloses primeLogChunkIv47_239 ((primeLogChunk47_239.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_239) (v := primeLogChunkIv47_239) (by
    have hall : primeLogChunk47_239.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_239

def primeLogGroup47_3001999_29 : List ℕ := primeLogChunk47_232 ++ primeLogChunk47_233 ++ primeLogChunk47_234 ++ primeLogChunk47_235 ++ primeLogChunk47_236 ++ primeLogChunk47_237 ++ primeLogChunk47_238 ++ primeLogChunk47_239
theorem primeLogGroupSound47_3001999_29 : Encloses (⟨29995840598,29995843498⟩ : NIV) ((primeLogGroup47_3001999_29.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_232 (primeLogSum47_append primeLogChunkSound47_3001999_233 (primeLogSum47_append primeLogChunkSound47_3001999_234 (primeLogSum47_append primeLogChunkSound47_3001999_235 (primeLogSum47_append primeLogChunkSound47_3001999_236 (primeLogSum47_append primeLogChunkSound47_3001999_237 (primeLogSum47_append primeLogChunkSound47_3001999_238 primeLogChunkSound47_3001999_239)))))))
  have hv : (NIV.add primeLogChunkIv47_232 (NIV.add primeLogChunkIv47_233 (NIV.add primeLogChunkIv47_234 (NIV.add primeLogChunkIv47_235 (NIV.add primeLogChunkIv47_236 (NIV.add primeLogChunkIv47_237 (NIV.add primeLogChunkIv47_238 primeLogChunkIv47_239))))))) = (⟨29995840598,29995843498⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_29, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_240 : Encloses primeLogChunkIv47_240 ((primeLogChunk47_240.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_240) (v := primeLogChunkIv47_240) (by
    have hall : primeLogChunk47_240.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_240
theorem primeLogChunkSound47_3001999_241 : Encloses primeLogChunkIv47_241 ((primeLogChunk47_241.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_241) (v := primeLogChunkIv47_241) (by
    have hall : primeLogChunk47_241.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_241
theorem primeLogChunkSound47_3001999_242 : Encloses primeLogChunkIv47_242 ((primeLogChunk47_242.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_242) (v := primeLogChunkIv47_242) (by
    have hall : primeLogChunk47_242.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_242
theorem primeLogChunkSound47_3001999_243 : Encloses primeLogChunkIv47_243 ((primeLogChunk47_243.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_243) (v := primeLogChunkIv47_243) (by
    have hall : primeLogChunk47_243.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_243
theorem primeLogChunkSound47_3001999_244 : Encloses primeLogChunkIv47_244 ((primeLogChunk47_244.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_244) (v := primeLogChunkIv47_244) (by
    have hall : primeLogChunk47_244.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_244
theorem primeLogChunkSound47_3001999_245 : Encloses primeLogChunkIv47_245 ((primeLogChunk47_245.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_245) (v := primeLogChunkIv47_245) (by
    have hall : primeLogChunk47_245.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_245
theorem primeLogChunkSound47_3001999_246 : Encloses primeLogChunkIv47_246 ((primeLogChunk47_246.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_246) (v := primeLogChunkIv47_246) (by
    have hall : primeLogChunk47_246.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_246
theorem primeLogChunkSound47_3001999_247 : Encloses primeLogChunkIv47_247 ((primeLogChunk47_247.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_247) (v := primeLogChunkIv47_247) (by
    have hall : primeLogChunk47_247.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_247

def primeLogGroup47_3001999_30 : List ℕ := primeLogChunk47_240 ++ primeLogChunk47_241 ++ primeLogChunk47_242 ++ primeLogChunk47_243 ++ primeLogChunk47_244 ++ primeLogChunk47_245 ++ primeLogChunk47_246 ++ primeLogChunk47_247
theorem primeLogGroupSound47_3001999_30 : Encloses (⟨27557696786,27557699629⟩ : NIV) ((primeLogGroup47_3001999_30.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_240 (primeLogSum47_append primeLogChunkSound47_3001999_241 (primeLogSum47_append primeLogChunkSound47_3001999_242 (primeLogSum47_append primeLogChunkSound47_3001999_243 (primeLogSum47_append primeLogChunkSound47_3001999_244 (primeLogSum47_append primeLogChunkSound47_3001999_245 (primeLogSum47_append primeLogChunkSound47_3001999_246 primeLogChunkSound47_3001999_247)))))))
  have hv : (NIV.add primeLogChunkIv47_240 (NIV.add primeLogChunkIv47_241 (NIV.add primeLogChunkIv47_242 (NIV.add primeLogChunkIv47_243 (NIV.add primeLogChunkIv47_244 (NIV.add primeLogChunkIv47_245 (NIV.add primeLogChunkIv47_246 primeLogChunkIv47_247))))))) = (⟨27557696786,27557699629⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_30, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_248 : Encloses primeLogChunkIv47_248 ((primeLogChunk47_248.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_248) (v := primeLogChunkIv47_248) (by
    have hall : primeLogChunk47_248.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_248
theorem primeLogChunkSound47_3001999_249 : Encloses primeLogChunkIv47_249 ((primeLogChunk47_249.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_249) (v := primeLogChunkIv47_249) (by
    have hall : primeLogChunk47_249.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_249
theorem primeLogChunkSound47_3001999_250 : Encloses primeLogChunkIv47_250 ((primeLogChunk47_250.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_250) (v := primeLogChunkIv47_250) (by
    have hall : primeLogChunk47_250.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_250
theorem primeLogChunkSound47_3001999_251 : Encloses primeLogChunkIv47_251 ((primeLogChunk47_251.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_251) (v := primeLogChunkIv47_251) (by
    have hall : primeLogChunk47_251.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_251
theorem primeLogChunkSound47_3001999_252 : Encloses primeLogChunkIv47_252 ((primeLogChunk47_252.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_252) (v := primeLogChunkIv47_252) (by
    have hall : primeLogChunk47_252.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_252
theorem primeLogChunkSound47_3001999_253 : Encloses primeLogChunkIv47_253 ((primeLogChunk47_253.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_253) (v := primeLogChunkIv47_253) (by
    have hall : primeLogChunk47_253.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_253
theorem primeLogChunkSound47_3001999_254 : Encloses primeLogChunkIv47_254 ((primeLogChunk47_254.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_254) (v := primeLogChunkIv47_254) (by
    have hall : primeLogChunk47_254.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_254
theorem primeLogChunkSound47_3001999_255 : Encloses primeLogChunkIv47_255 ((primeLogChunk47_255.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_255) (v := primeLogChunkIv47_255) (by
    have hall : primeLogChunk47_255.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_255

def primeLogGroup47_3001999_31 : List ℕ := primeLogChunk47_248 ++ primeLogChunk47_249 ++ primeLogChunk47_250 ++ primeLogChunk47_251 ++ primeLogChunk47_252 ++ primeLogChunk47_253 ++ primeLogChunk47_254 ++ primeLogChunk47_255
theorem primeLogGroupSound47_3001999_31 : Encloses (⟨25799599893,25799602729⟩ : NIV) ((primeLogGroup47_3001999_31.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_248 (primeLogSum47_append primeLogChunkSound47_3001999_249 (primeLogSum47_append primeLogChunkSound47_3001999_250 (primeLogSum47_append primeLogChunkSound47_3001999_251 (primeLogSum47_append primeLogChunkSound47_3001999_252 (primeLogSum47_append primeLogChunkSound47_3001999_253 (primeLogSum47_append primeLogChunkSound47_3001999_254 primeLogChunkSound47_3001999_255)))))))
  have hv : (NIV.add primeLogChunkIv47_248 (NIV.add primeLogChunkIv47_249 (NIV.add primeLogChunkIv47_250 (NIV.add primeLogChunkIv47_251 (NIV.add primeLogChunkIv47_252 (NIV.add primeLogChunkIv47_253 (NIV.add primeLogChunkIv47_254 primeLogChunkIv47_255))))))) = (⟨25799599893,25799602729⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_31, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_256 : Encloses primeLogChunkIv47_256 ((primeLogChunk47_256.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_256) (v := primeLogChunkIv47_256) (by
    have hall : primeLogChunk47_256.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_256
theorem primeLogChunkSound47_3001999_257 : Encloses primeLogChunkIv47_257 ((primeLogChunk47_257.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_257) (v := primeLogChunkIv47_257) (by
    have hall : primeLogChunk47_257.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_257
theorem primeLogChunkSound47_3001999_258 : Encloses primeLogChunkIv47_258 ((primeLogChunk47_258.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_258) (v := primeLogChunkIv47_258) (by
    have hall : primeLogChunk47_258.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_258
theorem primeLogChunkSound47_3001999_259 : Encloses primeLogChunkIv47_259 ((primeLogChunk47_259.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_259) (v := primeLogChunkIv47_259) (by
    have hall : primeLogChunk47_259.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_259
theorem primeLogChunkSound47_3001999_260 : Encloses primeLogChunkIv47_260 ((primeLogChunk47_260.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_260) (v := primeLogChunkIv47_260) (by
    have hall : primeLogChunk47_260.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_260
theorem primeLogChunkSound47_3001999_261 : Encloses primeLogChunkIv47_261 ((primeLogChunk47_261.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_261) (v := primeLogChunkIv47_261) (by
    have hall : primeLogChunk47_261.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_261
theorem primeLogChunkSound47_3001999_262 : Encloses primeLogChunkIv47_262 ((primeLogChunk47_262.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_262) (v := primeLogChunkIv47_262) (by
    have hall : primeLogChunk47_262.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_262
theorem primeLogChunkSound47_3001999_263 : Encloses primeLogChunkIv47_263 ((primeLogChunk47_263.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_263) (v := primeLogChunkIv47_263) (by
    have hall : primeLogChunk47_263.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_263

def primeLogGroup47_3001999_32 : List ℕ := primeLogChunk47_256 ++ primeLogChunk47_257 ++ primeLogChunk47_258 ++ primeLogChunk47_259 ++ primeLogChunk47_260 ++ primeLogChunk47_261 ++ primeLogChunk47_262 ++ primeLogChunk47_263
theorem primeLogGroupSound47_3001999_32 : Encloses (⟨24355005812,24355008657⟩ : NIV) ((primeLogGroup47_3001999_32.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_256 (primeLogSum47_append primeLogChunkSound47_3001999_257 (primeLogSum47_append primeLogChunkSound47_3001999_258 (primeLogSum47_append primeLogChunkSound47_3001999_259 (primeLogSum47_append primeLogChunkSound47_3001999_260 (primeLogSum47_append primeLogChunkSound47_3001999_261 (primeLogSum47_append primeLogChunkSound47_3001999_262 primeLogChunkSound47_3001999_263)))))))
  have hv : (NIV.add primeLogChunkIv47_256 (NIV.add primeLogChunkIv47_257 (NIV.add primeLogChunkIv47_258 (NIV.add primeLogChunkIv47_259 (NIV.add primeLogChunkIv47_260 (NIV.add primeLogChunkIv47_261 (NIV.add primeLogChunkIv47_262 primeLogChunkIv47_263))))))) = (⟨24355005812,24355008657⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_32, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_264 : Encloses primeLogChunkIv47_264 ((primeLogChunk47_264.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_264) (v := primeLogChunkIv47_264) (by
    have hall : primeLogChunk47_264.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_264
theorem primeLogChunkSound47_3001999_265 : Encloses primeLogChunkIv47_265 ((primeLogChunk47_265.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_265) (v := primeLogChunkIv47_265) (by
    have hall : primeLogChunk47_265.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_265
theorem primeLogChunkSound47_3001999_266 : Encloses primeLogChunkIv47_266 ((primeLogChunk47_266.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_266) (v := primeLogChunkIv47_266) (by
    have hall : primeLogChunk47_266.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_266
theorem primeLogChunkSound47_3001999_267 : Encloses primeLogChunkIv47_267 ((primeLogChunk47_267.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_267) (v := primeLogChunkIv47_267) (by
    have hall : primeLogChunk47_267.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_267
theorem primeLogChunkSound47_3001999_268 : Encloses primeLogChunkIv47_268 ((primeLogChunk47_268.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_268) (v := primeLogChunkIv47_268) (by
    have hall : primeLogChunk47_268.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_268
theorem primeLogChunkSound47_3001999_269 : Encloses primeLogChunkIv47_269 ((primeLogChunk47_269.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_269) (v := primeLogChunkIv47_269) (by
    have hall : primeLogChunk47_269.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_269
theorem primeLogChunkSound47_3001999_270 : Encloses primeLogChunkIv47_270 ((primeLogChunk47_270.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_270) (v := primeLogChunkIv47_270) (by
    have hall : primeLogChunk47_270.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_270
theorem primeLogChunkSound47_3001999_271 : Encloses primeLogChunkIv47_271 ((primeLogChunk47_271.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_271) (v := primeLogChunkIv47_271) (by
    have hall : primeLogChunk47_271.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_271

def primeLogGroup47_3001999_33 : List ℕ := primeLogChunk47_264 ++ primeLogChunk47_265 ++ primeLogChunk47_266 ++ primeLogChunk47_267 ++ primeLogChunk47_268 ++ primeLogChunk47_269 ++ primeLogChunk47_270 ++ primeLogChunk47_271
theorem primeLogGroupSound47_3001999_33 : Encloses (⟨22827749217,22827752047⟩ : NIV) ((primeLogGroup47_3001999_33.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_264 (primeLogSum47_append primeLogChunkSound47_3001999_265 (primeLogSum47_append primeLogChunkSound47_3001999_266 (primeLogSum47_append primeLogChunkSound47_3001999_267 (primeLogSum47_append primeLogChunkSound47_3001999_268 (primeLogSum47_append primeLogChunkSound47_3001999_269 (primeLogSum47_append primeLogChunkSound47_3001999_270 primeLogChunkSound47_3001999_271)))))))
  have hv : (NIV.add primeLogChunkIv47_264 (NIV.add primeLogChunkIv47_265 (NIV.add primeLogChunkIv47_266 (NIV.add primeLogChunkIv47_267 (NIV.add primeLogChunkIv47_268 (NIV.add primeLogChunkIv47_269 (NIV.add primeLogChunkIv47_270 primeLogChunkIv47_271))))))) = (⟨22827749217,22827752047⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_33, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_272 : Encloses primeLogChunkIv47_272 ((primeLogChunk47_272.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_272) (v := primeLogChunkIv47_272) (by
    have hall : primeLogChunk47_272.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_272
theorem primeLogChunkSound47_3001999_273 : Encloses primeLogChunkIv47_273 ((primeLogChunk47_273.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_273) (v := primeLogChunkIv47_273) (by
    have hall : primeLogChunk47_273.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_273
theorem primeLogChunkSound47_3001999_274 : Encloses primeLogChunkIv47_274 ((primeLogChunk47_274.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_274) (v := primeLogChunkIv47_274) (by
    have hall : primeLogChunk47_274.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_274
theorem primeLogChunkSound47_3001999_275 : Encloses primeLogChunkIv47_275 ((primeLogChunk47_275.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_275) (v := primeLogChunkIv47_275) (by
    have hall : primeLogChunk47_275.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_275
theorem primeLogChunkSound47_3001999_276 : Encloses primeLogChunkIv47_276 ((primeLogChunk47_276.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_276) (v := primeLogChunkIv47_276) (by
    have hall : primeLogChunk47_276.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_276
theorem primeLogChunkSound47_3001999_277 : Encloses primeLogChunkIv47_277 ((primeLogChunk47_277.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_277) (v := primeLogChunkIv47_277) (by
    have hall : primeLogChunk47_277.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_277
theorem primeLogChunkSound47_3001999_278 : Encloses primeLogChunkIv47_278 ((primeLogChunk47_278.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_278) (v := primeLogChunkIv47_278) (by
    have hall : primeLogChunk47_278.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_278
theorem primeLogChunkSound47_3001999_279 : Encloses primeLogChunkIv47_279 ((primeLogChunk47_279.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_279) (v := primeLogChunkIv47_279) (by
    have hall : primeLogChunk47_279.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_279

def primeLogGroup47_3001999_34 : List ℕ := primeLogChunk47_272 ++ primeLogChunk47_273 ++ primeLogChunk47_274 ++ primeLogChunk47_275 ++ primeLogChunk47_276 ++ primeLogChunk47_277 ++ primeLogChunk47_278 ++ primeLogChunk47_279
theorem primeLogGroupSound47_3001999_34 : Encloses (⟨21630704682,21630707523⟩ : NIV) ((primeLogGroup47_3001999_34.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_272 (primeLogSum47_append primeLogChunkSound47_3001999_273 (primeLogSum47_append primeLogChunkSound47_3001999_274 (primeLogSum47_append primeLogChunkSound47_3001999_275 (primeLogSum47_append primeLogChunkSound47_3001999_276 (primeLogSum47_append primeLogChunkSound47_3001999_277 (primeLogSum47_append primeLogChunkSound47_3001999_278 primeLogChunkSound47_3001999_279)))))))
  have hv : (NIV.add primeLogChunkIv47_272 (NIV.add primeLogChunkIv47_273 (NIV.add primeLogChunkIv47_274 (NIV.add primeLogChunkIv47_275 (NIV.add primeLogChunkIv47_276 (NIV.add primeLogChunkIv47_277 (NIV.add primeLogChunkIv47_278 primeLogChunkIv47_279))))))) = (⟨21630704682,21630707523⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_34, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_280 : Encloses primeLogChunkIv47_280 ((primeLogChunk47_280.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_280) (v := primeLogChunkIv47_280) (by
    have hall : primeLogChunk47_280.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_280
theorem primeLogChunkSound47_3001999_281 : Encloses primeLogChunkIv47_281 ((primeLogChunk47_281.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_281) (v := primeLogChunkIv47_281) (by
    have hall : primeLogChunk47_281.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_281
theorem primeLogChunkSound47_3001999_282 : Encloses primeLogChunkIv47_282 ((primeLogChunk47_282.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_282) (v := primeLogChunkIv47_282) (by
    have hall : primeLogChunk47_282.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_282
theorem primeLogChunkSound47_3001999_283 : Encloses primeLogChunkIv47_283 ((primeLogChunk47_283.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_283) (v := primeLogChunkIv47_283) (by
    have hall : primeLogChunk47_283.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_283
theorem primeLogChunkSound47_3001999_284 : Encloses primeLogChunkIv47_284 ((primeLogChunk47_284.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_284) (v := primeLogChunkIv47_284) (by
    have hall : primeLogChunk47_284.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_284
theorem primeLogChunkSound47_3001999_285 : Encloses primeLogChunkIv47_285 ((primeLogChunk47_285.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_285) (v := primeLogChunkIv47_285) (by
    have hall : primeLogChunk47_285.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_285
theorem primeLogChunkSound47_3001999_286 : Encloses primeLogChunkIv47_286 ((primeLogChunk47_286.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_286) (v := primeLogChunkIv47_286) (by
    have hall : primeLogChunk47_286.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_286
theorem primeLogChunkSound47_3001999_287 : Encloses primeLogChunkIv47_287 ((primeLogChunk47_287.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_287) (v := primeLogChunkIv47_287) (by
    have hall : primeLogChunk47_287.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_287

def primeLogGroup47_3001999_35 : List ℕ := primeLogChunk47_280 ++ primeLogChunk47_281 ++ primeLogChunk47_282 ++ primeLogChunk47_283 ++ primeLogChunk47_284 ++ primeLogChunk47_285 ++ primeLogChunk47_286 ++ primeLogChunk47_287
theorem primeLogGroupSound47_3001999_35 : Encloses (⟨20095854255,20095857045⟩ : NIV) ((primeLogGroup47_3001999_35.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_280 (primeLogSum47_append primeLogChunkSound47_3001999_281 (primeLogSum47_append primeLogChunkSound47_3001999_282 (primeLogSum47_append primeLogChunkSound47_3001999_283 (primeLogSum47_append primeLogChunkSound47_3001999_284 (primeLogSum47_append primeLogChunkSound47_3001999_285 (primeLogSum47_append primeLogChunkSound47_3001999_286 primeLogChunkSound47_3001999_287)))))))
  have hv : (NIV.add primeLogChunkIv47_280 (NIV.add primeLogChunkIv47_281 (NIV.add primeLogChunkIv47_282 (NIV.add primeLogChunkIv47_283 (NIV.add primeLogChunkIv47_284 (NIV.add primeLogChunkIv47_285 (NIV.add primeLogChunkIv47_286 primeLogChunkIv47_287))))))) = (⟨20095854255,20095857045⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_35, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_288 : Encloses primeLogChunkIv47_288 ((primeLogChunk47_288.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_288) (v := primeLogChunkIv47_288) (by
    have hall : primeLogChunk47_288.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_288
theorem primeLogChunkSound47_3001999_289 : Encloses primeLogChunkIv47_289 ((primeLogChunk47_289.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_289) (v := primeLogChunkIv47_289) (by
    have hall : primeLogChunk47_289.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_289
theorem primeLogChunkSound47_3001999_290 : Encloses primeLogChunkIv47_290 ((primeLogChunk47_290.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_290) (v := primeLogChunkIv47_290) (by
    have hall : primeLogChunk47_290.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_290
theorem primeLogChunkSound47_3001999_291 : Encloses primeLogChunkIv47_291 ((primeLogChunk47_291.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_291) (v := primeLogChunkIv47_291) (by
    have hall : primeLogChunk47_291.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_291
theorem primeLogChunkSound47_3001999_292 : Encloses primeLogChunkIv47_292 ((primeLogChunk47_292.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_292) (v := primeLogChunkIv47_292) (by
    have hall : primeLogChunk47_292.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_292
theorem primeLogChunkSound47_3001999_293 : Encloses primeLogChunkIv47_293 ((primeLogChunk47_293.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_293) (v := primeLogChunkIv47_293) (by
    have hall : primeLogChunk47_293.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_293
theorem primeLogChunkSound47_3001999_294 : Encloses primeLogChunkIv47_294 ((primeLogChunk47_294.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_294) (v := primeLogChunkIv47_294) (by
    have hall : primeLogChunk47_294.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_294
theorem primeLogChunkSound47_3001999_295 : Encloses primeLogChunkIv47_295 ((primeLogChunk47_295.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_295) (v := primeLogChunkIv47_295) (by
    have hall : primeLogChunk47_295.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_295

def primeLogGroup47_3001999_36 : List ℕ := primeLogChunk47_288 ++ primeLogChunk47_289 ++ primeLogChunk47_290 ++ primeLogChunk47_291 ++ primeLogChunk47_292 ++ primeLogChunk47_293 ++ primeLogChunk47_294 ++ primeLogChunk47_295
theorem primeLogGroupSound47_3001999_36 : Encloses (⟨19483931381,19483934237⟩ : NIV) ((primeLogGroup47_3001999_36.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_288 (primeLogSum47_append primeLogChunkSound47_3001999_289 (primeLogSum47_append primeLogChunkSound47_3001999_290 (primeLogSum47_append primeLogChunkSound47_3001999_291 (primeLogSum47_append primeLogChunkSound47_3001999_292 (primeLogSum47_append primeLogChunkSound47_3001999_293 (primeLogSum47_append primeLogChunkSound47_3001999_294 primeLogChunkSound47_3001999_295)))))))
  have hv : (NIV.add primeLogChunkIv47_288 (NIV.add primeLogChunkIv47_289 (NIV.add primeLogChunkIv47_290 (NIV.add primeLogChunkIv47_291 (NIV.add primeLogChunkIv47_292 (NIV.add primeLogChunkIv47_293 (NIV.add primeLogChunkIv47_294 primeLogChunkIv47_295))))))) = (⟨19483931381,19483934237⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_36, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_296 : Encloses primeLogChunkIv47_296 ((primeLogChunk47_296.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_296) (v := primeLogChunkIv47_296) (by
    have hall : primeLogChunk47_296.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_296
theorem primeLogChunkSound47_3001999_297 : Encloses primeLogChunkIv47_297 ((primeLogChunk47_297.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_297) (v := primeLogChunkIv47_297) (by
    have hall : primeLogChunk47_297.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_297
theorem primeLogChunkSound47_3001999_298 : Encloses primeLogChunkIv47_298 ((primeLogChunk47_298.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_298) (v := primeLogChunkIv47_298) (by
    have hall : primeLogChunk47_298.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_298
theorem primeLogChunkSound47_3001999_299 : Encloses primeLogChunkIv47_299 ((primeLogChunk47_299.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_299) (v := primeLogChunkIv47_299) (by
    have hall : primeLogChunk47_299.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_299
theorem primeLogChunkSound47_3001999_300 : Encloses primeLogChunkIv47_300 ((primeLogChunk47_300.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_300) (v := primeLogChunkIv47_300) (by
    have hall : primeLogChunk47_300.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_300
theorem primeLogChunkSound47_3001999_301 : Encloses primeLogChunkIv47_301 ((primeLogChunk47_301.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_301) (v := primeLogChunkIv47_301) (by
    have hall : primeLogChunk47_301.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_301
theorem primeLogChunkSound47_3001999_302 : Encloses primeLogChunkIv47_302 ((primeLogChunk47_302.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_302) (v := primeLogChunkIv47_302) (by
    have hall : primeLogChunk47_302.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_302
theorem primeLogChunkSound47_3001999_303 : Encloses primeLogChunkIv47_303 ((primeLogChunk47_303.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_303) (v := primeLogChunkIv47_303) (by
    have hall : primeLogChunk47_303.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_303

def primeLogGroup47_3001999_37 : List ℕ := primeLogChunk47_296 ++ primeLogChunk47_297 ++ primeLogChunk47_298 ++ primeLogChunk47_299 ++ primeLogChunk47_300 ++ primeLogChunk47_301 ++ primeLogChunk47_302 ++ primeLogChunk47_303
theorem primeLogGroupSound47_3001999_37 : Encloses (⟨18271885752,18271888576⟩ : NIV) ((primeLogGroup47_3001999_37.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_296 (primeLogSum47_append primeLogChunkSound47_3001999_297 (primeLogSum47_append primeLogChunkSound47_3001999_298 (primeLogSum47_append primeLogChunkSound47_3001999_299 (primeLogSum47_append primeLogChunkSound47_3001999_300 (primeLogSum47_append primeLogChunkSound47_3001999_301 (primeLogSum47_append primeLogChunkSound47_3001999_302 primeLogChunkSound47_3001999_303)))))))
  have hv : (NIV.add primeLogChunkIv47_296 (NIV.add primeLogChunkIv47_297 (NIV.add primeLogChunkIv47_298 (NIV.add primeLogChunkIv47_299 (NIV.add primeLogChunkIv47_300 (NIV.add primeLogChunkIv47_301 (NIV.add primeLogChunkIv47_302 primeLogChunkIv47_303))))))) = (⟨18271885752,18271888576⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_37, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_304 : Encloses primeLogChunkIv47_304 ((primeLogChunk47_304.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_304) (v := primeLogChunkIv47_304) (by
    have hall : primeLogChunk47_304.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_304
theorem primeLogChunkSound47_3001999_305 : Encloses primeLogChunkIv47_305 ((primeLogChunk47_305.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_305) (v := primeLogChunkIv47_305) (by
    have hall : primeLogChunk47_305.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_305
theorem primeLogChunkSound47_3001999_306 : Encloses primeLogChunkIv47_306 ((primeLogChunk47_306.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_306) (v := primeLogChunkIv47_306) (by
    have hall : primeLogChunk47_306.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_306
theorem primeLogChunkSound47_3001999_307 : Encloses primeLogChunkIv47_307 ((primeLogChunk47_307.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_307) (v := primeLogChunkIv47_307) (by
    have hall : primeLogChunk47_307.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_307
theorem primeLogChunkSound47_3001999_308 : Encloses primeLogChunkIv47_308 ((primeLogChunk47_308.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_308) (v := primeLogChunkIv47_308) (by
    have hall : primeLogChunk47_308.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_308
theorem primeLogChunkSound47_3001999_309 : Encloses primeLogChunkIv47_309 ((primeLogChunk47_309.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_309) (v := primeLogChunkIv47_309) (by
    have hall : primeLogChunk47_309.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_309
theorem primeLogChunkSound47_3001999_310 : Encloses primeLogChunkIv47_310 ((primeLogChunk47_310.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_310) (v := primeLogChunkIv47_310) (by
    have hall : primeLogChunk47_310.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_310
theorem primeLogChunkSound47_3001999_311 : Encloses primeLogChunkIv47_311 ((primeLogChunk47_311.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_311) (v := primeLogChunkIv47_311) (by
    have hall : primeLogChunk47_311.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_311

def primeLogGroup47_3001999_38 : List ℕ := primeLogChunk47_304 ++ primeLogChunk47_305 ++ primeLogChunk47_306 ++ primeLogChunk47_307 ++ primeLogChunk47_308 ++ primeLogChunk47_309 ++ primeLogChunk47_310 ++ primeLogChunk47_311
theorem primeLogGroupSound47_3001999_38 : Encloses (⟨17219324671,17219327472⟩ : NIV) ((primeLogGroup47_3001999_38.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_304 (primeLogSum47_append primeLogChunkSound47_3001999_305 (primeLogSum47_append primeLogChunkSound47_3001999_306 (primeLogSum47_append primeLogChunkSound47_3001999_307 (primeLogSum47_append primeLogChunkSound47_3001999_308 (primeLogSum47_append primeLogChunkSound47_3001999_309 (primeLogSum47_append primeLogChunkSound47_3001999_310 primeLogChunkSound47_3001999_311)))))))
  have hv : (NIV.add primeLogChunkIv47_304 (NIV.add primeLogChunkIv47_305 (NIV.add primeLogChunkIv47_306 (NIV.add primeLogChunkIv47_307 (NIV.add primeLogChunkIv47_308 (NIV.add primeLogChunkIv47_309 (NIV.add primeLogChunkIv47_310 primeLogChunkIv47_311))))))) = (⟨17219324671,17219327472⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_38, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_312 : Encloses primeLogChunkIv47_312 ((primeLogChunk47_312.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_312) (v := primeLogChunkIv47_312) (by
    have hall : primeLogChunk47_312.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_312
theorem primeLogChunkSound47_3001999_313 : Encloses primeLogChunkIv47_313 ((primeLogChunk47_313.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_313) (v := primeLogChunkIv47_313) (by
    have hall : primeLogChunk47_313.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_313
theorem primeLogChunkSound47_3001999_314 : Encloses primeLogChunkIv47_314 ((primeLogChunk47_314.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_314) (v := primeLogChunkIv47_314) (by
    have hall : primeLogChunk47_314.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_314
theorem primeLogChunkSound47_3001999_315 : Encloses primeLogChunkIv47_315 ((primeLogChunk47_315.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_315) (v := primeLogChunkIv47_315) (by
    have hall : primeLogChunk47_315.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_315
theorem primeLogChunkSound47_3001999_316 : Encloses primeLogChunkIv47_316 ((primeLogChunk47_316.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_316) (v := primeLogChunkIv47_316) (by
    have hall : primeLogChunk47_316.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_316
theorem primeLogChunkSound47_3001999_317 : Encloses primeLogChunkIv47_317 ((primeLogChunk47_317.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_317) (v := primeLogChunkIv47_317) (by
    have hall : primeLogChunk47_317.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_317
theorem primeLogChunkSound47_3001999_318 : Encloses primeLogChunkIv47_318 ((primeLogChunk47_318.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_318) (v := primeLogChunkIv47_318) (by
    have hall : primeLogChunk47_318.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_318
theorem primeLogChunkSound47_3001999_319 : Encloses primeLogChunkIv47_319 ((primeLogChunk47_319.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_319) (v := primeLogChunkIv47_319) (by
    have hall : primeLogChunk47_319.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_319

def primeLogGroup47_3001999_39 : List ℕ := primeLogChunk47_312 ++ primeLogChunk47_313 ++ primeLogChunk47_314 ++ primeLogChunk47_315 ++ primeLogChunk47_316 ++ primeLogChunk47_317 ++ primeLogChunk47_318 ++ primeLogChunk47_319
theorem primeLogGroupSound47_3001999_39 : Encloses (⟨16293642229,16293645016⟩ : NIV) ((primeLogGroup47_3001999_39.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_312 (primeLogSum47_append primeLogChunkSound47_3001999_313 (primeLogSum47_append primeLogChunkSound47_3001999_314 (primeLogSum47_append primeLogChunkSound47_3001999_315 (primeLogSum47_append primeLogChunkSound47_3001999_316 (primeLogSum47_append primeLogChunkSound47_3001999_317 (primeLogSum47_append primeLogChunkSound47_3001999_318 primeLogChunkSound47_3001999_319)))))))
  have hv : (NIV.add primeLogChunkIv47_312 (NIV.add primeLogChunkIv47_313 (NIV.add primeLogChunkIv47_314 (NIV.add primeLogChunkIv47_315 (NIV.add primeLogChunkIv47_316 (NIV.add primeLogChunkIv47_317 (NIV.add primeLogChunkIv47_318 primeLogChunkIv47_319))))))) = (⟨16293642229,16293645016⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_39, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_320 : Encloses primeLogChunkIv47_320 ((primeLogChunk47_320.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_320) (v := primeLogChunkIv47_320) (by
    have hall : primeLogChunk47_320.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_320
theorem primeLogChunkSound47_3001999_321 : Encloses primeLogChunkIv47_321 ((primeLogChunk47_321.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_321) (v := primeLogChunkIv47_321) (by
    have hall : primeLogChunk47_321.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_321
theorem primeLogChunkSound47_3001999_322 : Encloses primeLogChunkIv47_322 ((primeLogChunk47_322.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_322) (v := primeLogChunkIv47_322) (by
    have hall : primeLogChunk47_322.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_322
theorem primeLogChunkSound47_3001999_323 : Encloses primeLogChunkIv47_323 ((primeLogChunk47_323.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_323) (v := primeLogChunkIv47_323) (by
    have hall : primeLogChunk47_323.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_323
theorem primeLogChunkSound47_3001999_324 : Encloses primeLogChunkIv47_324 ((primeLogChunk47_324.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_324) (v := primeLogChunkIv47_324) (by
    have hall : primeLogChunk47_324.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_324
theorem primeLogChunkSound47_3001999_325 : Encloses primeLogChunkIv47_325 ((primeLogChunk47_325.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_325) (v := primeLogChunkIv47_325) (by
    have hall : primeLogChunk47_325.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_325
theorem primeLogChunkSound47_3001999_326 : Encloses primeLogChunkIv47_326 ((primeLogChunk47_326.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_326) (v := primeLogChunkIv47_326) (by
    have hall : primeLogChunk47_326.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_326
theorem primeLogChunkSound47_3001999_327 : Encloses primeLogChunkIv47_327 ((primeLogChunk47_327.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_327) (v := primeLogChunkIv47_327) (by
    have hall : primeLogChunk47_327.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_327

def primeLogGroup47_3001999_40 : List ℕ := primeLogChunk47_320 ++ primeLogChunk47_321 ++ primeLogChunk47_322 ++ primeLogChunk47_323 ++ primeLogChunk47_324 ++ primeLogChunk47_325 ++ primeLogChunk47_326 ++ primeLogChunk47_327
theorem primeLogGroupSound47_3001999_40 : Encloses (⟨15510232331,15510235117⟩ : NIV) ((primeLogGroup47_3001999_40.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_320 (primeLogSum47_append primeLogChunkSound47_3001999_321 (primeLogSum47_append primeLogChunkSound47_3001999_322 (primeLogSum47_append primeLogChunkSound47_3001999_323 (primeLogSum47_append primeLogChunkSound47_3001999_324 (primeLogSum47_append primeLogChunkSound47_3001999_325 (primeLogSum47_append primeLogChunkSound47_3001999_326 primeLogChunkSound47_3001999_327)))))))
  have hv : (NIV.add primeLogChunkIv47_320 (NIV.add primeLogChunkIv47_321 (NIV.add primeLogChunkIv47_322 (NIV.add primeLogChunkIv47_323 (NIV.add primeLogChunkIv47_324 (NIV.add primeLogChunkIv47_325 (NIV.add primeLogChunkIv47_326 primeLogChunkIv47_327))))))) = (⟨15510232331,15510235117⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_40, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_328 : Encloses primeLogChunkIv47_328 ((primeLogChunk47_328.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_328) (v := primeLogChunkIv47_328) (by
    have hall : primeLogChunk47_328.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_328
theorem primeLogChunkSound47_3001999_329 : Encloses primeLogChunkIv47_329 ((primeLogChunk47_329.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_329) (v := primeLogChunkIv47_329) (by
    have hall : primeLogChunk47_329.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_329
theorem primeLogChunkSound47_3001999_330 : Encloses primeLogChunkIv47_330 ((primeLogChunk47_330.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_330) (v := primeLogChunkIv47_330) (by
    have hall : primeLogChunk47_330.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_330
theorem primeLogChunkSound47_3001999_331 : Encloses primeLogChunkIv47_331 ((primeLogChunk47_331.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_331) (v := primeLogChunkIv47_331) (by
    have hall : primeLogChunk47_331.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_331
theorem primeLogChunkSound47_3001999_332 : Encloses primeLogChunkIv47_332 ((primeLogChunk47_332.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_332) (v := primeLogChunkIv47_332) (by
    have hall : primeLogChunk47_332.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_332
theorem primeLogChunkSound47_3001999_333 : Encloses primeLogChunkIv47_333 ((primeLogChunk47_333.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_333) (v := primeLogChunkIv47_333) (by
    have hall : primeLogChunk47_333.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_333
theorem primeLogChunkSound47_3001999_334 : Encloses primeLogChunkIv47_334 ((primeLogChunk47_334.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_334) (v := primeLogChunkIv47_334) (by
    have hall : primeLogChunk47_334.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_334
theorem primeLogChunkSound47_3001999_335 : Encloses primeLogChunkIv47_335 ((primeLogChunk47_335.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_335) (v := primeLogChunkIv47_335) (by
    have hall : primeLogChunk47_335.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_335

def primeLogGroup47_3001999_41 : List ℕ := primeLogChunk47_328 ++ primeLogChunk47_329 ++ primeLogChunk47_330 ++ primeLogChunk47_331 ++ primeLogChunk47_332 ++ primeLogChunk47_333 ++ primeLogChunk47_334 ++ primeLogChunk47_335
theorem primeLogGroupSound47_3001999_41 : Encloses (⟨14803051154,14803053942⟩ : NIV) ((primeLogGroup47_3001999_41.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_328 (primeLogSum47_append primeLogChunkSound47_3001999_329 (primeLogSum47_append primeLogChunkSound47_3001999_330 (primeLogSum47_append primeLogChunkSound47_3001999_331 (primeLogSum47_append primeLogChunkSound47_3001999_332 (primeLogSum47_append primeLogChunkSound47_3001999_333 (primeLogSum47_append primeLogChunkSound47_3001999_334 primeLogChunkSound47_3001999_335)))))))
  have hv : (NIV.add primeLogChunkIv47_328 (NIV.add primeLogChunkIv47_329 (NIV.add primeLogChunkIv47_330 (NIV.add primeLogChunkIv47_331 (NIV.add primeLogChunkIv47_332 (NIV.add primeLogChunkIv47_333 (NIV.add primeLogChunkIv47_334 primeLogChunkIv47_335))))))) = (⟨14803051154,14803053942⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_41, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_336 : Encloses primeLogChunkIv47_336 ((primeLogChunk47_336.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_336) (v := primeLogChunkIv47_336) (by
    have hall : primeLogChunk47_336.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_336
theorem primeLogChunkSound47_3001999_337 : Encloses primeLogChunkIv47_337 ((primeLogChunk47_337.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_337) (v := primeLogChunkIv47_337) (by
    have hall : primeLogChunk47_337.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_337
theorem primeLogChunkSound47_3001999_338 : Encloses primeLogChunkIv47_338 ((primeLogChunk47_338.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_338) (v := primeLogChunkIv47_338) (by
    have hall : primeLogChunk47_338.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_338
theorem primeLogChunkSound47_3001999_339 : Encloses primeLogChunkIv47_339 ((primeLogChunk47_339.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_339) (v := primeLogChunkIv47_339) (by
    have hall : primeLogChunk47_339.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_339
theorem primeLogChunkSound47_3001999_340 : Encloses primeLogChunkIv47_340 ((primeLogChunk47_340.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_340) (v := primeLogChunkIv47_340) (by
    have hall : primeLogChunk47_340.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_340
theorem primeLogChunkSound47_3001999_341 : Encloses primeLogChunkIv47_341 ((primeLogChunk47_341.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_341) (v := primeLogChunkIv47_341) (by
    have hall : primeLogChunk47_341.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_341
theorem primeLogChunkSound47_3001999_342 : Encloses primeLogChunkIv47_342 ((primeLogChunk47_342.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_342) (v := primeLogChunkIv47_342) (by
    have hall : primeLogChunk47_342.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_342
theorem primeLogChunkSound47_3001999_343 : Encloses primeLogChunkIv47_343 ((primeLogChunk47_343.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_343) (v := primeLogChunkIv47_343) (by
    have hall : primeLogChunk47_343.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_343

def primeLogGroup47_3001999_42 : List ℕ := primeLogChunk47_336 ++ primeLogChunk47_337 ++ primeLogChunk47_338 ++ primeLogChunk47_339 ++ primeLogChunk47_340 ++ primeLogChunk47_341 ++ primeLogChunk47_342 ++ primeLogChunk47_343
theorem primeLogGroupSound47_3001999_42 : Encloses (⟨14295896630,14295899451⟩ : NIV) ((primeLogGroup47_3001999_42.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_336 (primeLogSum47_append primeLogChunkSound47_3001999_337 (primeLogSum47_append primeLogChunkSound47_3001999_338 (primeLogSum47_append primeLogChunkSound47_3001999_339 (primeLogSum47_append primeLogChunkSound47_3001999_340 (primeLogSum47_append primeLogChunkSound47_3001999_341 (primeLogSum47_append primeLogChunkSound47_3001999_342 primeLogChunkSound47_3001999_343)))))))
  have hv : (NIV.add primeLogChunkIv47_336 (NIV.add primeLogChunkIv47_337 (NIV.add primeLogChunkIv47_338 (NIV.add primeLogChunkIv47_339 (NIV.add primeLogChunkIv47_340 (NIV.add primeLogChunkIv47_341 (NIV.add primeLogChunkIv47_342 primeLogChunkIv47_343))))))) = (⟨14295896630,14295899451⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_42, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_344 : Encloses primeLogChunkIv47_344 ((primeLogChunk47_344.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_344) (v := primeLogChunkIv47_344) (by
    have hall : primeLogChunk47_344.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_344
theorem primeLogChunkSound47_3001999_345 : Encloses primeLogChunkIv47_345 ((primeLogChunk47_345.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_345) (v := primeLogChunkIv47_345) (by
    have hall : primeLogChunk47_345.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_345
theorem primeLogChunkSound47_3001999_346 : Encloses primeLogChunkIv47_346 ((primeLogChunk47_346.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_346) (v := primeLogChunkIv47_346) (by
    have hall : primeLogChunk47_346.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_346
theorem primeLogChunkSound47_3001999_347 : Encloses primeLogChunkIv47_347 ((primeLogChunk47_347.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_347) (v := primeLogChunkIv47_347) (by
    have hall : primeLogChunk47_347.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_347
theorem primeLogChunkSound47_3001999_348 : Encloses primeLogChunkIv47_348 ((primeLogChunk47_348.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_348) (v := primeLogChunkIv47_348) (by
    have hall : primeLogChunk47_348.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_348
theorem primeLogChunkSound47_3001999_349 : Encloses primeLogChunkIv47_349 ((primeLogChunk47_349.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_349) (v := primeLogChunkIv47_349) (by
    have hall : primeLogChunk47_349.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_349
theorem primeLogChunkSound47_3001999_350 : Encloses primeLogChunkIv47_350 ((primeLogChunk47_350.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_350) (v := primeLogChunkIv47_350) (by
    have hall : primeLogChunk47_350.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_350
theorem primeLogChunkSound47_3001999_351 : Encloses primeLogChunkIv47_351 ((primeLogChunk47_351.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_351) (v := primeLogChunkIv47_351) (by
    have hall : primeLogChunk47_351.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_351

def primeLogGroup47_3001999_43 : List ℕ := primeLogChunk47_344 ++ primeLogChunk47_345 ++ primeLogChunk47_346 ++ primeLogChunk47_347 ++ primeLogChunk47_348 ++ primeLogChunk47_349 ++ primeLogChunk47_350 ++ primeLogChunk47_351
theorem primeLogGroupSound47_3001999_43 : Encloses (⟨13302599529,13302602276⟩ : NIV) ((primeLogGroup47_3001999_43.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_344 (primeLogSum47_append primeLogChunkSound47_3001999_345 (primeLogSum47_append primeLogChunkSound47_3001999_346 (primeLogSum47_append primeLogChunkSound47_3001999_347 (primeLogSum47_append primeLogChunkSound47_3001999_348 (primeLogSum47_append primeLogChunkSound47_3001999_349 (primeLogSum47_append primeLogChunkSound47_3001999_350 primeLogChunkSound47_3001999_351)))))))
  have hv : (NIV.add primeLogChunkIv47_344 (NIV.add primeLogChunkIv47_345 (NIV.add primeLogChunkIv47_346 (NIV.add primeLogChunkIv47_347 (NIV.add primeLogChunkIv47_348 (NIV.add primeLogChunkIv47_349 (NIV.add primeLogChunkIv47_350 primeLogChunkIv47_351))))))) = (⟨13302599529,13302602276⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_43, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_352 : Encloses primeLogChunkIv47_352 ((primeLogChunk47_352.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_352) (v := primeLogChunkIv47_352) (by
    have hall : primeLogChunk47_352.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_352
theorem primeLogChunkSound47_3001999_353 : Encloses primeLogChunkIv47_353 ((primeLogChunk47_353.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_353) (v := primeLogChunkIv47_353) (by
    have hall : primeLogChunk47_353.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_353
theorem primeLogChunkSound47_3001999_354 : Encloses primeLogChunkIv47_354 ((primeLogChunk47_354.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_354) (v := primeLogChunkIv47_354) (by
    have hall : primeLogChunk47_354.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_354
theorem primeLogChunkSound47_3001999_355 : Encloses primeLogChunkIv47_355 ((primeLogChunk47_355.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_355) (v := primeLogChunkIv47_355) (by
    have hall : primeLogChunk47_355.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_355
theorem primeLogChunkSound47_3001999_356 : Encloses primeLogChunkIv47_356 ((primeLogChunk47_356.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_356) (v := primeLogChunkIv47_356) (by
    have hall : primeLogChunk47_356.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_356
theorem primeLogChunkSound47_3001999_357 : Encloses primeLogChunkIv47_357 ((primeLogChunk47_357.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_357) (v := primeLogChunkIv47_357) (by
    have hall : primeLogChunk47_357.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_357
theorem primeLogChunkSound47_3001999_358 : Encloses primeLogChunkIv47_358 ((primeLogChunk47_358.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_358) (v := primeLogChunkIv47_358) (by
    have hall : primeLogChunk47_358.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_358
theorem primeLogChunkSound47_3001999_359 : Encloses primeLogChunkIv47_359 ((primeLogChunk47_359.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_359) (v := primeLogChunkIv47_359) (by
    have hall : primeLogChunk47_359.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_359

def primeLogGroup47_3001999_44 : List ℕ := primeLogChunk47_352 ++ primeLogChunk47_353 ++ primeLogChunk47_354 ++ primeLogChunk47_355 ++ primeLogChunk47_356 ++ primeLogChunk47_357 ++ primeLogChunk47_358 ++ primeLogChunk47_359
theorem primeLogGroupSound47_3001999_44 : Encloses (⟨12879513160,12879515940⟩ : NIV) ((primeLogGroup47_3001999_44.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_352 (primeLogSum47_append primeLogChunkSound47_3001999_353 (primeLogSum47_append primeLogChunkSound47_3001999_354 (primeLogSum47_append primeLogChunkSound47_3001999_355 (primeLogSum47_append primeLogChunkSound47_3001999_356 (primeLogSum47_append primeLogChunkSound47_3001999_357 (primeLogSum47_append primeLogChunkSound47_3001999_358 primeLogChunkSound47_3001999_359)))))))
  have hv : (NIV.add primeLogChunkIv47_352 (NIV.add primeLogChunkIv47_353 (NIV.add primeLogChunkIv47_354 (NIV.add primeLogChunkIv47_355 (NIV.add primeLogChunkIv47_356 (NIV.add primeLogChunkIv47_357 (NIV.add primeLogChunkIv47_358 primeLogChunkIv47_359))))))) = (⟨12879513160,12879515940⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_44, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_360 : Encloses primeLogChunkIv47_360 ((primeLogChunk47_360.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_360) (v := primeLogChunkIv47_360) (by
    have hall : primeLogChunk47_360.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_360
theorem primeLogChunkSound47_3001999_361 : Encloses primeLogChunkIv47_361 ((primeLogChunk47_361.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_361) (v := primeLogChunkIv47_361) (by
    have hall : primeLogChunk47_361.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_361
theorem primeLogChunkSound47_3001999_362 : Encloses primeLogChunkIv47_362 ((primeLogChunk47_362.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_362) (v := primeLogChunkIv47_362) (by
    have hall : primeLogChunk47_362.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_362
theorem primeLogChunkSound47_3001999_363 : Encloses primeLogChunkIv47_363 ((primeLogChunk47_363.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_363) (v := primeLogChunkIv47_363) (by
    have hall : primeLogChunk47_363.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_363
theorem primeLogChunkSound47_3001999_364 : Encloses primeLogChunkIv47_364 ((primeLogChunk47_364.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_364) (v := primeLogChunkIv47_364) (by
    have hall : primeLogChunk47_364.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_364
theorem primeLogChunkSound47_3001999_365 : Encloses primeLogChunkIv47_365 ((primeLogChunk47_365.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_365) (v := primeLogChunkIv47_365) (by
    have hall : primeLogChunk47_365.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_365
theorem primeLogChunkSound47_3001999_366 : Encloses primeLogChunkIv47_366 ((primeLogChunk47_366.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_366) (v := primeLogChunkIv47_366) (by
    have hall : primeLogChunk47_366.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_366
theorem primeLogChunkSound47_3001999_367 : Encloses primeLogChunkIv47_367 ((primeLogChunk47_367.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_367) (v := primeLogChunkIv47_367) (by
    have hall : primeLogChunk47_367.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_367

def primeLogGroup47_3001999_45 : List ℕ := primeLogChunk47_360 ++ primeLogChunk47_361 ++ primeLogChunk47_362 ++ primeLogChunk47_363 ++ primeLogChunk47_364 ++ primeLogChunk47_365 ++ primeLogChunk47_366 ++ primeLogChunk47_367
theorem primeLogGroupSound47_3001999_45 : Encloses (⟨12294260767,12294263538⟩ : NIV) ((primeLogGroup47_3001999_45.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_360 (primeLogSum47_append primeLogChunkSound47_3001999_361 (primeLogSum47_append primeLogChunkSound47_3001999_362 (primeLogSum47_append primeLogChunkSound47_3001999_363 (primeLogSum47_append primeLogChunkSound47_3001999_364 (primeLogSum47_append primeLogChunkSound47_3001999_365 (primeLogSum47_append primeLogChunkSound47_3001999_366 primeLogChunkSound47_3001999_367)))))))
  have hv : (NIV.add primeLogChunkIv47_360 (NIV.add primeLogChunkIv47_361 (NIV.add primeLogChunkIv47_362 (NIV.add primeLogChunkIv47_363 (NIV.add primeLogChunkIv47_364 (NIV.add primeLogChunkIv47_365 (NIV.add primeLogChunkIv47_366 primeLogChunkIv47_367))))))) = (⟨12294260767,12294263538⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_45, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_368 : Encloses primeLogChunkIv47_368 ((primeLogChunk47_368.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_368) (v := primeLogChunkIv47_368) (by
    have hall : primeLogChunk47_368.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_368
theorem primeLogChunkSound47_3001999_369 : Encloses primeLogChunkIv47_369 ((primeLogChunk47_369.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_369) (v := primeLogChunkIv47_369) (by
    have hall : primeLogChunk47_369.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_369
theorem primeLogChunkSound47_3001999_370 : Encloses primeLogChunkIv47_370 ((primeLogChunk47_370.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_370) (v := primeLogChunkIv47_370) (by
    have hall : primeLogChunk47_370.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_370
theorem primeLogChunkSound47_3001999_371 : Encloses primeLogChunkIv47_371 ((primeLogChunk47_371.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_371) (v := primeLogChunkIv47_371) (by
    have hall : primeLogChunk47_371.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_371
theorem primeLogChunkSound47_3001999_372 : Encloses primeLogChunkIv47_372 ((primeLogChunk47_372.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_372) (v := primeLogChunkIv47_372) (by
    have hall : primeLogChunk47_372.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_372
theorem primeLogChunkSound47_3001999_373 : Encloses primeLogChunkIv47_373 ((primeLogChunk47_373.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_373) (v := primeLogChunkIv47_373) (by
    have hall : primeLogChunk47_373.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_373
theorem primeLogChunkSound47_3001999_374 : Encloses primeLogChunkIv47_374 ((primeLogChunk47_374.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_374) (v := primeLogChunkIv47_374) (by
    have hall : primeLogChunk47_374.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_374
theorem primeLogChunkSound47_3001999_375 : Encloses primeLogChunkIv47_375 ((primeLogChunk47_375.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_375) (v := primeLogChunkIv47_375) (by
    have hall : primeLogChunk47_375.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_375

def primeLogGroup47_3001999_46 : List ℕ := primeLogChunk47_368 ++ primeLogChunk47_369 ++ primeLogChunk47_370 ++ primeLogChunk47_371 ++ primeLogChunk47_372 ++ primeLogChunk47_373 ++ primeLogChunk47_374 ++ primeLogChunk47_375
theorem primeLogGroupSound47_3001999_46 : Encloses (⟨11911246714,11911249515⟩ : NIV) ((primeLogGroup47_3001999_46.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_368 (primeLogSum47_append primeLogChunkSound47_3001999_369 (primeLogSum47_append primeLogChunkSound47_3001999_370 (primeLogSum47_append primeLogChunkSound47_3001999_371 (primeLogSum47_append primeLogChunkSound47_3001999_372 (primeLogSum47_append primeLogChunkSound47_3001999_373 (primeLogSum47_append primeLogChunkSound47_3001999_374 primeLogChunkSound47_3001999_375)))))))
  have hv : (NIV.add primeLogChunkIv47_368 (NIV.add primeLogChunkIv47_369 (NIV.add primeLogChunkIv47_370 (NIV.add primeLogChunkIv47_371 (NIV.add primeLogChunkIv47_372 (NIV.add primeLogChunkIv47_373 (NIV.add primeLogChunkIv47_374 primeLogChunkIv47_375))))))) = (⟨11911246714,11911249515⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_46, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_376 : Encloses primeLogChunkIv47_376 ((primeLogChunk47_376.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_376) (v := primeLogChunkIv47_376) (by
    have hall : primeLogChunk47_376.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_376
theorem primeLogChunkSound47_3001999_377 : Encloses primeLogChunkIv47_377 ((primeLogChunk47_377.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_377) (v := primeLogChunkIv47_377) (by
    have hall : primeLogChunk47_377.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_377
theorem primeLogChunkSound47_3001999_378 : Encloses primeLogChunkIv47_378 ((primeLogChunk47_378.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_378) (v := primeLogChunkIv47_378) (by
    have hall : primeLogChunk47_378.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_378
theorem primeLogChunkSound47_3001999_379 : Encloses primeLogChunkIv47_379 ((primeLogChunk47_379.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_379) (v := primeLogChunkIv47_379) (by
    have hall : primeLogChunk47_379.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_379
theorem primeLogChunkSound47_3001999_380 : Encloses primeLogChunkIv47_380 ((primeLogChunk47_380.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_380) (v := primeLogChunkIv47_380) (by
    have hall : primeLogChunk47_380.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_380
theorem primeLogChunkSound47_3001999_381 : Encloses primeLogChunkIv47_381 ((primeLogChunk47_381.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_381) (v := primeLogChunkIv47_381) (by
    have hall : primeLogChunk47_381.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_381
theorem primeLogChunkSound47_3001999_382 : Encloses primeLogChunkIv47_382 ((primeLogChunk47_382.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_382) (v := primeLogChunkIv47_382) (by
    have hall : primeLogChunk47_382.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_382
theorem primeLogChunkSound47_3001999_383 : Encloses primeLogChunkIv47_383 ((primeLogChunk47_383.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_383) (v := primeLogChunkIv47_383) (by
    have hall : primeLogChunk47_383.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_383

def primeLogGroup47_3001999_47 : List ℕ := primeLogChunk47_376 ++ primeLogChunk47_377 ++ primeLogChunk47_378 ++ primeLogChunk47_379 ++ primeLogChunk47_380 ++ primeLogChunk47_381 ++ primeLogChunk47_382 ++ primeLogChunk47_383
theorem primeLogGroupSound47_3001999_47 : Encloses (⟨11310039713,11310042485⟩ : NIV) ((primeLogGroup47_3001999_47.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_376 (primeLogSum47_append primeLogChunkSound47_3001999_377 (primeLogSum47_append primeLogChunkSound47_3001999_378 (primeLogSum47_append primeLogChunkSound47_3001999_379 (primeLogSum47_append primeLogChunkSound47_3001999_380 (primeLogSum47_append primeLogChunkSound47_3001999_381 (primeLogSum47_append primeLogChunkSound47_3001999_382 primeLogChunkSound47_3001999_383)))))))
  have hv : (NIV.add primeLogChunkIv47_376 (NIV.add primeLogChunkIv47_377 (NIV.add primeLogChunkIv47_378 (NIV.add primeLogChunkIv47_379 (NIV.add primeLogChunkIv47_380 (NIV.add primeLogChunkIv47_381 (NIV.add primeLogChunkIv47_382 primeLogChunkIv47_383))))))) = (⟨11310039713,11310042485⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_47, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_384 : Encloses primeLogChunkIv47_384 ((primeLogChunk47_384.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_384) (v := primeLogChunkIv47_384) (by
    have hall : primeLogChunk47_384.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_384
theorem primeLogChunkSound47_3001999_385 : Encloses primeLogChunkIv47_385 ((primeLogChunk47_385.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_385) (v := primeLogChunkIv47_385) (by
    have hall : primeLogChunk47_385.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_385
theorem primeLogChunkSound47_3001999_386 : Encloses primeLogChunkIv47_386 ((primeLogChunk47_386.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_386) (v := primeLogChunkIv47_386) (by
    have hall : primeLogChunk47_386.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_386
theorem primeLogChunkSound47_3001999_387 : Encloses primeLogChunkIv47_387 ((primeLogChunk47_387.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_387) (v := primeLogChunkIv47_387) (by
    have hall : primeLogChunk47_387.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_387
theorem primeLogChunkSound47_3001999_388 : Encloses primeLogChunkIv47_388 ((primeLogChunk47_388.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_388) (v := primeLogChunkIv47_388) (by
    have hall : primeLogChunk47_388.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_388
theorem primeLogChunkSound47_3001999_389 : Encloses primeLogChunkIv47_389 ((primeLogChunk47_389.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_389) (v := primeLogChunkIv47_389) (by
    have hall : primeLogChunk47_389.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_389
theorem primeLogChunkSound47_3001999_390 : Encloses primeLogChunkIv47_390 ((primeLogChunk47_390.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_390) (v := primeLogChunkIv47_390) (by
    have hall : primeLogChunk47_390.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_390
theorem primeLogChunkSound47_3001999_391 : Encloses primeLogChunkIv47_391 ((primeLogChunk47_391.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_391) (v := primeLogChunkIv47_391) (by
    have hall : primeLogChunk47_391.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_391

def primeLogGroup47_3001999_48 : List ℕ := primeLogChunk47_384 ++ primeLogChunk47_385 ++ primeLogChunk47_386 ++ primeLogChunk47_387 ++ primeLogChunk47_388 ++ primeLogChunk47_389 ++ primeLogChunk47_390 ++ primeLogChunk47_391
theorem primeLogGroupSound47_3001999_48 : Encloses (⟨10905779488,10905782272⟩ : NIV) ((primeLogGroup47_3001999_48.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_384 (primeLogSum47_append primeLogChunkSound47_3001999_385 (primeLogSum47_append primeLogChunkSound47_3001999_386 (primeLogSum47_append primeLogChunkSound47_3001999_387 (primeLogSum47_append primeLogChunkSound47_3001999_388 (primeLogSum47_append primeLogChunkSound47_3001999_389 (primeLogSum47_append primeLogChunkSound47_3001999_390 primeLogChunkSound47_3001999_391)))))))
  have hv : (NIV.add primeLogChunkIv47_384 (NIV.add primeLogChunkIv47_385 (NIV.add primeLogChunkIv47_386 (NIV.add primeLogChunkIv47_387 (NIV.add primeLogChunkIv47_388 (NIV.add primeLogChunkIv47_389 (NIV.add primeLogChunkIv47_390 primeLogChunkIv47_391))))))) = (⟨10905779488,10905782272⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_48, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_392 : Encloses primeLogChunkIv47_392 ((primeLogChunk47_392.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_392) (v := primeLogChunkIv47_392) (by
    have hall : primeLogChunk47_392.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_392
theorem primeLogChunkSound47_3001999_393 : Encloses primeLogChunkIv47_393 ((primeLogChunk47_393.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_393) (v := primeLogChunkIv47_393) (by
    have hall : primeLogChunk47_393.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_393
theorem primeLogChunkSound47_3001999_394 : Encloses primeLogChunkIv47_394 ((primeLogChunk47_394.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_394) (v := primeLogChunkIv47_394) (by
    have hall : primeLogChunk47_394.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_394
theorem primeLogChunkSound47_3001999_395 : Encloses primeLogChunkIv47_395 ((primeLogChunk47_395.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_395) (v := primeLogChunkIv47_395) (by
    have hall : primeLogChunk47_395.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_395
theorem primeLogChunkSound47_3001999_396 : Encloses primeLogChunkIv47_396 ((primeLogChunk47_396.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_396) (v := primeLogChunkIv47_396) (by
    have hall : primeLogChunk47_396.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_396
theorem primeLogChunkSound47_3001999_397 : Encloses primeLogChunkIv47_397 ((primeLogChunk47_397.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_397) (v := primeLogChunkIv47_397) (by
    have hall : primeLogChunk47_397.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_397
theorem primeLogChunkSound47_3001999_398 : Encloses primeLogChunkIv47_398 ((primeLogChunk47_398.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_398) (v := primeLogChunkIv47_398) (by
    have hall : primeLogChunk47_398.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_398
theorem primeLogChunkSound47_3001999_399 : Encloses primeLogChunkIv47_399 ((primeLogChunk47_399.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_399) (v := primeLogChunkIv47_399) (by
    have hall : primeLogChunk47_399.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_399

def primeLogGroup47_3001999_49 : List ℕ := primeLogChunk47_392 ++ primeLogChunk47_393 ++ primeLogChunk47_394 ++ primeLogChunk47_395 ++ primeLogChunk47_396 ++ primeLogChunk47_397 ++ primeLogChunk47_398 ++ primeLogChunk47_399
theorem primeLogGroupSound47_3001999_49 : Encloses (⟨10270587020,10270589748⟩ : NIV) ((primeLogGroup47_3001999_49.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_392 (primeLogSum47_append primeLogChunkSound47_3001999_393 (primeLogSum47_append primeLogChunkSound47_3001999_394 (primeLogSum47_append primeLogChunkSound47_3001999_395 (primeLogSum47_append primeLogChunkSound47_3001999_396 (primeLogSum47_append primeLogChunkSound47_3001999_397 (primeLogSum47_append primeLogChunkSound47_3001999_398 primeLogChunkSound47_3001999_399)))))))
  have hv : (NIV.add primeLogChunkIv47_392 (NIV.add primeLogChunkIv47_393 (NIV.add primeLogChunkIv47_394 (NIV.add primeLogChunkIv47_395 (NIV.add primeLogChunkIv47_396 (NIV.add primeLogChunkIv47_397 (NIV.add primeLogChunkIv47_398 primeLogChunkIv47_399))))))) = (⟨10270587020,10270589748⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_49, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_400 : Encloses primeLogChunkIv47_400 ((primeLogChunk47_400.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_400) (v := primeLogChunkIv47_400) (by
    have hall : primeLogChunk47_400.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_400
theorem primeLogChunkSound47_3001999_401 : Encloses primeLogChunkIv47_401 ((primeLogChunk47_401.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_401) (v := primeLogChunkIv47_401) (by
    have hall : primeLogChunk47_401.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_401
theorem primeLogChunkSound47_3001999_402 : Encloses primeLogChunkIv47_402 ((primeLogChunk47_402.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_402) (v := primeLogChunkIv47_402) (by
    have hall : primeLogChunk47_402.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_402
theorem primeLogChunkSound47_3001999_403 : Encloses primeLogChunkIv47_403 ((primeLogChunk47_403.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_403) (v := primeLogChunkIv47_403) (by
    have hall : primeLogChunk47_403.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_403
theorem primeLogChunkSound47_3001999_404 : Encloses primeLogChunkIv47_404 ((primeLogChunk47_404.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_404) (v := primeLogChunkIv47_404) (by
    have hall : primeLogChunk47_404.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_404
theorem primeLogChunkSound47_3001999_405 : Encloses primeLogChunkIv47_405 ((primeLogChunk47_405.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_405) (v := primeLogChunkIv47_405) (by
    have hall : primeLogChunk47_405.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_405
theorem primeLogChunkSound47_3001999_406 : Encloses primeLogChunkIv47_406 ((primeLogChunk47_406.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_406) (v := primeLogChunkIv47_406) (by
    have hall : primeLogChunk47_406.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_406
theorem primeLogChunkSound47_3001999_407 : Encloses primeLogChunkIv47_407 ((primeLogChunk47_407.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_407) (v := primeLogChunkIv47_407) (by
    have hall : primeLogChunk47_407.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_407

def primeLogGroup47_3001999_50 : List ℕ := primeLogChunk47_400 ++ primeLogChunk47_401 ++ primeLogChunk47_402 ++ primeLogChunk47_403 ++ primeLogChunk47_404 ++ primeLogChunk47_405 ++ primeLogChunk47_406 ++ primeLogChunk47_407
theorem primeLogGroupSound47_3001999_50 : Encloses (⟨10129981813,10129984611⟩ : NIV) ((primeLogGroup47_3001999_50.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_400 (primeLogSum47_append primeLogChunkSound47_3001999_401 (primeLogSum47_append primeLogChunkSound47_3001999_402 (primeLogSum47_append primeLogChunkSound47_3001999_403 (primeLogSum47_append primeLogChunkSound47_3001999_404 (primeLogSum47_append primeLogChunkSound47_3001999_405 (primeLogSum47_append primeLogChunkSound47_3001999_406 primeLogChunkSound47_3001999_407)))))))
  have hv : (NIV.add primeLogChunkIv47_400 (NIV.add primeLogChunkIv47_401 (NIV.add primeLogChunkIv47_402 (NIV.add primeLogChunkIv47_403 (NIV.add primeLogChunkIv47_404 (NIV.add primeLogChunkIv47_405 (NIV.add primeLogChunkIv47_406 primeLogChunkIv47_407))))))) = (⟨10129981813,10129984611⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_50, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_408 : Encloses primeLogChunkIv47_408 ((primeLogChunk47_408.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_408) (v := primeLogChunkIv47_408) (by
    have hall : primeLogChunk47_408.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_408
theorem primeLogChunkSound47_3001999_409 : Encloses primeLogChunkIv47_409 ((primeLogChunk47_409.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_409) (v := primeLogChunkIv47_409) (by
    have hall : primeLogChunk47_409.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_409
theorem primeLogChunkSound47_3001999_410 : Encloses primeLogChunkIv47_410 ((primeLogChunk47_410.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_410) (v := primeLogChunkIv47_410) (by
    have hall : primeLogChunk47_410.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_410
theorem primeLogChunkSound47_3001999_411 : Encloses primeLogChunkIv47_411 ((primeLogChunk47_411.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_411) (v := primeLogChunkIv47_411) (by
    have hall : primeLogChunk47_411.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_411
theorem primeLogChunkSound47_3001999_412 : Encloses primeLogChunkIv47_412 ((primeLogChunk47_412.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_412) (v := primeLogChunkIv47_412) (by
    have hall : primeLogChunk47_412.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_412
theorem primeLogChunkSound47_3001999_413 : Encloses primeLogChunkIv47_413 ((primeLogChunk47_413.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_413) (v := primeLogChunkIv47_413) (by
    have hall : primeLogChunk47_413.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_413
theorem primeLogChunkSound47_3001999_414 : Encloses primeLogChunkIv47_414 ((primeLogChunk47_414.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_414) (v := primeLogChunkIv47_414) (by
    have hall : primeLogChunk47_414.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_414
theorem primeLogChunkSound47_3001999_415 : Encloses primeLogChunkIv47_415 ((primeLogChunk47_415.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_415) (v := primeLogChunkIv47_415) (by
    have hall : primeLogChunk47_415.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_415

def primeLogGroup47_3001999_51 : List ℕ := primeLogChunk47_408 ++ primeLogChunk47_409 ++ primeLogChunk47_410 ++ primeLogChunk47_411 ++ primeLogChunk47_412 ++ primeLogChunk47_413 ++ primeLogChunk47_414 ++ primeLogChunk47_415
theorem primeLogGroupSound47_3001999_51 : Encloses (⟨9527894012,9527896746⟩ : NIV) ((primeLogGroup47_3001999_51.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_408 (primeLogSum47_append primeLogChunkSound47_3001999_409 (primeLogSum47_append primeLogChunkSound47_3001999_410 (primeLogSum47_append primeLogChunkSound47_3001999_411 (primeLogSum47_append primeLogChunkSound47_3001999_412 (primeLogSum47_append primeLogChunkSound47_3001999_413 (primeLogSum47_append primeLogChunkSound47_3001999_414 primeLogChunkSound47_3001999_415)))))))
  have hv : (NIV.add primeLogChunkIv47_408 (NIV.add primeLogChunkIv47_409 (NIV.add primeLogChunkIv47_410 (NIV.add primeLogChunkIv47_411 (NIV.add primeLogChunkIv47_412 (NIV.add primeLogChunkIv47_413 (NIV.add primeLogChunkIv47_414 primeLogChunkIv47_415))))))) = (⟨9527894012,9527896746⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_51, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_416 : Encloses primeLogChunkIv47_416 ((primeLogChunk47_416.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_416) (v := primeLogChunkIv47_416) (by
    have hall : primeLogChunk47_416.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_416
theorem primeLogChunkSound47_3001999_417 : Encloses primeLogChunkIv47_417 ((primeLogChunk47_417.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_417) (v := primeLogChunkIv47_417) (by
    have hall : primeLogChunk47_417.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_417
theorem primeLogChunkSound47_3001999_418 : Encloses primeLogChunkIv47_418 ((primeLogChunk47_418.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_418) (v := primeLogChunkIv47_418) (by
    have hall : primeLogChunk47_418.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_418
theorem primeLogChunkSound47_3001999_419 : Encloses primeLogChunkIv47_419 ((primeLogChunk47_419.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_419) (v := primeLogChunkIv47_419) (by
    have hall : primeLogChunk47_419.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_419
theorem primeLogChunkSound47_3001999_420 : Encloses primeLogChunkIv47_420 ((primeLogChunk47_420.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_420) (v := primeLogChunkIv47_420) (by
    have hall : primeLogChunk47_420.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_420
theorem primeLogChunkSound47_3001999_421 : Encloses primeLogChunkIv47_421 ((primeLogChunk47_421.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_421) (v := primeLogChunkIv47_421) (by
    have hall : primeLogChunk47_421.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_421
theorem primeLogChunkSound47_3001999_422 : Encloses primeLogChunkIv47_422 ((primeLogChunk47_422.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_422) (v := primeLogChunkIv47_422) (by
    have hall : primeLogChunk47_422.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_422
theorem primeLogChunkSound47_3001999_423 : Encloses primeLogChunkIv47_423 ((primeLogChunk47_423.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_423) (v := primeLogChunkIv47_423) (by
    have hall : primeLogChunk47_423.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_423

def primeLogGroup47_3001999_52 : List ℕ := primeLogChunk47_416 ++ primeLogChunk47_417 ++ primeLogChunk47_418 ++ primeLogChunk47_419 ++ primeLogChunk47_420 ++ primeLogChunk47_421 ++ primeLogChunk47_422 ++ primeLogChunk47_423
theorem primeLogGroupSound47_3001999_52 : Encloses (⟨9207834675,9207837418⟩ : NIV) ((primeLogGroup47_3001999_52.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_416 (primeLogSum47_append primeLogChunkSound47_3001999_417 (primeLogSum47_append primeLogChunkSound47_3001999_418 (primeLogSum47_append primeLogChunkSound47_3001999_419 (primeLogSum47_append primeLogChunkSound47_3001999_420 (primeLogSum47_append primeLogChunkSound47_3001999_421 (primeLogSum47_append primeLogChunkSound47_3001999_422 primeLogChunkSound47_3001999_423)))))))
  have hv : (NIV.add primeLogChunkIv47_416 (NIV.add primeLogChunkIv47_417 (NIV.add primeLogChunkIv47_418 (NIV.add primeLogChunkIv47_419 (NIV.add primeLogChunkIv47_420 (NIV.add primeLogChunkIv47_421 (NIV.add primeLogChunkIv47_422 primeLogChunkIv47_423))))))) = (⟨9207834675,9207837418⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_52, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_424 : Encloses primeLogChunkIv47_424 ((primeLogChunk47_424.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_424) (v := primeLogChunkIv47_424) (by
    have hall : primeLogChunk47_424.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_424
theorem primeLogChunkSound47_3001999_425 : Encloses primeLogChunkIv47_425 ((primeLogChunk47_425.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_425) (v := primeLogChunkIv47_425) (by
    have hall : primeLogChunk47_425.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_425
theorem primeLogChunkSound47_3001999_426 : Encloses primeLogChunkIv47_426 ((primeLogChunk47_426.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_426) (v := primeLogChunkIv47_426) (by
    have hall : primeLogChunk47_426.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_426
theorem primeLogChunkSound47_3001999_427 : Encloses primeLogChunkIv47_427 ((primeLogChunk47_427.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_427) (v := primeLogChunkIv47_427) (by
    have hall : primeLogChunk47_427.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_427
theorem primeLogChunkSound47_3001999_428 : Encloses primeLogChunkIv47_428 ((primeLogChunk47_428.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_428) (v := primeLogChunkIv47_428) (by
    have hall : primeLogChunk47_428.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_428
theorem primeLogChunkSound47_3001999_429 : Encloses primeLogChunkIv47_429 ((primeLogChunk47_429.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_429) (v := primeLogChunkIv47_429) (by
    have hall : primeLogChunk47_429.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_429
theorem primeLogChunkSound47_3001999_430 : Encloses primeLogChunkIv47_430 ((primeLogChunk47_430.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_430) (v := primeLogChunkIv47_430) (by
    have hall : primeLogChunk47_430.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_430
theorem primeLogChunkSound47_3001999_431 : Encloses primeLogChunkIv47_431 ((primeLogChunk47_431.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_431) (v := primeLogChunkIv47_431) (by
    have hall : primeLogChunk47_431.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_431

def primeLogGroup47_3001999_53 : List ℕ := primeLogChunk47_424 ++ primeLogChunk47_425 ++ primeLogChunk47_426 ++ primeLogChunk47_427 ++ primeLogChunk47_428 ++ primeLogChunk47_429 ++ primeLogChunk47_430 ++ primeLogChunk47_431
theorem primeLogGroupSound47_3001999_53 : Encloses (⟨8901077575,8901080326⟩ : NIV) ((primeLogGroup47_3001999_53.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_424 (primeLogSum47_append primeLogChunkSound47_3001999_425 (primeLogSum47_append primeLogChunkSound47_3001999_426 (primeLogSum47_append primeLogChunkSound47_3001999_427 (primeLogSum47_append primeLogChunkSound47_3001999_428 (primeLogSum47_append primeLogChunkSound47_3001999_429 (primeLogSum47_append primeLogChunkSound47_3001999_430 primeLogChunkSound47_3001999_431)))))))
  have hv : (NIV.add primeLogChunkIv47_424 (NIV.add primeLogChunkIv47_425 (NIV.add primeLogChunkIv47_426 (NIV.add primeLogChunkIv47_427 (NIV.add primeLogChunkIv47_428 (NIV.add primeLogChunkIv47_429 (NIV.add primeLogChunkIv47_430 primeLogChunkIv47_431))))))) = (⟨8901077575,8901080326⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_53, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_432 : Encloses primeLogChunkIv47_432 ((primeLogChunk47_432.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_432) (v := primeLogChunkIv47_432) (by
    have hall : primeLogChunk47_432.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_432
theorem primeLogChunkSound47_3001999_433 : Encloses primeLogChunkIv47_433 ((primeLogChunk47_433.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_433) (v := primeLogChunkIv47_433) (by
    have hall : primeLogChunk47_433.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_433
theorem primeLogChunkSound47_3001999_434 : Encloses primeLogChunkIv47_434 ((primeLogChunk47_434.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_434) (v := primeLogChunkIv47_434) (by
    have hall : primeLogChunk47_434.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_434
theorem primeLogChunkSound47_3001999_435 : Encloses primeLogChunkIv47_435 ((primeLogChunk47_435.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_435) (v := primeLogChunkIv47_435) (by
    have hall : primeLogChunk47_435.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_435
theorem primeLogChunkSound47_3001999_436 : Encloses primeLogChunkIv47_436 ((primeLogChunk47_436.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_436) (v := primeLogChunkIv47_436) (by
    have hall : primeLogChunk47_436.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_436
theorem primeLogChunkSound47_3001999_437 : Encloses primeLogChunkIv47_437 ((primeLogChunk47_437.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_437) (v := primeLogChunkIv47_437) (by
    have hall : primeLogChunk47_437.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_437
theorem primeLogChunkSound47_3001999_438 : Encloses primeLogChunkIv47_438 ((primeLogChunk47_438.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_438) (v := primeLogChunkIv47_438) (by
    have hall : primeLogChunk47_438.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_438
theorem primeLogChunkSound47_3001999_439 : Encloses primeLogChunkIv47_439 ((primeLogChunk47_439.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_439) (v := primeLogChunkIv47_439) (by
    have hall : primeLogChunk47_439.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_439

def primeLogGroup47_3001999_54 : List ℕ := primeLogChunk47_432 ++ primeLogChunk47_433 ++ primeLogChunk47_434 ++ primeLogChunk47_435 ++ primeLogChunk47_436 ++ primeLogChunk47_437 ++ primeLogChunk47_438 ++ primeLogChunk47_439
theorem primeLogGroupSound47_3001999_54 : Encloses (⟨8589526531,8589529283⟩ : NIV) ((primeLogGroup47_3001999_54.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_432 (primeLogSum47_append primeLogChunkSound47_3001999_433 (primeLogSum47_append primeLogChunkSound47_3001999_434 (primeLogSum47_append primeLogChunkSound47_3001999_435 (primeLogSum47_append primeLogChunkSound47_3001999_436 (primeLogSum47_append primeLogChunkSound47_3001999_437 (primeLogSum47_append primeLogChunkSound47_3001999_438 primeLogChunkSound47_3001999_439)))))))
  have hv : (NIV.add primeLogChunkIv47_432 (NIV.add primeLogChunkIv47_433 (NIV.add primeLogChunkIv47_434 (NIV.add primeLogChunkIv47_435 (NIV.add primeLogChunkIv47_436 (NIV.add primeLogChunkIv47_437 (NIV.add primeLogChunkIv47_438 primeLogChunkIv47_439))))))) = (⟨8589526531,8589529283⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_54, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_440 : Encloses primeLogChunkIv47_440 ((primeLogChunk47_440.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_440) (v := primeLogChunkIv47_440) (by
    have hall : primeLogChunk47_440.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_440
theorem primeLogChunkSound47_3001999_441 : Encloses primeLogChunkIv47_441 ((primeLogChunk47_441.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_441) (v := primeLogChunkIv47_441) (by
    have hall : primeLogChunk47_441.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_441
theorem primeLogChunkSound47_3001999_442 : Encloses primeLogChunkIv47_442 ((primeLogChunk47_442.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_442) (v := primeLogChunkIv47_442) (by
    have hall : primeLogChunk47_442.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_442
theorem primeLogChunkSound47_3001999_443 : Encloses primeLogChunkIv47_443 ((primeLogChunk47_443.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_443) (v := primeLogChunkIv47_443) (by
    have hall : primeLogChunk47_443.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_443
theorem primeLogChunkSound47_3001999_444 : Encloses primeLogChunkIv47_444 ((primeLogChunk47_444.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_444) (v := primeLogChunkIv47_444) (by
    have hall : primeLogChunk47_444.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_444
theorem primeLogChunkSound47_3001999_445 : Encloses primeLogChunkIv47_445 ((primeLogChunk47_445.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_445) (v := primeLogChunkIv47_445) (by
    have hall : primeLogChunk47_445.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_445
theorem primeLogChunkSound47_3001999_446 : Encloses primeLogChunkIv47_446 ((primeLogChunk47_446.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_446) (v := primeLogChunkIv47_446) (by
    have hall : primeLogChunk47_446.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_446
theorem primeLogChunkSound47_3001999_447 : Encloses primeLogChunkIv47_447 ((primeLogChunk47_447.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_447) (v := primeLogChunkIv47_447) (by
    have hall : primeLogChunk47_447.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_447

def primeLogGroup47_3001999_55 : List ℕ := primeLogChunk47_440 ++ primeLogChunk47_441 ++ primeLogChunk47_442 ++ primeLogChunk47_443 ++ primeLogChunk47_444 ++ primeLogChunk47_445 ++ primeLogChunk47_446 ++ primeLogChunk47_447
theorem primeLogGroupSound47_3001999_55 : Encloses (⟨8140095635,8140098337⟩ : NIV) ((primeLogGroup47_3001999_55.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_440 (primeLogSum47_append primeLogChunkSound47_3001999_441 (primeLogSum47_append primeLogChunkSound47_3001999_442 (primeLogSum47_append primeLogChunkSound47_3001999_443 (primeLogSum47_append primeLogChunkSound47_3001999_444 (primeLogSum47_append primeLogChunkSound47_3001999_445 (primeLogSum47_append primeLogChunkSound47_3001999_446 primeLogChunkSound47_3001999_447)))))))
  have hv : (NIV.add primeLogChunkIv47_440 (NIV.add primeLogChunkIv47_441 (NIV.add primeLogChunkIv47_442 (NIV.add primeLogChunkIv47_443 (NIV.add primeLogChunkIv47_444 (NIV.add primeLogChunkIv47_445 (NIV.add primeLogChunkIv47_446 primeLogChunkIv47_447))))))) = (⟨8140095635,8140098337⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_55, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_448 : Encloses primeLogChunkIv47_448 ((primeLogChunk47_448.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_448) (v := primeLogChunkIv47_448) (by
    have hall : primeLogChunk47_448.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_448
theorem primeLogChunkSound47_3001999_449 : Encloses primeLogChunkIv47_449 ((primeLogChunk47_449.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_449) (v := primeLogChunkIv47_449) (by
    have hall : primeLogChunk47_449.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_449
theorem primeLogChunkSound47_3001999_450 : Encloses primeLogChunkIv47_450 ((primeLogChunk47_450.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_450) (v := primeLogChunkIv47_450) (by
    have hall : primeLogChunk47_450.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_450
theorem primeLogChunkSound47_3001999_451 : Encloses primeLogChunkIv47_451 ((primeLogChunk47_451.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_451) (v := primeLogChunkIv47_451) (by
    have hall : primeLogChunk47_451.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_451
theorem primeLogChunkSound47_3001999_452 : Encloses primeLogChunkIv47_452 ((primeLogChunk47_452.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_452) (v := primeLogChunkIv47_452) (by
    have hall : primeLogChunk47_452.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_452
theorem primeLogChunkSound47_3001999_453 : Encloses primeLogChunkIv47_453 ((primeLogChunk47_453.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_453) (v := primeLogChunkIv47_453) (by
    have hall : primeLogChunk47_453.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_453
theorem primeLogChunkSound47_3001999_454 : Encloses primeLogChunkIv47_454 ((primeLogChunk47_454.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_454) (v := primeLogChunkIv47_454) (by
    have hall : primeLogChunk47_454.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_454
theorem primeLogChunkSound47_3001999_455 : Encloses primeLogChunkIv47_455 ((primeLogChunk47_455.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_455) (v := primeLogChunkIv47_455) (by
    have hall : primeLogChunk47_455.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_455

def primeLogGroup47_3001999_56 : List ℕ := primeLogChunk47_448 ++ primeLogChunk47_449 ++ primeLogChunk47_450 ++ primeLogChunk47_451 ++ primeLogChunk47_452 ++ primeLogChunk47_453 ++ primeLogChunk47_454 ++ primeLogChunk47_455
theorem primeLogGroupSound47_3001999_56 : Encloses (⟨8029804241,8029807001⟩ : NIV) ((primeLogGroup47_3001999_56.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_448 (primeLogSum47_append primeLogChunkSound47_3001999_449 (primeLogSum47_append primeLogChunkSound47_3001999_450 (primeLogSum47_append primeLogChunkSound47_3001999_451 (primeLogSum47_append primeLogChunkSound47_3001999_452 (primeLogSum47_append primeLogChunkSound47_3001999_453 (primeLogSum47_append primeLogChunkSound47_3001999_454 primeLogChunkSound47_3001999_455)))))))
  have hv : (NIV.add primeLogChunkIv47_448 (NIV.add primeLogChunkIv47_449 (NIV.add primeLogChunkIv47_450 (NIV.add primeLogChunkIv47_451 (NIV.add primeLogChunkIv47_452 (NIV.add primeLogChunkIv47_453 (NIV.add primeLogChunkIv47_454 primeLogChunkIv47_455))))))) = (⟨8029804241,8029807001⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_56, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_456 : Encloses primeLogChunkIv47_456 ((primeLogChunk47_456.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_456) (v := primeLogChunkIv47_456) (by
    have hall : primeLogChunk47_456.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_456
theorem primeLogChunkSound47_3001999_457 : Encloses primeLogChunkIv47_457 ((primeLogChunk47_457.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_457) (v := primeLogChunkIv47_457) (by
    have hall : primeLogChunk47_457.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_457
theorem primeLogChunkSound47_3001999_458 : Encloses primeLogChunkIv47_458 ((primeLogChunk47_458.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_458) (v := primeLogChunkIv47_458) (by
    have hall : primeLogChunk47_458.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_458
theorem primeLogChunkSound47_3001999_459 : Encloses primeLogChunkIv47_459 ((primeLogChunk47_459.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_459) (v := primeLogChunkIv47_459) (by
    have hall : primeLogChunk47_459.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_459
theorem primeLogChunkSound47_3001999_460 : Encloses primeLogChunkIv47_460 ((primeLogChunk47_460.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_460) (v := primeLogChunkIv47_460) (by
    have hall : primeLogChunk47_460.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_460
theorem primeLogChunkSound47_3001999_461 : Encloses primeLogChunkIv47_461 ((primeLogChunk47_461.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_461) (v := primeLogChunkIv47_461) (by
    have hall : primeLogChunk47_461.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_461
theorem primeLogChunkSound47_3001999_462 : Encloses primeLogChunkIv47_462 ((primeLogChunk47_462.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_462) (v := primeLogChunkIv47_462) (by
    have hall : primeLogChunk47_462.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_462
theorem primeLogChunkSound47_3001999_463 : Encloses primeLogChunkIv47_463 ((primeLogChunk47_463.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_463) (v := primeLogChunkIv47_463) (by
    have hall : primeLogChunk47_463.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_463

def primeLogGroup47_3001999_57 : List ℕ := primeLogChunk47_456 ++ primeLogChunk47_457 ++ primeLogChunk47_458 ++ primeLogChunk47_459 ++ primeLogChunk47_460 ++ primeLogChunk47_461 ++ primeLogChunk47_462 ++ primeLogChunk47_463
theorem primeLogGroupSound47_3001999_57 : Encloses (⟨7723688559,7723691306⟩ : NIV) ((primeLogGroup47_3001999_57.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_456 (primeLogSum47_append primeLogChunkSound47_3001999_457 (primeLogSum47_append primeLogChunkSound47_3001999_458 (primeLogSum47_append primeLogChunkSound47_3001999_459 (primeLogSum47_append primeLogChunkSound47_3001999_460 (primeLogSum47_append primeLogChunkSound47_3001999_461 (primeLogSum47_append primeLogChunkSound47_3001999_462 primeLogChunkSound47_3001999_463)))))))
  have hv : (NIV.add primeLogChunkIv47_456 (NIV.add primeLogChunkIv47_457 (NIV.add primeLogChunkIv47_458 (NIV.add primeLogChunkIv47_459 (NIV.add primeLogChunkIv47_460 (NIV.add primeLogChunkIv47_461 (NIV.add primeLogChunkIv47_462 primeLogChunkIv47_463))))))) = (⟨7723688559,7723691306⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_57, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_464 : Encloses primeLogChunkIv47_464 ((primeLogChunk47_464.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_464) (v := primeLogChunkIv47_464) (by
    have hall : primeLogChunk47_464.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_464
theorem primeLogChunkSound47_3001999_465 : Encloses primeLogChunkIv47_465 ((primeLogChunk47_465.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_465) (v := primeLogChunkIv47_465) (by
    have hall : primeLogChunk47_465.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_465
theorem primeLogChunkSound47_3001999_466 : Encloses primeLogChunkIv47_466 ((primeLogChunk47_466.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_466) (v := primeLogChunkIv47_466) (by
    have hall : primeLogChunk47_466.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_466
theorem primeLogChunkSound47_3001999_467 : Encloses primeLogChunkIv47_467 ((primeLogChunk47_467.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_467) (v := primeLogChunkIv47_467) (by
    have hall : primeLogChunk47_467.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_467
theorem primeLogChunkSound47_3001999_468 : Encloses primeLogChunkIv47_468 ((primeLogChunk47_468.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_468) (v := primeLogChunkIv47_468) (by
    have hall : primeLogChunk47_468.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_468
theorem primeLogChunkSound47_3001999_469 : Encloses primeLogChunkIv47_469 ((primeLogChunk47_469.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_469) (v := primeLogChunkIv47_469) (by
    have hall : primeLogChunk47_469.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_469
theorem primeLogChunkSound47_3001999_470 : Encloses primeLogChunkIv47_470 ((primeLogChunk47_470.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_470) (v := primeLogChunkIv47_470) (by
    have hall : primeLogChunk47_470.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_470
theorem primeLogChunkSound47_3001999_471 : Encloses primeLogChunkIv47_471 ((primeLogChunk47_471.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_471) (v := primeLogChunkIv47_471) (by
    have hall : primeLogChunk47_471.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_471

def primeLogGroup47_3001999_58 : List ℕ := primeLogChunk47_464 ++ primeLogChunk47_465 ++ primeLogChunk47_466 ++ primeLogChunk47_467 ++ primeLogChunk47_468 ++ primeLogChunk47_469 ++ primeLogChunk47_470 ++ primeLogChunk47_471
theorem primeLogGroupSound47_3001999_58 : Encloses (⟨7310171878,7310174567⟩ : NIV) ((primeLogGroup47_3001999_58.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_464 (primeLogSum47_append primeLogChunkSound47_3001999_465 (primeLogSum47_append primeLogChunkSound47_3001999_466 (primeLogSum47_append primeLogChunkSound47_3001999_467 (primeLogSum47_append primeLogChunkSound47_3001999_468 (primeLogSum47_append primeLogChunkSound47_3001999_469 (primeLogSum47_append primeLogChunkSound47_3001999_470 primeLogChunkSound47_3001999_471)))))))
  have hv : (NIV.add primeLogChunkIv47_464 (NIV.add primeLogChunkIv47_465 (NIV.add primeLogChunkIv47_466 (NIV.add primeLogChunkIv47_467 (NIV.add primeLogChunkIv47_468 (NIV.add primeLogChunkIv47_469 (NIV.add primeLogChunkIv47_470 primeLogChunkIv47_471))))))) = (⟨7310171878,7310174567⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_58, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_472 : Encloses primeLogChunkIv47_472 ((primeLogChunk47_472.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_472) (v := primeLogChunkIv47_472) (by
    have hall : primeLogChunk47_472.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_472
theorem primeLogChunkSound47_3001999_473 : Encloses primeLogChunkIv47_473 ((primeLogChunk47_473.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_473) (v := primeLogChunkIv47_473) (by
    have hall : primeLogChunk47_473.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_473
theorem primeLogChunkSound47_3001999_474 : Encloses primeLogChunkIv47_474 ((primeLogChunk47_474.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_474) (v := primeLogChunkIv47_474) (by
    have hall : primeLogChunk47_474.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_474
theorem primeLogChunkSound47_3001999_475 : Encloses primeLogChunkIv47_475 ((primeLogChunk47_475.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_475) (v := primeLogChunkIv47_475) (by
    have hall : primeLogChunk47_475.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_475
theorem primeLogChunkSound47_3001999_476 : Encloses primeLogChunkIv47_476 ((primeLogChunk47_476.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_476) (v := primeLogChunkIv47_476) (by
    have hall : primeLogChunk47_476.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_476
theorem primeLogChunkSound47_3001999_477 : Encloses primeLogChunkIv47_477 ((primeLogChunk47_477.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_477) (v := primeLogChunkIv47_477) (by
    have hall : primeLogChunk47_477.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_477
theorem primeLogChunkSound47_3001999_478 : Encloses primeLogChunkIv47_478 ((primeLogChunk47_478.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_478) (v := primeLogChunkIv47_478) (by
    have hall : primeLogChunk47_478.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_478
theorem primeLogChunkSound47_3001999_479 : Encloses primeLogChunkIv47_479 ((primeLogChunk47_479.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_479) (v := primeLogChunkIv47_479) (by
    have hall : primeLogChunk47_479.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_479

def primeLogGroup47_3001999_59 : List ℕ := primeLogChunk47_472 ++ primeLogChunk47_473 ++ primeLogChunk47_474 ++ primeLogChunk47_475 ++ primeLogChunk47_476 ++ primeLogChunk47_477 ++ primeLogChunk47_478 ++ primeLogChunk47_479
theorem primeLogGroupSound47_3001999_59 : Encloses (⟨7146526348,7146529065⟩ : NIV) ((primeLogGroup47_3001999_59.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_472 (primeLogSum47_append primeLogChunkSound47_3001999_473 (primeLogSum47_append primeLogChunkSound47_3001999_474 (primeLogSum47_append primeLogChunkSound47_3001999_475 (primeLogSum47_append primeLogChunkSound47_3001999_476 (primeLogSum47_append primeLogChunkSound47_3001999_477 (primeLogSum47_append primeLogChunkSound47_3001999_478 primeLogChunkSound47_3001999_479)))))))
  have hv : (NIV.add primeLogChunkIv47_472 (NIV.add primeLogChunkIv47_473 (NIV.add primeLogChunkIv47_474 (NIV.add primeLogChunkIv47_475 (NIV.add primeLogChunkIv47_476 (NIV.add primeLogChunkIv47_477 (NIV.add primeLogChunkIv47_478 primeLogChunkIv47_479))))))) = (⟨7146526348,7146529065⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_59, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_480 : Encloses primeLogChunkIv47_480 ((primeLogChunk47_480.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_480) (v := primeLogChunkIv47_480) (by
    have hall : primeLogChunk47_480.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_480
theorem primeLogChunkSound47_3001999_481 : Encloses primeLogChunkIv47_481 ((primeLogChunk47_481.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_481) (v := primeLogChunkIv47_481) (by
    have hall : primeLogChunk47_481.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_481
theorem primeLogChunkSound47_3001999_482 : Encloses primeLogChunkIv47_482 ((primeLogChunk47_482.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_482) (v := primeLogChunkIv47_482) (by
    have hall : primeLogChunk47_482.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_482
theorem primeLogChunkSound47_3001999_483 : Encloses primeLogChunkIv47_483 ((primeLogChunk47_483.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_483) (v := primeLogChunkIv47_483) (by
    have hall : primeLogChunk47_483.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_483
theorem primeLogChunkSound47_3001999_484 : Encloses primeLogChunkIv47_484 ((primeLogChunk47_484.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_484) (v := primeLogChunkIv47_484) (by
    have hall : primeLogChunk47_484.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_484
theorem primeLogChunkSound47_3001999_485 : Encloses primeLogChunkIv47_485 ((primeLogChunk47_485.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_485) (v := primeLogChunkIv47_485) (by
    have hall : primeLogChunk47_485.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_485
theorem primeLogChunkSound47_3001999_486 : Encloses primeLogChunkIv47_486 ((primeLogChunk47_486.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_486) (v := primeLogChunkIv47_486) (by
    have hall : primeLogChunk47_486.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_486
theorem primeLogChunkSound47_3001999_487 : Encloses primeLogChunkIv47_487 ((primeLogChunk47_487.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_487) (v := primeLogChunkIv47_487) (by
    have hall : primeLogChunk47_487.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_487

def primeLogGroup47_3001999_60 : List ℕ := primeLogChunk47_480 ++ primeLogChunk47_481 ++ primeLogChunk47_482 ++ primeLogChunk47_483 ++ primeLogChunk47_484 ++ primeLogChunk47_485 ++ primeLogChunk47_486 ++ primeLogChunk47_487
theorem primeLogGroupSound47_3001999_60 : Encloses (⟨6941772612,6941775338⟩ : NIV) ((primeLogGroup47_3001999_60.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_480 (primeLogSum47_append primeLogChunkSound47_3001999_481 (primeLogSum47_append primeLogChunkSound47_3001999_482 (primeLogSum47_append primeLogChunkSound47_3001999_483 (primeLogSum47_append primeLogChunkSound47_3001999_484 (primeLogSum47_append primeLogChunkSound47_3001999_485 (primeLogSum47_append primeLogChunkSound47_3001999_486 primeLogChunkSound47_3001999_487)))))))
  have hv : (NIV.add primeLogChunkIv47_480 (NIV.add primeLogChunkIv47_481 (NIV.add primeLogChunkIv47_482 (NIV.add primeLogChunkIv47_483 (NIV.add primeLogChunkIv47_484 (NIV.add primeLogChunkIv47_485 (NIV.add primeLogChunkIv47_486 primeLogChunkIv47_487))))))) = (⟨6941772612,6941775338⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_60, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_488 : Encloses primeLogChunkIv47_488 ((primeLogChunk47_488.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_488) (v := primeLogChunkIv47_488) (by
    have hall : primeLogChunk47_488.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_488
theorem primeLogChunkSound47_3001999_489 : Encloses primeLogChunkIv47_489 ((primeLogChunk47_489.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_489) (v := primeLogChunkIv47_489) (by
    have hall : primeLogChunk47_489.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_489
theorem primeLogChunkSound47_3001999_490 : Encloses primeLogChunkIv47_490 ((primeLogChunk47_490.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_490) (v := primeLogChunkIv47_490) (by
    have hall : primeLogChunk47_490.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_490
theorem primeLogChunkSound47_3001999_491 : Encloses primeLogChunkIv47_491 ((primeLogChunk47_491.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_491) (v := primeLogChunkIv47_491) (by
    have hall : primeLogChunk47_491.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_491
theorem primeLogChunkSound47_3001999_492 : Encloses primeLogChunkIv47_492 ((primeLogChunk47_492.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_492) (v := primeLogChunkIv47_492) (by
    have hall : primeLogChunk47_492.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_492
theorem primeLogChunkSound47_3001999_493 : Encloses primeLogChunkIv47_493 ((primeLogChunk47_493.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_493) (v := primeLogChunkIv47_493) (by
    have hall : primeLogChunk47_493.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_493
theorem primeLogChunkSound47_3001999_494 : Encloses primeLogChunkIv47_494 ((primeLogChunk47_494.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_494) (v := primeLogChunkIv47_494) (by
    have hall : primeLogChunk47_494.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_494
theorem primeLogChunkSound47_3001999_495 : Encloses primeLogChunkIv47_495 ((primeLogChunk47_495.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_495) (v := primeLogChunkIv47_495) (by
    have hall : primeLogChunk47_495.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_495

def primeLogGroup47_3001999_61 : List ℕ := primeLogChunk47_488 ++ primeLogChunk47_489 ++ primeLogChunk47_490 ++ primeLogChunk47_491 ++ primeLogChunk47_492 ++ primeLogChunk47_493 ++ primeLogChunk47_494 ++ primeLogChunk47_495
theorem primeLogGroupSound47_3001999_61 : Encloses (⟨6708093329,6708096049⟩ : NIV) ((primeLogGroup47_3001999_61.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_488 (primeLogSum47_append primeLogChunkSound47_3001999_489 (primeLogSum47_append primeLogChunkSound47_3001999_490 (primeLogSum47_append primeLogChunkSound47_3001999_491 (primeLogSum47_append primeLogChunkSound47_3001999_492 (primeLogSum47_append primeLogChunkSound47_3001999_493 (primeLogSum47_append primeLogChunkSound47_3001999_494 primeLogChunkSound47_3001999_495)))))))
  have hv : (NIV.add primeLogChunkIv47_488 (NIV.add primeLogChunkIv47_489 (NIV.add primeLogChunkIv47_490 (NIV.add primeLogChunkIv47_491 (NIV.add primeLogChunkIv47_492 (NIV.add primeLogChunkIv47_493 (NIV.add primeLogChunkIv47_494 primeLogChunkIv47_495))))))) = (⟨6708093329,6708096049⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_61, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_496 : Encloses primeLogChunkIv47_496 ((primeLogChunk47_496.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_496) (v := primeLogChunkIv47_496) (by
    have hall : primeLogChunk47_496.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_496
theorem primeLogChunkSound47_3001999_497 : Encloses primeLogChunkIv47_497 ((primeLogChunk47_497.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_497) (v := primeLogChunkIv47_497) (by
    have hall : primeLogChunk47_497.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_497
theorem primeLogChunkSound47_3001999_498 : Encloses primeLogChunkIv47_498 ((primeLogChunk47_498.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_498) (v := primeLogChunkIv47_498) (by
    have hall : primeLogChunk47_498.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_498
theorem primeLogChunkSound47_3001999_499 : Encloses primeLogChunkIv47_499 ((primeLogChunk47_499.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_499) (v := primeLogChunkIv47_499) (by
    have hall : primeLogChunk47_499.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_499
theorem primeLogChunkSound47_3001999_500 : Encloses primeLogChunkIv47_500 ((primeLogChunk47_500.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_500) (v := primeLogChunkIv47_500) (by
    have hall : primeLogChunk47_500.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_500
theorem primeLogChunkSound47_3001999_501 : Encloses primeLogChunkIv47_501 ((primeLogChunk47_501.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_501) (v := primeLogChunkIv47_501) (by
    have hall : primeLogChunk47_501.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_501
theorem primeLogChunkSound47_3001999_502 : Encloses primeLogChunkIv47_502 ((primeLogChunk47_502.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_502) (v := primeLogChunkIv47_502) (by
    have hall : primeLogChunk47_502.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_502
theorem primeLogChunkSound47_3001999_503 : Encloses primeLogChunkIv47_503 ((primeLogChunk47_503.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_503) (v := primeLogChunkIv47_503) (by
    have hall : primeLogChunk47_503.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_503

def primeLogGroup47_3001999_62 : List ℕ := primeLogChunk47_496 ++ primeLogChunk47_497 ++ primeLogChunk47_498 ++ primeLogChunk47_499 ++ primeLogChunk47_500 ++ primeLogChunk47_501 ++ primeLogChunk47_502 ++ primeLogChunk47_503
theorem primeLogGroupSound47_3001999_62 : Encloses (⟨6427341131,6427343820⟩ : NIV) ((primeLogGroup47_3001999_62.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_496 (primeLogSum47_append primeLogChunkSound47_3001999_497 (primeLogSum47_append primeLogChunkSound47_3001999_498 (primeLogSum47_append primeLogChunkSound47_3001999_499 (primeLogSum47_append primeLogChunkSound47_3001999_500 (primeLogSum47_append primeLogChunkSound47_3001999_501 (primeLogSum47_append primeLogChunkSound47_3001999_502 primeLogChunkSound47_3001999_503)))))))
  have hv : (NIV.add primeLogChunkIv47_496 (NIV.add primeLogChunkIv47_497 (NIV.add primeLogChunkIv47_498 (NIV.add primeLogChunkIv47_499 (NIV.add primeLogChunkIv47_500 (NIV.add primeLogChunkIv47_501 (NIV.add primeLogChunkIv47_502 primeLogChunkIv47_503))))))) = (⟨6427341131,6427343820⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_62, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_504 : Encloses primeLogChunkIv47_504 ((primeLogChunk47_504.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_504) (v := primeLogChunkIv47_504) (by
    have hall : primeLogChunk47_504.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_504
theorem primeLogChunkSound47_3001999_505 : Encloses primeLogChunkIv47_505 ((primeLogChunk47_505.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_505) (v := primeLogChunkIv47_505) (by
    have hall : primeLogChunk47_505.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_505
theorem primeLogChunkSound47_3001999_506 : Encloses primeLogChunkIv47_506 ((primeLogChunk47_506.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_506) (v := primeLogChunkIv47_506) (by
    have hall : primeLogChunk47_506.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_506
theorem primeLogChunkSound47_3001999_507 : Encloses primeLogChunkIv47_507 ((primeLogChunk47_507.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_507) (v := primeLogChunkIv47_507) (by
    have hall : primeLogChunk47_507.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_507
theorem primeLogChunkSound47_3001999_508 : Encloses primeLogChunkIv47_508 ((primeLogChunk47_508.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_508) (v := primeLogChunkIv47_508) (by
    have hall : primeLogChunk47_508.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_508
theorem primeLogChunkSound47_3001999_509 : Encloses primeLogChunkIv47_509 ((primeLogChunk47_509.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_509) (v := primeLogChunkIv47_509) (by
    have hall : primeLogChunk47_509.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_509
theorem primeLogChunkSound47_3001999_510 : Encloses primeLogChunkIv47_510 ((primeLogChunk47_510.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_510) (v := primeLogChunkIv47_510) (by
    have hall : primeLogChunk47_510.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_510
theorem primeLogChunkSound47_3001999_511 : Encloses primeLogChunkIv47_511 ((primeLogChunk47_511.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_511) (v := primeLogChunkIv47_511) (by
    have hall : primeLogChunk47_511.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_511

def primeLogGroup47_3001999_63 : List ℕ := primeLogChunk47_504 ++ primeLogChunk47_505 ++ primeLogChunk47_506 ++ primeLogChunk47_507 ++ primeLogChunk47_508 ++ primeLogChunk47_509 ++ primeLogChunk47_510 ++ primeLogChunk47_511
theorem primeLogGroupSound47_3001999_63 : Encloses (⟨6311477929,6311480652⟩ : NIV) ((primeLogGroup47_3001999_63.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_504 (primeLogSum47_append primeLogChunkSound47_3001999_505 (primeLogSum47_append primeLogChunkSound47_3001999_506 (primeLogSum47_append primeLogChunkSound47_3001999_507 (primeLogSum47_append primeLogChunkSound47_3001999_508 (primeLogSum47_append primeLogChunkSound47_3001999_509 (primeLogSum47_append primeLogChunkSound47_3001999_510 primeLogChunkSound47_3001999_511)))))))
  have hv : (NIV.add primeLogChunkIv47_504 (NIV.add primeLogChunkIv47_505 (NIV.add primeLogChunkIv47_506 (NIV.add primeLogChunkIv47_507 (NIV.add primeLogChunkIv47_508 (NIV.add primeLogChunkIv47_509 (NIV.add primeLogChunkIv47_510 primeLogChunkIv47_511))))))) = (⟨6311477929,6311480652⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_63, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_512 : Encloses primeLogChunkIv47_512 ((primeLogChunk47_512.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_512) (v := primeLogChunkIv47_512) (by
    have hall : primeLogChunk47_512.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_512
theorem primeLogChunkSound47_3001999_513 : Encloses primeLogChunkIv47_513 ((primeLogChunk47_513.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_513) (v := primeLogChunkIv47_513) (by
    have hall : primeLogChunk47_513.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_513
theorem primeLogChunkSound47_3001999_514 : Encloses primeLogChunkIv47_514 ((primeLogChunk47_514.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_514) (v := primeLogChunkIv47_514) (by
    have hall : primeLogChunk47_514.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_514
theorem primeLogChunkSound47_3001999_515 : Encloses primeLogChunkIv47_515 ((primeLogChunk47_515.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_515) (v := primeLogChunkIv47_515) (by
    have hall : primeLogChunk47_515.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_515
theorem primeLogChunkSound47_3001999_516 : Encloses primeLogChunkIv47_516 ((primeLogChunk47_516.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_516) (v := primeLogChunkIv47_516) (by
    have hall : primeLogChunk47_516.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_516
theorem primeLogChunkSound47_3001999_517 : Encloses primeLogChunkIv47_517 ((primeLogChunk47_517.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_517) (v := primeLogChunkIv47_517) (by
    have hall : primeLogChunk47_517.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_517
theorem primeLogChunkSound47_3001999_518 : Encloses primeLogChunkIv47_518 ((primeLogChunk47_518.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_518) (v := primeLogChunkIv47_518) (by
    have hall : primeLogChunk47_518.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_518
theorem primeLogChunkSound47_3001999_519 : Encloses primeLogChunkIv47_519 ((primeLogChunk47_519.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_519) (v := primeLogChunkIv47_519) (by
    have hall : primeLogChunk47_519.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_519

def primeLogGroup47_3001999_64 : List ℕ := primeLogChunk47_512 ++ primeLogChunk47_513 ++ primeLogChunk47_514 ++ primeLogChunk47_515 ++ primeLogChunk47_516 ++ primeLogChunk47_517 ++ primeLogChunk47_518 ++ primeLogChunk47_519
theorem primeLogGroupSound47_3001999_64 : Encloses (⟨6152370288,6152373025⟩ : NIV) ((primeLogGroup47_3001999_64.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_512 (primeLogSum47_append primeLogChunkSound47_3001999_513 (primeLogSum47_append primeLogChunkSound47_3001999_514 (primeLogSum47_append primeLogChunkSound47_3001999_515 (primeLogSum47_append primeLogChunkSound47_3001999_516 (primeLogSum47_append primeLogChunkSound47_3001999_517 (primeLogSum47_append primeLogChunkSound47_3001999_518 primeLogChunkSound47_3001999_519)))))))
  have hv : (NIV.add primeLogChunkIv47_512 (NIV.add primeLogChunkIv47_513 (NIV.add primeLogChunkIv47_514 (NIV.add primeLogChunkIv47_515 (NIV.add primeLogChunkIv47_516 (NIV.add primeLogChunkIv47_517 (NIV.add primeLogChunkIv47_518 primeLogChunkIv47_519))))))) = (⟨6152370288,6152373025⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_64, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_520 : Encloses primeLogChunkIv47_520 ((primeLogChunk47_520.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_520) (v := primeLogChunkIv47_520) (by
    have hall : primeLogChunk47_520.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_520
theorem primeLogChunkSound47_3001999_521 : Encloses primeLogChunkIv47_521 ((primeLogChunk47_521.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_521) (v := primeLogChunkIv47_521) (by
    have hall : primeLogChunk47_521.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_521
theorem primeLogChunkSound47_3001999_522 : Encloses primeLogChunkIv47_522 ((primeLogChunk47_522.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_522) (v := primeLogChunkIv47_522) (by
    have hall : primeLogChunk47_522.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_522
theorem primeLogChunkSound47_3001999_523 : Encloses primeLogChunkIv47_523 ((primeLogChunk47_523.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_523) (v := primeLogChunkIv47_523) (by
    have hall : primeLogChunk47_523.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_523
theorem primeLogChunkSound47_3001999_524 : Encloses primeLogChunkIv47_524 ((primeLogChunk47_524.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_524) (v := primeLogChunkIv47_524) (by
    have hall : primeLogChunk47_524.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_524
theorem primeLogChunkSound47_3001999_525 : Encloses primeLogChunkIv47_525 ((primeLogChunk47_525.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_525) (v := primeLogChunkIv47_525) (by
    have hall : primeLogChunk47_525.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_525
theorem primeLogChunkSound47_3001999_526 : Encloses primeLogChunkIv47_526 ((primeLogChunk47_526.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_526) (v := primeLogChunkIv47_526) (by
    have hall : primeLogChunk47_526.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_526
theorem primeLogChunkSound47_3001999_527 : Encloses primeLogChunkIv47_527 ((primeLogChunk47_527.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_527) (v := primeLogChunkIv47_527) (by
    have hall : primeLogChunk47_527.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_527

def primeLogGroup47_3001999_65 : List ℕ := primeLogChunk47_520 ++ primeLogChunk47_521 ++ primeLogChunk47_522 ++ primeLogChunk47_523 ++ primeLogChunk47_524 ++ primeLogChunk47_525 ++ primeLogChunk47_526 ++ primeLogChunk47_527
theorem primeLogGroupSound47_3001999_65 : Encloses (⟨5858651234,5858653919⟩ : NIV) ((primeLogGroup47_3001999_65.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_520 (primeLogSum47_append primeLogChunkSound47_3001999_521 (primeLogSum47_append primeLogChunkSound47_3001999_522 (primeLogSum47_append primeLogChunkSound47_3001999_523 (primeLogSum47_append primeLogChunkSound47_3001999_524 (primeLogSum47_append primeLogChunkSound47_3001999_525 (primeLogSum47_append primeLogChunkSound47_3001999_526 primeLogChunkSound47_3001999_527)))))))
  have hv : (NIV.add primeLogChunkIv47_520 (NIV.add primeLogChunkIv47_521 (NIV.add primeLogChunkIv47_522 (NIV.add primeLogChunkIv47_523 (NIV.add primeLogChunkIv47_524 (NIV.add primeLogChunkIv47_525 (NIV.add primeLogChunkIv47_526 primeLogChunkIv47_527))))))) = (⟨5858651234,5858653919⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_65, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_528 : Encloses primeLogChunkIv47_528 ((primeLogChunk47_528.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_528) (v := primeLogChunkIv47_528) (by
    have hall : primeLogChunk47_528.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_528
theorem primeLogChunkSound47_3001999_529 : Encloses primeLogChunkIv47_529 ((primeLogChunk47_529.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_529) (v := primeLogChunkIv47_529) (by
    have hall : primeLogChunk47_529.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_529
theorem primeLogChunkSound47_3001999_530 : Encloses primeLogChunkIv47_530 ((primeLogChunk47_530.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_530) (v := primeLogChunkIv47_530) (by
    have hall : primeLogChunk47_530.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_530
theorem primeLogChunkSound47_3001999_531 : Encloses primeLogChunkIv47_531 ((primeLogChunk47_531.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_531) (v := primeLogChunkIv47_531) (by
    have hall : primeLogChunk47_531.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_531
theorem primeLogChunkSound47_3001999_532 : Encloses primeLogChunkIv47_532 ((primeLogChunk47_532.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_532) (v := primeLogChunkIv47_532) (by
    have hall : primeLogChunk47_532.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_532
theorem primeLogChunkSound47_3001999_533 : Encloses primeLogChunkIv47_533 ((primeLogChunk47_533.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_533) (v := primeLogChunkIv47_533) (by
    have hall : primeLogChunk47_533.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_533
theorem primeLogChunkSound47_3001999_534 : Encloses primeLogChunkIv47_534 ((primeLogChunk47_534.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_534) (v := primeLogChunkIv47_534) (by
    have hall : primeLogChunk47_534.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_534
theorem primeLogChunkSound47_3001999_535 : Encloses primeLogChunkIv47_535 ((primeLogChunk47_535.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_535) (v := primeLogChunkIv47_535) (by
    have hall : primeLogChunk47_535.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_535

def primeLogGroup47_3001999_66 : List ℕ := primeLogChunk47_528 ++ primeLogChunk47_529 ++ primeLogChunk47_530 ++ primeLogChunk47_531 ++ primeLogChunk47_532 ++ primeLogChunk47_533 ++ primeLogChunk47_534 ++ primeLogChunk47_535
theorem primeLogGroupSound47_3001999_66 : Encloses (⟨5798280394,5798283131⟩ : NIV) ((primeLogGroup47_3001999_66.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_528 (primeLogSum47_append primeLogChunkSound47_3001999_529 (primeLogSum47_append primeLogChunkSound47_3001999_530 (primeLogSum47_append primeLogChunkSound47_3001999_531 (primeLogSum47_append primeLogChunkSound47_3001999_532 (primeLogSum47_append primeLogChunkSound47_3001999_533 (primeLogSum47_append primeLogChunkSound47_3001999_534 primeLogChunkSound47_3001999_535)))))))
  have hv : (NIV.add primeLogChunkIv47_528 (NIV.add primeLogChunkIv47_529 (NIV.add primeLogChunkIv47_530 (NIV.add primeLogChunkIv47_531 (NIV.add primeLogChunkIv47_532 (NIV.add primeLogChunkIv47_533 (NIV.add primeLogChunkIv47_534 primeLogChunkIv47_535))))))) = (⟨5798280394,5798283131⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_66, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_536 : Encloses primeLogChunkIv47_536 ((primeLogChunk47_536.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_536) (v := primeLogChunkIv47_536) (by
    have hall : primeLogChunk47_536.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_536
theorem primeLogChunkSound47_3001999_537 : Encloses primeLogChunkIv47_537 ((primeLogChunk47_537.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_537) (v := primeLogChunkIv47_537) (by
    have hall : primeLogChunk47_537.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_537
theorem primeLogChunkSound47_3001999_538 : Encloses primeLogChunkIv47_538 ((primeLogChunk47_538.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_538) (v := primeLogChunkIv47_538) (by
    have hall : primeLogChunk47_538.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_538
theorem primeLogChunkSound47_3001999_539 : Encloses primeLogChunkIv47_539 ((primeLogChunk47_539.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_539) (v := primeLogChunkIv47_539) (by
    have hall : primeLogChunk47_539.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_539
theorem primeLogChunkSound47_3001999_540 : Encloses primeLogChunkIv47_540 ((primeLogChunk47_540.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_540) (v := primeLogChunkIv47_540) (by
    have hall : primeLogChunk47_540.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_540
theorem primeLogChunkSound47_3001999_541 : Encloses primeLogChunkIv47_541 ((primeLogChunk47_541.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_541) (v := primeLogChunkIv47_541) (by
    have hall : primeLogChunk47_541.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_541
theorem primeLogChunkSound47_3001999_542 : Encloses primeLogChunkIv47_542 ((primeLogChunk47_542.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_542) (v := primeLogChunkIv47_542) (by
    have hall : primeLogChunk47_542.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_542
theorem primeLogChunkSound47_3001999_543 : Encloses primeLogChunkIv47_543 ((primeLogChunk47_543.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_543) (v := primeLogChunkIv47_543) (by
    have hall : primeLogChunk47_543.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_543

def primeLogGroup47_3001999_67 : List ℕ := primeLogChunk47_536 ++ primeLogChunk47_537 ++ primeLogChunk47_538 ++ primeLogChunk47_539 ++ primeLogChunk47_540 ++ primeLogChunk47_541 ++ primeLogChunk47_542 ++ primeLogChunk47_543
theorem primeLogGroupSound47_3001999_67 : Encloses (⟨5547441159,5547443855⟩ : NIV) ((primeLogGroup47_3001999_67.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_536 (primeLogSum47_append primeLogChunkSound47_3001999_537 (primeLogSum47_append primeLogChunkSound47_3001999_538 (primeLogSum47_append primeLogChunkSound47_3001999_539 (primeLogSum47_append primeLogChunkSound47_3001999_540 (primeLogSum47_append primeLogChunkSound47_3001999_541 (primeLogSum47_append primeLogChunkSound47_3001999_542 primeLogChunkSound47_3001999_543)))))))
  have hv : (NIV.add primeLogChunkIv47_536 (NIV.add primeLogChunkIv47_537 (NIV.add primeLogChunkIv47_538 (NIV.add primeLogChunkIv47_539 (NIV.add primeLogChunkIv47_540 (NIV.add primeLogChunkIv47_541 (NIV.add primeLogChunkIv47_542 primeLogChunkIv47_543))))))) = (⟨5547441159,5547443855⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_67, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_544 : Encloses primeLogChunkIv47_544 ((primeLogChunk47_544.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_544) (v := primeLogChunkIv47_544) (by
    have hall : primeLogChunk47_544.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_544
theorem primeLogChunkSound47_3001999_545 : Encloses primeLogChunkIv47_545 ((primeLogChunk47_545.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_545) (v := primeLogChunkIv47_545) (by
    have hall : primeLogChunk47_545.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_545
theorem primeLogChunkSound47_3001999_546 : Encloses primeLogChunkIv47_546 ((primeLogChunk47_546.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_546) (v := primeLogChunkIv47_546) (by
    have hall : primeLogChunk47_546.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_546
theorem primeLogChunkSound47_3001999_547 : Encloses primeLogChunkIv47_547 ((primeLogChunk47_547.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_547) (v := primeLogChunkIv47_547) (by
    have hall : primeLogChunk47_547.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_547
theorem primeLogChunkSound47_3001999_548 : Encloses primeLogChunkIv47_548 ((primeLogChunk47_548.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_548) (v := primeLogChunkIv47_548) (by
    have hall : primeLogChunk47_548.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_548
theorem primeLogChunkSound47_3001999_549 : Encloses primeLogChunkIv47_549 ((primeLogChunk47_549.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_549) (v := primeLogChunkIv47_549) (by
    have hall : primeLogChunk47_549.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_549
theorem primeLogChunkSound47_3001999_550 : Encloses primeLogChunkIv47_550 ((primeLogChunk47_550.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_550) (v := primeLogChunkIv47_550) (by
    have hall : primeLogChunk47_550.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_550
theorem primeLogChunkSound47_3001999_551 : Encloses primeLogChunkIv47_551 ((primeLogChunk47_551.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_551) (v := primeLogChunkIv47_551) (by
    have hall : primeLogChunk47_551.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_551

def primeLogGroup47_3001999_68 : List ℕ := primeLogChunk47_544 ++ primeLogChunk47_545 ++ primeLogChunk47_546 ++ primeLogChunk47_547 ++ primeLogChunk47_548 ++ primeLogChunk47_549 ++ primeLogChunk47_550 ++ primeLogChunk47_551
theorem primeLogGroupSound47_3001999_68 : Encloses (⟨5364114856,5364117538⟩ : NIV) ((primeLogGroup47_3001999_68.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_544 (primeLogSum47_append primeLogChunkSound47_3001999_545 (primeLogSum47_append primeLogChunkSound47_3001999_546 (primeLogSum47_append primeLogChunkSound47_3001999_547 (primeLogSum47_append primeLogChunkSound47_3001999_548 (primeLogSum47_append primeLogChunkSound47_3001999_549 (primeLogSum47_append primeLogChunkSound47_3001999_550 primeLogChunkSound47_3001999_551)))))))
  have hv : (NIV.add primeLogChunkIv47_544 (NIV.add primeLogChunkIv47_545 (NIV.add primeLogChunkIv47_546 (NIV.add primeLogChunkIv47_547 (NIV.add primeLogChunkIv47_548 (NIV.add primeLogChunkIv47_549 (NIV.add primeLogChunkIv47_550 primeLogChunkIv47_551))))))) = (⟨5364114856,5364117538⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_68, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_552 : Encloses primeLogChunkIv47_552 ((primeLogChunk47_552.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_552) (v := primeLogChunkIv47_552) (by
    have hall : primeLogChunk47_552.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_552
theorem primeLogChunkSound47_3001999_553 : Encloses primeLogChunkIv47_553 ((primeLogChunk47_553.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_553) (v := primeLogChunkIv47_553) (by
    have hall : primeLogChunk47_553.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_553
theorem primeLogChunkSound47_3001999_554 : Encloses primeLogChunkIv47_554 ((primeLogChunk47_554.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_554) (v := primeLogChunkIv47_554) (by
    have hall : primeLogChunk47_554.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_554
theorem primeLogChunkSound47_3001999_555 : Encloses primeLogChunkIv47_555 ((primeLogChunk47_555.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_555) (v := primeLogChunkIv47_555) (by
    have hall : primeLogChunk47_555.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_555
theorem primeLogChunkSound47_3001999_556 : Encloses primeLogChunkIv47_556 ((primeLogChunk47_556.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_556) (v := primeLogChunkIv47_556) (by
    have hall : primeLogChunk47_556.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_556
theorem primeLogChunkSound47_3001999_557 : Encloses primeLogChunkIv47_557 ((primeLogChunk47_557.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_557) (v := primeLogChunkIv47_557) (by
    have hall : primeLogChunk47_557.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_557
theorem primeLogChunkSound47_3001999_558 : Encloses primeLogChunkIv47_558 ((primeLogChunk47_558.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_558) (v := primeLogChunkIv47_558) (by
    have hall : primeLogChunk47_558.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_558
theorem primeLogChunkSound47_3001999_559 : Encloses primeLogChunkIv47_559 ((primeLogChunk47_559.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_559) (v := primeLogChunkIv47_559) (by
    have hall : primeLogChunk47_559.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_559

def primeLogGroup47_3001999_69 : List ℕ := primeLogChunk47_552 ++ primeLogChunk47_553 ++ primeLogChunk47_554 ++ primeLogChunk47_555 ++ primeLogChunk47_556 ++ primeLogChunk47_557 ++ primeLogChunk47_558 ++ primeLogChunk47_559
theorem primeLogGroupSound47_3001999_69 : Encloses (⟨5218608516,5218611200⟩ : NIV) ((primeLogGroup47_3001999_69.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_552 (primeLogSum47_append primeLogChunkSound47_3001999_553 (primeLogSum47_append primeLogChunkSound47_3001999_554 (primeLogSum47_append primeLogChunkSound47_3001999_555 (primeLogSum47_append primeLogChunkSound47_3001999_556 (primeLogSum47_append primeLogChunkSound47_3001999_557 (primeLogSum47_append primeLogChunkSound47_3001999_558 primeLogChunkSound47_3001999_559)))))))
  have hv : (NIV.add primeLogChunkIv47_552 (NIV.add primeLogChunkIv47_553 (NIV.add primeLogChunkIv47_554 (NIV.add primeLogChunkIv47_555 (NIV.add primeLogChunkIv47_556 (NIV.add primeLogChunkIv47_557 (NIV.add primeLogChunkIv47_558 primeLogChunkIv47_559))))))) = (⟨5218608516,5218611200⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_69, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_560 : Encloses primeLogChunkIv47_560 ((primeLogChunk47_560.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_560) (v := primeLogChunkIv47_560) (by
    have hall : primeLogChunk47_560.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_560
theorem primeLogChunkSound47_3001999_561 : Encloses primeLogChunkIv47_561 ((primeLogChunk47_561.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_561) (v := primeLogChunkIv47_561) (by
    have hall : primeLogChunk47_561.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_561
theorem primeLogChunkSound47_3001999_562 : Encloses primeLogChunkIv47_562 ((primeLogChunk47_562.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_562) (v := primeLogChunkIv47_562) (by
    have hall : primeLogChunk47_562.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_562
theorem primeLogChunkSound47_3001999_563 : Encloses primeLogChunkIv47_563 ((primeLogChunk47_563.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_563) (v := primeLogChunkIv47_563) (by
    have hall : primeLogChunk47_563.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_563
theorem primeLogChunkSound47_3001999_564 : Encloses primeLogChunkIv47_564 ((primeLogChunk47_564.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_564) (v := primeLogChunkIv47_564) (by
    have hall : primeLogChunk47_564.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_564
theorem primeLogChunkSound47_3001999_565 : Encloses primeLogChunkIv47_565 ((primeLogChunk47_565.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_565) (v := primeLogChunkIv47_565) (by
    have hall : primeLogChunk47_565.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_565
theorem primeLogChunkSound47_3001999_566 : Encloses primeLogChunkIv47_566 ((primeLogChunk47_566.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_566) (v := primeLogChunkIv47_566) (by
    have hall : primeLogChunk47_566.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_566
theorem primeLogChunkSound47_3001999_567 : Encloses primeLogChunkIv47_567 ((primeLogChunk47_567.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_567) (v := primeLogChunkIv47_567) (by
    have hall : primeLogChunk47_567.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_567

def primeLogGroup47_3001999_70 : List ℕ := primeLogChunk47_560 ++ primeLogChunk47_561 ++ primeLogChunk47_562 ++ primeLogChunk47_563 ++ primeLogChunk47_564 ++ primeLogChunk47_565 ++ primeLogChunk47_566 ++ primeLogChunk47_567
theorem primeLogGroupSound47_3001999_70 : Encloses (⟨5190120102,5190122847⟩ : NIV) ((primeLogGroup47_3001999_70.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_560 (primeLogSum47_append primeLogChunkSound47_3001999_561 (primeLogSum47_append primeLogChunkSound47_3001999_562 (primeLogSum47_append primeLogChunkSound47_3001999_563 (primeLogSum47_append primeLogChunkSound47_3001999_564 (primeLogSum47_append primeLogChunkSound47_3001999_565 (primeLogSum47_append primeLogChunkSound47_3001999_566 primeLogChunkSound47_3001999_567)))))))
  have hv : (NIV.add primeLogChunkIv47_560 (NIV.add primeLogChunkIv47_561 (NIV.add primeLogChunkIv47_562 (NIV.add primeLogChunkIv47_563 (NIV.add primeLogChunkIv47_564 (NIV.add primeLogChunkIv47_565 (NIV.add primeLogChunkIv47_566 primeLogChunkIv47_567))))))) = (⟨5190120102,5190122847⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_70, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_568 : Encloses primeLogChunkIv47_568 ((primeLogChunk47_568.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_568) (v := primeLogChunkIv47_568) (by
    have hall : primeLogChunk47_568.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_568
theorem primeLogChunkSound47_3001999_569 : Encloses primeLogChunkIv47_569 ((primeLogChunk47_569.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_569) (v := primeLogChunkIv47_569) (by
    have hall : primeLogChunk47_569.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_569
theorem primeLogChunkSound47_3001999_570 : Encloses primeLogChunkIv47_570 ((primeLogChunk47_570.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_570) (v := primeLogChunkIv47_570) (by
    have hall : primeLogChunk47_570.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_570
theorem primeLogChunkSound47_3001999_571 : Encloses primeLogChunkIv47_571 ((primeLogChunk47_571.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_571) (v := primeLogChunkIv47_571) (by
    have hall : primeLogChunk47_571.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_571
theorem primeLogChunkSound47_3001999_572 : Encloses primeLogChunkIv47_572 ((primeLogChunk47_572.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_572) (v := primeLogChunkIv47_572) (by
    have hall : primeLogChunk47_572.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_572
theorem primeLogChunkSound47_3001999_573 : Encloses primeLogChunkIv47_573 ((primeLogChunk47_573.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_573) (v := primeLogChunkIv47_573) (by
    have hall : primeLogChunk47_573.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_573
theorem primeLogChunkSound47_3001999_574 : Encloses primeLogChunkIv47_574 ((primeLogChunk47_574.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_574) (v := primeLogChunkIv47_574) (by
    have hall : primeLogChunk47_574.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_574
theorem primeLogChunkSound47_3001999_575 : Encloses primeLogChunkIv47_575 ((primeLogChunk47_575.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_575) (v := primeLogChunkIv47_575) (by
    have hall : primeLogChunk47_575.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_575

def primeLogGroup47_3001999_71 : List ℕ := primeLogChunk47_568 ++ primeLogChunk47_569 ++ primeLogChunk47_570 ++ primeLogChunk47_571 ++ primeLogChunk47_572 ++ primeLogChunk47_573 ++ primeLogChunk47_574 ++ primeLogChunk47_575
theorem primeLogGroupSound47_3001999_71 : Encloses (⟨4951377404,4951380095⟩ : NIV) ((primeLogGroup47_3001999_71.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_568 (primeLogSum47_append primeLogChunkSound47_3001999_569 (primeLogSum47_append primeLogChunkSound47_3001999_570 (primeLogSum47_append primeLogChunkSound47_3001999_571 (primeLogSum47_append primeLogChunkSound47_3001999_572 (primeLogSum47_append primeLogChunkSound47_3001999_573 (primeLogSum47_append primeLogChunkSound47_3001999_574 primeLogChunkSound47_3001999_575)))))))
  have hv : (NIV.add primeLogChunkIv47_568 (NIV.add primeLogChunkIv47_569 (NIV.add primeLogChunkIv47_570 (NIV.add primeLogChunkIv47_571 (NIV.add primeLogChunkIv47_572 (NIV.add primeLogChunkIv47_573 (NIV.add primeLogChunkIv47_574 primeLogChunkIv47_575))))))) = (⟨4951377404,4951380095⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_71, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_576 : Encloses primeLogChunkIv47_576 ((primeLogChunk47_576.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_576) (v := primeLogChunkIv47_576) (by
    have hall : primeLogChunk47_576.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_576
theorem primeLogChunkSound47_3001999_577 : Encloses primeLogChunkIv47_577 ((primeLogChunk47_577.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_577) (v := primeLogChunkIv47_577) (by
    have hall : primeLogChunk47_577.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_577
theorem primeLogChunkSound47_3001999_578 : Encloses primeLogChunkIv47_578 ((primeLogChunk47_578.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_578) (v := primeLogChunkIv47_578) (by
    have hall : primeLogChunk47_578.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_578
theorem primeLogChunkSound47_3001999_579 : Encloses primeLogChunkIv47_579 ((primeLogChunk47_579.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_579) (v := primeLogChunkIv47_579) (by
    have hall : primeLogChunk47_579.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_579
theorem primeLogChunkSound47_3001999_580 : Encloses primeLogChunkIv47_580 ((primeLogChunk47_580.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_580) (v := primeLogChunkIv47_580) (by
    have hall : primeLogChunk47_580.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_580
theorem primeLogChunkSound47_3001999_581 : Encloses primeLogChunkIv47_581 ((primeLogChunk47_581.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_581) (v := primeLogChunkIv47_581) (by
    have hall : primeLogChunk47_581.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_581
theorem primeLogChunkSound47_3001999_582 : Encloses primeLogChunkIv47_582 ((primeLogChunk47_582.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_582) (v := primeLogChunkIv47_582) (by
    have hall : primeLogChunk47_582.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_582
theorem primeLogChunkSound47_3001999_583 : Encloses primeLogChunkIv47_583 ((primeLogChunk47_583.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_583) (v := primeLogChunkIv47_583) (by
    have hall : primeLogChunk47_583.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_583

def primeLogGroup47_3001999_72 : List ℕ := primeLogChunk47_576 ++ primeLogChunk47_577 ++ primeLogChunk47_578 ++ primeLogChunk47_579 ++ primeLogChunk47_580 ++ primeLogChunk47_581 ++ primeLogChunk47_582 ++ primeLogChunk47_583
theorem primeLogGroupSound47_3001999_72 : Encloses (⟨4769017448,4769020111⟩ : NIV) ((primeLogGroup47_3001999_72.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_576 (primeLogSum47_append primeLogChunkSound47_3001999_577 (primeLogSum47_append primeLogChunkSound47_3001999_578 (primeLogSum47_append primeLogChunkSound47_3001999_579 (primeLogSum47_append primeLogChunkSound47_3001999_580 (primeLogSum47_append primeLogChunkSound47_3001999_581 (primeLogSum47_append primeLogChunkSound47_3001999_582 primeLogChunkSound47_3001999_583)))))))
  have hv : (NIV.add primeLogChunkIv47_576 (NIV.add primeLogChunkIv47_577 (NIV.add primeLogChunkIv47_578 (NIV.add primeLogChunkIv47_579 (NIV.add primeLogChunkIv47_580 (NIV.add primeLogChunkIv47_581 (NIV.add primeLogChunkIv47_582 primeLogChunkIv47_583))))))) = (⟨4769017448,4769020111⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_72, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_584 : Encloses primeLogChunkIv47_584 ((primeLogChunk47_584.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_584) (v := primeLogChunkIv47_584) (by
    have hall : primeLogChunk47_584.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_584
theorem primeLogChunkSound47_3001999_585 : Encloses primeLogChunkIv47_585 ((primeLogChunk47_585.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_585) (v := primeLogChunkIv47_585) (by
    have hall : primeLogChunk47_585.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_585
theorem primeLogChunkSound47_3001999_586 : Encloses primeLogChunkIv47_586 ((primeLogChunk47_586.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_586) (v := primeLogChunkIv47_586) (by
    have hall : primeLogChunk47_586.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_586
theorem primeLogChunkSound47_3001999_587 : Encloses primeLogChunkIv47_587 ((primeLogChunk47_587.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_587) (v := primeLogChunkIv47_587) (by
    have hall : primeLogChunk47_587.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_587
theorem primeLogChunkSound47_3001999_588 : Encloses primeLogChunkIv47_588 ((primeLogChunk47_588.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_588) (v := primeLogChunkIv47_588) (by
    have hall : primeLogChunk47_588.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_588
theorem primeLogChunkSound47_3001999_589 : Encloses primeLogChunkIv47_589 ((primeLogChunk47_589.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_589) (v := primeLogChunkIv47_589) (by
    have hall : primeLogChunk47_589.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_589
theorem primeLogChunkSound47_3001999_590 : Encloses primeLogChunkIv47_590 ((primeLogChunk47_590.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_590) (v := primeLogChunkIv47_590) (by
    have hall : primeLogChunk47_590.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_590
theorem primeLogChunkSound47_3001999_591 : Encloses primeLogChunkIv47_591 ((primeLogChunk47_591.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_591) (v := primeLogChunkIv47_591) (by
    have hall : primeLogChunk47_591.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_591

def primeLogGroup47_3001999_73 : List ℕ := primeLogChunk47_584 ++ primeLogChunk47_585 ++ primeLogChunk47_586 ++ primeLogChunk47_587 ++ primeLogChunk47_588 ++ primeLogChunk47_589 ++ primeLogChunk47_590 ++ primeLogChunk47_591
theorem primeLogGroupSound47_3001999_73 : Encloses (⟨4680361446,4680364130⟩ : NIV) ((primeLogGroup47_3001999_73.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_584 (primeLogSum47_append primeLogChunkSound47_3001999_585 (primeLogSum47_append primeLogChunkSound47_3001999_586 (primeLogSum47_append primeLogChunkSound47_3001999_587 (primeLogSum47_append primeLogChunkSound47_3001999_588 (primeLogSum47_append primeLogChunkSound47_3001999_589 (primeLogSum47_append primeLogChunkSound47_3001999_590 primeLogChunkSound47_3001999_591)))))))
  have hv : (NIV.add primeLogChunkIv47_584 (NIV.add primeLogChunkIv47_585 (NIV.add primeLogChunkIv47_586 (NIV.add primeLogChunkIv47_587 (NIV.add primeLogChunkIv47_588 (NIV.add primeLogChunkIv47_589 (NIV.add primeLogChunkIv47_590 primeLogChunkIv47_591))))))) = (⟨4680361446,4680364130⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_73, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_592 : Encloses primeLogChunkIv47_592 ((primeLogChunk47_592.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_592) (v := primeLogChunkIv47_592) (by
    have hall : primeLogChunk47_592.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_592
theorem primeLogChunkSound47_3001999_593 : Encloses primeLogChunkIv47_593 ((primeLogChunk47_593.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_593) (v := primeLogChunkIv47_593) (by
    have hall : primeLogChunk47_593.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_593
theorem primeLogChunkSound47_3001999_594 : Encloses primeLogChunkIv47_594 ((primeLogChunk47_594.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_594) (v := primeLogChunkIv47_594) (by
    have hall : primeLogChunk47_594.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_594
theorem primeLogChunkSound47_3001999_595 : Encloses primeLogChunkIv47_595 ((primeLogChunk47_595.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_595) (v := primeLogChunkIv47_595) (by
    have hall : primeLogChunk47_595.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_595
theorem primeLogChunkSound47_3001999_596 : Encloses primeLogChunkIv47_596 ((primeLogChunk47_596.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_596) (v := primeLogChunkIv47_596) (by
    have hall : primeLogChunk47_596.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_596
theorem primeLogChunkSound47_3001999_597 : Encloses primeLogChunkIv47_597 ((primeLogChunk47_597.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_597) (v := primeLogChunkIv47_597) (by
    have hall : primeLogChunk47_597.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_597
theorem primeLogChunkSound47_3001999_598 : Encloses primeLogChunkIv47_598 ((primeLogChunk47_598.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_598) (v := primeLogChunkIv47_598) (by
    have hall : primeLogChunk47_598.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_598
theorem primeLogChunkSound47_3001999_599 : Encloses primeLogChunkIv47_599 ((primeLogChunk47_599.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_599) (v := primeLogChunkIv47_599) (by
    have hall : primeLogChunk47_599.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_599

def primeLogGroup47_3001999_74 : List ℕ := primeLogChunk47_592 ++ primeLogChunk47_593 ++ primeLogChunk47_594 ++ primeLogChunk47_595 ++ primeLogChunk47_596 ++ primeLogChunk47_597 ++ primeLogChunk47_598 ++ primeLogChunk47_599
theorem primeLogGroupSound47_3001999_74 : Encloses (⟨4544790804,4544793480⟩ : NIV) ((primeLogGroup47_3001999_74.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_592 (primeLogSum47_append primeLogChunkSound47_3001999_593 (primeLogSum47_append primeLogChunkSound47_3001999_594 (primeLogSum47_append primeLogChunkSound47_3001999_595 (primeLogSum47_append primeLogChunkSound47_3001999_596 (primeLogSum47_append primeLogChunkSound47_3001999_597 (primeLogSum47_append primeLogChunkSound47_3001999_598 primeLogChunkSound47_3001999_599)))))))
  have hv : (NIV.add primeLogChunkIv47_592 (NIV.add primeLogChunkIv47_593 (NIV.add primeLogChunkIv47_594 (NIV.add primeLogChunkIv47_595 (NIV.add primeLogChunkIv47_596 (NIV.add primeLogChunkIv47_597 (NIV.add primeLogChunkIv47_598 primeLogChunkIv47_599))))))) = (⟨4544790804,4544793480⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_74, List.append_assoc] using h

theorem primeLogChunkSound47_3001999_600 : Encloses primeLogChunkIv47_600 ((primeLogChunk47_600.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_600) (v := primeLogChunkIv47_600) (by
    have hall : primeLogChunk47_600.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_600
theorem primeLogChunkSound47_3001999_601 : Encloses primeLogChunkIv47_601 ((primeLogChunk47_601.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_601) (v := primeLogChunkIv47_601) (by
    have hall : primeLogChunk47_601.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_601
theorem primeLogChunkSound47_3001999_602 : Encloses primeLogChunkIv47_602 ((primeLogChunk47_602.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_602) (v := primeLogChunkIv47_602) (by
    have hall : primeLogChunk47_602.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_602
theorem primeLogChunkSound47_3001999_603 : Encloses primeLogChunkIv47_603 ((primeLogChunk47_603.map primeLogTerm47).sum) :=
  primeLogList47_checked_sound (ps := primeLogChunk47_603) (v := primeLogChunkIv47_603) (by
    have hall : primeLogChunk47_603.all (fun p => decide (1 ≤ p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) primeLogChunkChecked47_603

def primeLogGroup47_3001999_75 : List ℕ := primeLogChunk47_600 ++ primeLogChunk47_601 ++ primeLogChunk47_602 ++ primeLogChunk47_603
theorem primeLogGroupSound47_3001999_75 : Encloses (⟨2235366388,2235367730⟩ : NIV) ((primeLogGroup47_3001999_75.map primeLogTerm47).sum) := by
  have h := (primeLogSum47_append primeLogChunkSound47_3001999_600 (primeLogSum47_append primeLogChunkSound47_3001999_601 (primeLogSum47_append primeLogChunkSound47_3001999_602 primeLogChunkSound47_3001999_603)))
  have hv : (NIV.add primeLogChunkIv47_600 (NIV.add primeLogChunkIv47_601 (NIV.add primeLogChunkIv47_602 primeLogChunkIv47_603))) = (⟨2235366388,2235367730⟩ : NIV) := by decide +kernel
  rw [hv] at h
  simpa only [primeLogGroup47_3001999_75, List.append_assoc] using h

attribute [local irreducible] primeLogGroup47_3001999_0 primeLogGroup47_3001999_1 primeLogGroup47_3001999_2 primeLogGroup47_3001999_3 primeLogGroup47_3001999_4 primeLogGroup47_3001999_5 primeLogGroup47_3001999_6 primeLogGroup47_3001999_7 primeLogGroup47_3001999_8 primeLogGroup47_3001999_9 primeLogGroup47_3001999_10 primeLogGroup47_3001999_11 primeLogGroup47_3001999_12 primeLogGroup47_3001999_13 primeLogGroup47_3001999_14 primeLogGroup47_3001999_15 primeLogGroup47_3001999_16 primeLogGroup47_3001999_17 primeLogGroup47_3001999_18 primeLogGroup47_3001999_19 primeLogGroup47_3001999_20 primeLogGroup47_3001999_21 primeLogGroup47_3001999_22 primeLogGroup47_3001999_23 primeLogGroup47_3001999_24 primeLogGroup47_3001999_25 primeLogGroup47_3001999_26 primeLogGroup47_3001999_27 primeLogGroup47_3001999_28 primeLogGroup47_3001999_29 primeLogGroup47_3001999_30 primeLogGroup47_3001999_31 primeLogGroup47_3001999_32 primeLogGroup47_3001999_33 primeLogGroup47_3001999_34 primeLogGroup47_3001999_35 primeLogGroup47_3001999_36 primeLogGroup47_3001999_37 primeLogGroup47_3001999_38 primeLogGroup47_3001999_39 primeLogGroup47_3001999_40 primeLogGroup47_3001999_41 primeLogGroup47_3001999_42 primeLogGroup47_3001999_43 primeLogGroup47_3001999_44 primeLogGroup47_3001999_45 primeLogGroup47_3001999_46 primeLogGroup47_3001999_47 primeLogGroup47_3001999_48 primeLogGroup47_3001999_49 primeLogGroup47_3001999_50 primeLogGroup47_3001999_51 primeLogGroup47_3001999_52 primeLogGroup47_3001999_53 primeLogGroup47_3001999_54 primeLogGroup47_3001999_55 primeLogGroup47_3001999_56 primeLogGroup47_3001999_57 primeLogGroup47_3001999_58 primeLogGroup47_3001999_59 primeLogGroup47_3001999_60 primeLogGroup47_3001999_61 primeLogGroup47_3001999_62 primeLogGroup47_3001999_63 primeLogGroup47_3001999_64 primeLogGroup47_3001999_65 primeLogGroup47_3001999_66 primeLogGroup47_3001999_67 primeLogGroup47_3001999_68 primeLogGroup47_3001999_69 primeLogGroup47_3001999_70 primeLogGroup47_3001999_71 primeLogGroup47_3001999_72 primeLogGroup47_3001999_73 primeLogGroup47_3001999_74 primeLogGroup47_3001999_75
def primeLogPrefixList47_3001999 : List ℕ := primeLogGroup47_3001999_0 ++ primeLogGroup47_3001999_1 ++ primeLogGroup47_3001999_2 ++ primeLogGroup47_3001999_3 ++ primeLogGroup47_3001999_4 ++ primeLogGroup47_3001999_5 ++ primeLogGroup47_3001999_6 ++ primeLogGroup47_3001999_7 ++ primeLogGroup47_3001999_8 ++ primeLogGroup47_3001999_9 ++ primeLogGroup47_3001999_10 ++ primeLogGroup47_3001999_11 ++ primeLogGroup47_3001999_12 ++ primeLogGroup47_3001999_13 ++ primeLogGroup47_3001999_14 ++ primeLogGroup47_3001999_15 ++ primeLogGroup47_3001999_16 ++ primeLogGroup47_3001999_17 ++ primeLogGroup47_3001999_18 ++ primeLogGroup47_3001999_19 ++ primeLogGroup47_3001999_20 ++ primeLogGroup47_3001999_21 ++ primeLogGroup47_3001999_22 ++ primeLogGroup47_3001999_23 ++ primeLogGroup47_3001999_24 ++ primeLogGroup47_3001999_25 ++ primeLogGroup47_3001999_26 ++ primeLogGroup47_3001999_27 ++ primeLogGroup47_3001999_28 ++ primeLogGroup47_3001999_29 ++ primeLogGroup47_3001999_30 ++ primeLogGroup47_3001999_31 ++ primeLogGroup47_3001999_32 ++ primeLogGroup47_3001999_33 ++ primeLogGroup47_3001999_34 ++ primeLogGroup47_3001999_35 ++ primeLogGroup47_3001999_36 ++ primeLogGroup47_3001999_37 ++ primeLogGroup47_3001999_38 ++ primeLogGroup47_3001999_39 ++ primeLogGroup47_3001999_40 ++ primeLogGroup47_3001999_41 ++ primeLogGroup47_3001999_42 ++ primeLogGroup47_3001999_43 ++ primeLogGroup47_3001999_44 ++ primeLogGroup47_3001999_45 ++ primeLogGroup47_3001999_46 ++ primeLogGroup47_3001999_47 ++ primeLogGroup47_3001999_48 ++ primeLogGroup47_3001999_49 ++ primeLogGroup47_3001999_50 ++ primeLogGroup47_3001999_51 ++ primeLogGroup47_3001999_52 ++ primeLogGroup47_3001999_53 ++ primeLogGroup47_3001999_54 ++ primeLogGroup47_3001999_55 ++ primeLogGroup47_3001999_56 ++ primeLogGroup47_3001999_57 ++ primeLogGroup47_3001999_58 ++ primeLogGroup47_3001999_59 ++ primeLogGroup47_3001999_60 ++ primeLogGroup47_3001999_61 ++ primeLogGroup47_3001999_62 ++ primeLogGroup47_3001999_63 ++ primeLogGroup47_3001999_64 ++ primeLogGroup47_3001999_65 ++ primeLogGroup47_3001999_66 ++ primeLogGroup47_3001999_67 ++ primeLogGroup47_3001999_68 ++ primeLogGroup47_3001999_69 ++ primeLogGroup47_3001999_70 ++ primeLogGroup47_3001999_71 ++ primeLogGroup47_3001999_72 ++ primeLogGroup47_3001999_73 ++ primeLogGroup47_3001999_74 ++ primeLogGroup47_3001999_75
theorem primeLogPrefixListEq47_3001999 : primeLogPrefixList47_3001999 = coprimeBasePrimes 3001999 := by
  rw [coprimeBasePrimes47_large_eq]
  simpa only [primeLogPrefixList47_3001999, primeLogGroup47_3001999_0, primeLogGroup47_3001999_1, primeLogGroup47_3001999_2, primeLogGroup47_3001999_3, primeLogGroup47_3001999_4, primeLogGroup47_3001999_5, primeLogGroup47_3001999_6, primeLogGroup47_3001999_7, primeLogGroup47_3001999_8, primeLogGroup47_3001999_9, primeLogGroup47_3001999_10, primeLogGroup47_3001999_11, primeLogGroup47_3001999_12, primeLogGroup47_3001999_13, primeLogGroup47_3001999_14, primeLogGroup47_3001999_15, primeLogGroup47_3001999_16, primeLogGroup47_3001999_17, primeLogGroup47_3001999_18, primeLogGroup47_3001999_19, primeLogGroup47_3001999_20, primeLogGroup47_3001999_21, primeLogGroup47_3001999_22, primeLogGroup47_3001999_23, primeLogGroup47_3001999_24, primeLogGroup47_3001999_25, primeLogGroup47_3001999_26, primeLogGroup47_3001999_27, primeLogGroup47_3001999_28, primeLogGroup47_3001999_29, primeLogGroup47_3001999_30, primeLogGroup47_3001999_31, primeLogGroup47_3001999_32, primeLogGroup47_3001999_33, primeLogGroup47_3001999_34, primeLogGroup47_3001999_35, primeLogGroup47_3001999_36, primeLogGroup47_3001999_37, primeLogGroup47_3001999_38, primeLogGroup47_3001999_39, primeLogGroup47_3001999_40, primeLogGroup47_3001999_41, primeLogGroup47_3001999_42, primeLogGroup47_3001999_43, primeLogGroup47_3001999_44, primeLogGroup47_3001999_45, primeLogGroup47_3001999_46, primeLogGroup47_3001999_47, primeLogGroup47_3001999_48, primeLogGroup47_3001999_49, primeLogGroup47_3001999_50, primeLogGroup47_3001999_51, primeLogGroup47_3001999_52, primeLogGroup47_3001999_53, primeLogGroup47_3001999_54, primeLogGroup47_3001999_55, primeLogGroup47_3001999_56, primeLogGroup47_3001999_57, primeLogGroup47_3001999_58, primeLogGroup47_3001999_59, primeLogGroup47_3001999_60, primeLogGroup47_3001999_61, primeLogGroup47_3001999_62, primeLogGroup47_3001999_63, primeLogGroup47_3001999_64, primeLogGroup47_3001999_65, primeLogGroup47_3001999_66, primeLogGroup47_3001999_67, primeLogGroup47_3001999_68, primeLogGroup47_3001999_69, primeLogGroup47_3001999_70, primeLogGroup47_3001999_71, primeLogGroup47_3001999_72, primeLogGroup47_3001999_73, primeLogGroup47_3001999_74, primeLogGroup47_3001999_75, primeAlignmentGroup47_0, primeAlignmentGroup47_1, primeAlignmentGroup47_2, primeAlignmentGroup47_3, primeAlignmentGroup47_4, primeAlignmentGroup47_5, primeAlignmentGroup47_6, primeAlignmentGroup47_7, primeAlignmentGroup47_8, primeAlignmentGroup47_9, primeAlignmentGroup47_10, primeAlignmentGroup47_11, primeAlignmentGroup47_12, primeAlignmentGroup47_13, primeAlignmentGroup47_14, primeAlignmentGroup47_15, primeAlignmentGroup47_16, primeAlignmentGroup47_17, primeAlignmentGroup47_18, primeAlignmentGroup47_19, primeAlignmentGroup47_20, primeAlignmentGroup47_21, primeAlignmentGroup47_22, primeAlignmentGroup47_23, primeAlignmentGroup47_24, primeAlignmentGroup47_25, primeAlignmentGroup47_26, primeAlignmentGroup47_27, primeAlignmentGroup47_28, primeAlignmentGroup47_29, primeAlignmentGroup47_30, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using primeAlignmentGroups47_eq
theorem primeLogPrefixEncloses47_3001999 : Encloses (⟨755366277778987574,755366277779204590⟩ : NIV) (primePowerCorrection 3001999) := by
  have h0 := (primeLogSum47_append primeLogGroupSound47_3001999_0 (primeLogSum47_append primeLogGroupSound47_3001999_1 (primeLogSum47_append primeLogGroupSound47_3001999_2 (primeLogSum47_append primeLogGroupSound47_3001999_3 (primeLogSum47_append primeLogGroupSound47_3001999_4 (primeLogSum47_append primeLogGroupSound47_3001999_5 (primeLogSum47_append primeLogGroupSound47_3001999_6 (primeLogSum47_append primeLogGroupSound47_3001999_7 (primeLogSum47_append primeLogGroupSound47_3001999_8 (primeLogSum47_append primeLogGroupSound47_3001999_9 (primeLogSum47_append primeLogGroupSound47_3001999_10 (primeLogSum47_append primeLogGroupSound47_3001999_11 (primeLogSum47_append primeLogGroupSound47_3001999_12 (primeLogSum47_append primeLogGroupSound47_3001999_13 (primeLogSum47_append primeLogGroupSound47_3001999_14 (primeLogSum47_append primeLogGroupSound47_3001999_15 (primeLogSum47_append primeLogGroupSound47_3001999_16 (primeLogSum47_append primeLogGroupSound47_3001999_17 (primeLogSum47_append primeLogGroupSound47_3001999_18 (primeLogSum47_append primeLogGroupSound47_3001999_19 (primeLogSum47_append primeLogGroupSound47_3001999_20 (primeLogSum47_append primeLogGroupSound47_3001999_21 (primeLogSum47_append primeLogGroupSound47_3001999_22 (primeLogSum47_append primeLogGroupSound47_3001999_23 (primeLogSum47_append primeLogGroupSound47_3001999_24 (primeLogSum47_append primeLogGroupSound47_3001999_25 (primeLogSum47_append primeLogGroupSound47_3001999_26 (primeLogSum47_append primeLogGroupSound47_3001999_27 (primeLogSum47_append primeLogGroupSound47_3001999_28 (primeLogSum47_append primeLogGroupSound47_3001999_29 (primeLogSum47_append primeLogGroupSound47_3001999_30 (primeLogSum47_append primeLogGroupSound47_3001999_31 (primeLogSum47_append primeLogGroupSound47_3001999_32 (primeLogSum47_append primeLogGroupSound47_3001999_33 (primeLogSum47_append primeLogGroupSound47_3001999_34 (primeLogSum47_append primeLogGroupSound47_3001999_35 (primeLogSum47_append primeLogGroupSound47_3001999_36 (primeLogSum47_append primeLogGroupSound47_3001999_37 (primeLogSum47_append primeLogGroupSound47_3001999_38 (primeLogSum47_append primeLogGroupSound47_3001999_39 (primeLogSum47_append primeLogGroupSound47_3001999_40 (primeLogSum47_append primeLogGroupSound47_3001999_41 (primeLogSum47_append primeLogGroupSound47_3001999_42 (primeLogSum47_append primeLogGroupSound47_3001999_43 (primeLogSum47_append primeLogGroupSound47_3001999_44 (primeLogSum47_append primeLogGroupSound47_3001999_45 (primeLogSum47_append primeLogGroupSound47_3001999_46 (primeLogSum47_append primeLogGroupSound47_3001999_47 (primeLogSum47_append primeLogGroupSound47_3001999_48 (primeLogSum47_append primeLogGroupSound47_3001999_49 (primeLogSum47_append primeLogGroupSound47_3001999_50 (primeLogSum47_append primeLogGroupSound47_3001999_51 (primeLogSum47_append primeLogGroupSound47_3001999_52 (primeLogSum47_append primeLogGroupSound47_3001999_53 (primeLogSum47_append primeLogGroupSound47_3001999_54 (primeLogSum47_append primeLogGroupSound47_3001999_55 (primeLogSum47_append primeLogGroupSound47_3001999_56 (primeLogSum47_append primeLogGroupSound47_3001999_57 (primeLogSum47_append primeLogGroupSound47_3001999_58 (primeLogSum47_append primeLogGroupSound47_3001999_59 (primeLogSum47_append primeLogGroupSound47_3001999_60 (primeLogSum47_append primeLogGroupSound47_3001999_61 (primeLogSum47_append primeLogGroupSound47_3001999_62 (primeLogSum47_append primeLogGroupSound47_3001999_63 (primeLogSum47_append primeLogGroupSound47_3001999_64 (primeLogSum47_append primeLogGroupSound47_3001999_65 (primeLogSum47_append primeLogGroupSound47_3001999_66 (primeLogSum47_append primeLogGroupSound47_3001999_67 (primeLogSum47_append primeLogGroupSound47_3001999_68 (primeLogSum47_append primeLogGroupSound47_3001999_69 (primeLogSum47_append primeLogGroupSound47_3001999_70 (primeLogSum47_append primeLogGroupSound47_3001999_71 (primeLogSum47_append primeLogGroupSound47_3001999_72 (primeLogSum47_append primeLogGroupSound47_3001999_73 (primeLogSum47_append primeLogGroupSound47_3001999_74 primeLogGroupSound47_3001999_75)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hv : (NIV.add (⟨755329525683998569,755329525684001587⟩ : NIV) (NIV.add (⟨22184218842133,22184218845865⟩ : NIV) (NIV.add (⟨5566471071684,5566471075197⟩ : NIV) (NIV.add (⟨2543917680660,2543917684070⟩ : NIV) (NIV.add (⟨1445154029322,1445154032628⟩ : NIV) (NIV.add (⟨945253727309,945253730587⟩ : NIV) (NIV.add (⟨657009139256,657009142464⟩ : NIV) (NIV.add (⟨431666242390,431666245160⟩ : NIV) (NIV.add (⟨390308785636,390308788814⟩ : NIV) (NIV.add (⟨304337735089,304337738194⟩ : NIV) (NIV.add (⟨247398550906,247398553996⟩ : NIV) (NIV.add (⟨204622934772,204622937838⟩ : NIV) (NIV.add (⟨174195366615,174195369702⟩ : NIV) (NIV.add (⟨146664758368,146664761399⟩ : NIV) (NIV.add (⟨126623581347,126623584365⟩ : NIV) (NIV.add (⟨110990933914,110990936933⟩ : NIV) (NIV.add (⟨96028841887,96028844845⟩ : NIV) (NIV.add (⟨85919471088,85919474060⟩ : NIV) (NIV.add (⟨77275742273,77275745256⟩ : NIV) (NIV.add (⟨68778703117,68778706065⟩ : NIV) (NIV.add (⟨62248016008,62248018951⟩ : NIV) (NIV.add (⟨56430708250,56430711180⟩ : NIV) (NIV.add (⟨51568283972,51568286900⟩ : NIV) (NIV.add (⟨47184975219,47184978138⟩ : NIV) (NIV.add (⟨42727351956,42727354825⟩ : NIV) (NIV.add (⟨40107986667,40107989581⟩ : NIV) (NIV.add (⟨36402234197,36402237048⟩ : NIV) (NIV.add (⟨34236971910,34236974794⟩ : NIV) (NIV.add (⟨31932094971,31932097855⟩ : NIV) (NIV.add (⟨29995840598,29995843498⟩ : NIV) (NIV.add (⟨27557696786,27557699629⟩ : NIV) (NIV.add (⟨25799599893,25799602729⟩ : NIV) (NIV.add (⟨24355005812,24355008657⟩ : NIV) (NIV.add (⟨22827749217,22827752047⟩ : NIV) (NIV.add (⟨21630704682,21630707523⟩ : NIV) (NIV.add (⟨20095854255,20095857045⟩ : NIV) (NIV.add (⟨19483931381,19483934237⟩ : NIV) (NIV.add (⟨18271885752,18271888576⟩ : NIV) (NIV.add (⟨17219324671,17219327472⟩ : NIV) (NIV.add (⟨16293642229,16293645016⟩ : NIV) (NIV.add (⟨15510232331,15510235117⟩ : NIV) (NIV.add (⟨14803051154,14803053942⟩ : NIV) (NIV.add (⟨14295896630,14295899451⟩ : NIV) (NIV.add (⟨13302599529,13302602276⟩ : NIV) (NIV.add (⟨12879513160,12879515940⟩ : NIV) (NIV.add (⟨12294260767,12294263538⟩ : NIV) (NIV.add (⟨11911246714,11911249515⟩ : NIV) (NIV.add (⟨11310039713,11310042485⟩ : NIV) (NIV.add (⟨10905779488,10905782272⟩ : NIV) (NIV.add (⟨10270587020,10270589748⟩ : NIV) (NIV.add (⟨10129981813,10129984611⟩ : NIV) (NIV.add (⟨9527894012,9527896746⟩ : NIV) (NIV.add (⟨9207834675,9207837418⟩ : NIV) (NIV.add (⟨8901077575,8901080326⟩ : NIV) (NIV.add (⟨8589526531,8589529283⟩ : NIV) (NIV.add (⟨8140095635,8140098337⟩ : NIV) (NIV.add (⟨8029804241,8029807001⟩ : NIV) (NIV.add (⟨7723688559,7723691306⟩ : NIV) (NIV.add (⟨7310171878,7310174567⟩ : NIV) (NIV.add (⟨7146526348,7146529065⟩ : NIV) (NIV.add (⟨6941772612,6941775338⟩ : NIV) (NIV.add (⟨6708093329,6708096049⟩ : NIV) (NIV.add (⟨6427341131,6427343820⟩ : NIV) (NIV.add (⟨6311477929,6311480652⟩ : NIV) (NIV.add (⟨6152370288,6152373025⟩ : NIV) (NIV.add (⟨5858651234,5858653919⟩ : NIV) (NIV.add (⟨5798280394,5798283131⟩ : NIV) (NIV.add (⟨5547441159,5547443855⟩ : NIV) (NIV.add (⟨5364114856,5364117538⟩ : NIV) (NIV.add (⟨5218608516,5218611200⟩ : NIV) (NIV.add (⟨5190120102,5190122847⟩ : NIV) (NIV.add (⟨4951377404,4951380095⟩ : NIV) (NIV.add (⟨4769017448,4769020111⟩ : NIV) (NIV.add (⟨4680361446,4680364130⟩ : NIV) (NIV.add (⟨4544790804,4544793480⟩ : NIV) (⟨2235366388,2235367730⟩ : NIV)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = (⟨755366277778987574,755366277779204590⟩ : NIV) := by decide +kernel
  rw [hv] at h0
  have h : Encloses (⟨755366277778987574,755366277779204590⟩ : NIV) ((primeLogPrefixList47_3001999.map primeLogTerm47).sum) := by
    simpa only [primeLogPrefixList47_3001999, List.append_assoc] using h0
  rw [primeLogPrefixListEq47_3001999, primeLogListSum47_eq_prefix (coprimeBasePrimes_covers (by norm_num)) (List.Pairwise.nodup (coprimeBasePrimes_sorted 3001999))] at h
  exact h
theorem primeLogPrefixBounds47_3001999 : (755366277778987574/1000000000000000000 : ℝ) ≤ primePowerCorrection 3001999 ∧ primePowerCorrection 3001999 ≤ (755366277779204590/1000000000000000000 : ℝ) := by
  have h := primeLogPrefixEncloses47_3001999
  norm_num [Encloses,ivScale] at h
  constructor <;> linarith [h.1,h.2]

end BrunTitchmarsh
