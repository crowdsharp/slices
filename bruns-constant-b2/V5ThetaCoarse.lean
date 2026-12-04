import JacobsthalFormal.PrimeTailInfiniteAbelV230
import JacobsthalFormal.FastSharpLogV226
import JacobsthalFormal.SupportAbelIdentityV215
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import JacobsthalFormal.PrimePowerCorrectionV28
import JacobsthalFormal.PrimePowerUpperCertificateV215
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import BrunTitchmarsh.PrimeTailEnclosure47
import BrunTitchmarsh.EulerGamma47
import BrunTitchmarsh.PrimeLogPrefix47_3001999
import Mathlib.Tactic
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
import BrunTitchmarsh.PrimeTailLower47

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 200000
namespace JacobsthalFormal.V5Transfer.ThetaCoarse
open BrunTitchmarsh JacobsthalLean
open scoped BigOperators
noncomputable section

def logList (ps : List ℕ) : ℝ := (ps.map (fun (p : ℕ) => Real.log (p:ℝ))).sum

theorem log_nat_le_of_checked (N B : ℕ)
    (hc : (sharpLogPosNat N).any (fun v => decide (v.hi≤B*10^18))=true) :
    Real.log (N:ℝ) ≤ B := by
  cases hv : sharpLogPosNat N with
  | none => simp [hv] at hc
  | some v =>
    have hh : v.hi≤B*10^18 := by simpa [hv] using hc
    have hs := (encloses_sharpLogPosNat hv).2
    have hhR : (v.hi:ℝ) ≤ (B:ℝ)*10^18 := by exact_mod_cast hh
    norm_num [ivScale] at hs
    norm_num at hhR
    linarith

theorem logList_le_uniform {ps : List ℕ} {N B : ℕ}
    (hp : ps.all (fun p=>decide (1≤p ∧ p≤N))=true)
    (hl : Real.log (N:ℝ)≤B) : logList ps ≤ ps.length*B := by
  have hbound (p : ℕ) (h : p∈ps) : Real.log (p:ℝ)≤B := by
    have hm := of_decide_eq_true (List.all_eq_true.mp hp p h)
    exact (Real.log_le_log (by exact_mod_cast (show 0<p by omega)) (by exact_mod_cast hm.2)).trans hl
  have aux (qs : List ℕ) (h : ∀ p∈qs, Real.log (p:ℝ)≤B) : logList qs≤qs.length*B := by
    induction qs with
    | nil => simp [logList]
    | cons p qs ih =>
      have hh := ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
      have ht := h p List.mem_cons_self
      simp only [logList,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
      nlinarith
  exact aux ps hbound

theorem logList_le_weighted {ps : List ℕ} {N : ℕ} {v : NIV}
    (hp : ps.all (fun p=>decide (1≤p ∧ p≤N))=true)
    (hv : Encloses v ((ps.map primeLogTerm47).sum)) :
    logList ps ≤ (N:ℝ)*((N:ℝ)-1)*(v.hi:ℝ)/10^18 := by
  have compare (p : ℕ) (h : p∈ps) :
      Real.log (p:ℝ) ≤ (N:ℝ)*((N:ℝ)-1)*primeLogTerm47 p := by
    have hm := of_decide_eq_true (List.all_eq_true.mp hp p h)
    have hp1 : (1:ℝ)≤p := by exact_mod_cast hm.1
    have hpN : (p:ℝ)≤N := by exact_mod_cast hm.2
    by_cases he : p=1
    · subst p;simp [primeLogTerm47]
    · have hp2 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
      have hp0 : (0:ℝ)<p := by linarith
      have hpm : 0<(p:ℝ)-1 := by linarith
      have hpn : (p:ℝ)-1≠0 := hpm.ne'
      have hb : (p:ℝ)*((p:ℝ)-1) ≤ (N:ℝ)*((N:ℝ)-1) := by nlinarith
      have hn : 0≤primeLogTerm47 p := by
        unfold primeLogTerm47
        exact div_nonneg (Real.log_nonneg hp1) (by positivity)
      have hh := mul_le_mul_of_nonneg_right hb hn
      have hid : (p:ℝ)*((p:ℝ)-1)*primeLogTerm47 p=Real.log (p:ℝ) := by
        unfold primeLogTerm47;field_simp [hp0.ne',hpn]
      rwa [hid] at hh
  have aux (qs : List ℕ) (h : ∀ p∈qs,
      Real.log (p:ℝ) ≤ (N:ℝ)*((N:ℝ)-1)*primeLogTerm47 p) :
      logList qs ≤ (N:ℝ)*((N:ℝ)-1)*(qs.map primeLogTerm47).sum := by
    induction qs with
    | nil => simp [logList]
    | cons p qs ih =>
      have hh := ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
      have ht := h p List.mem_cons_self
      simp only [logList,List.map_cons,List.sum_cons,mul_add] at *
      linarith
  have hs := aux ps compare
  by_cases hn : ps=[]
  · subst ps
    simp only [logList,List.map_nil,List.sum_nil]
    have hC : 0≤(N:ℝ)*((N:ℝ)-1) := by
      by_cases hN : N=0
      · simp [hN]
      · have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hN1)
    positivity
  · obtain ⟨p,hp'⟩ := List.exists_mem_of_ne_nil ps hn
    have hpN := of_decide_eq_true (List.all_eq_true.mp hp p hp')
    have hN : (1:ℝ)≤N := by exact_mod_cast (le_trans hpN.1 hpN.2)
    have hC : 0≤(N:ℝ)*((N:ℝ)-1) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hN)
    have hu : (ps.map primeLogTerm47).sum≤(v.hi:ℝ)/10^18 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<10^18)).mpr
      convert hv.2 using 1 <;> norm_num [ivScale]
    exact hs.trans ((mul_le_mul_of_nonneg_left hu hC).trans_eq (by ring))

theorem logList_le_weighted_nat {ps : List ℕ} {N U : ℕ} {v : NIV}
    (hN : 1≤N) (hp : ps.all (fun p=>decide (1≤p ∧ p≤N))=true)
    (hv : Encloses v ((ps.map primeLogTerm47).sum))
    (hc : N*(N-1)*v.hi≤U*10^18) : logList ps≤U := by
  apply (logList_le_weighted hp hv).trans
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<10^18)).mpr
  have h : (N:ℝ)*(((N-1:ℕ):ℝ))*(v.hi:ℝ)≤(U:ℝ)*10^18 := by exact_mod_cast hc
  simpa only [Nat.cast_sub hN,Nat.cast_one] using h

attribute [local irreducible] primeLogChunk47_0 primeLogChunk47_1 primeLogChunk47_2 primeLogChunk47_3 primeLogChunk47_4 primeLogChunk47_5 primeLogChunk47_6 primeLogChunk47_7 primeLogChunk47_8 primeLogChunk47_9 primeLogChunk47_10 primeLogChunk47_11 primeLogChunk47_12 primeLogChunk47_13 primeLogChunk47_14 primeLogChunk47_15 primeLogChunk47_16 primeLogChunk47_17 primeLogChunk47_18 primeLogChunk47_19 primeLogChunk47_20 primeLogChunk47_21 primeLogChunk47_22 primeLogChunk47_23 primeLogChunk47_24 primeLogChunk47_25 primeLogChunk47_26 primeLogChunk47_27 primeLogChunk47_28 primeLogChunk47_29 primeLogChunk47_30 primeLogChunk47_31 primeLogChunk47_32 primeLogChunk47_33 primeLogChunk47_34 primeLogChunk47_35 primeLogChunk47_36 primeLogChunk47_37 primeLogChunk47_38 primeLogChunk47_39 primeLogChunk47_40 primeLogChunk47_41 primeLogChunk47_42 primeLogChunk47_43 primeLogChunk47_44 primeLogChunk47_45 primeLogChunk47_46 primeLogChunk47_47 primeLogChunk47_48 primeLogChunk47_49 primeLogChunk47_50 primeLogChunk47_51 primeLogChunk47_52 primeLogChunk47_53 primeLogChunk47_54 primeLogChunk47_55 primeLogChunk47_56 primeLogChunk47_57 primeLogChunk47_58 primeLogChunk47_59 primeLogChunk47_60 primeLogChunk47_61 primeLogChunk47_62 primeLogChunk47_63 primeLogChunk47_64 primeLogChunk47_65 primeLogChunk47_66 primeLogChunk47_67 primeLogChunk47_68 primeLogChunk47_69 primeLogChunk47_70 primeLogChunk47_71 primeLogChunk47_72 primeLogChunk47_73 primeLogChunk47_74 primeLogChunk47_75 primeLogChunk47_76 primeLogChunk47_77 primeLogChunk47_78 primeLogChunk47_79 primeLogChunk47_80 primeLogChunk47_81 primeLogChunk47_82 primeLogChunk47_83 primeLogChunk47_84 primeLogChunk47_85 primeLogChunk47_86 primeLogChunk47_87 primeLogChunk47_88 primeLogChunk47_89 primeLogChunk47_90 primeLogChunk47_91 primeLogChunk47_92 primeLogChunk47_93 primeLogChunk47_94 primeLogChunk47_95 primeLogChunk47_96 primeLogChunk47_97 primeLogChunk47_98 primeLogChunk47_99 primeLogChunk47_100 primeLogChunk47_101 primeLogChunk47_102 primeLogChunk47_103 primeLogChunk47_104 primeLogChunk47_105 primeLogChunk47_106 primeLogChunk47_107 primeLogChunk47_108 primeLogChunk47_109 primeLogChunk47_110 primeLogChunk47_111 primeLogChunk47_112 primeLogChunk47_113 primeLogChunk47_114 primeLogChunk47_115 primeLogChunk47_116 primeLogChunk47_117 primeLogChunk47_118 primeLogChunk47_119 primeLogChunk47_120 primeLogChunk47_121 primeLogChunk47_122 primeLogChunk47_123 primeLogChunk47_124 primeLogChunk47_125 primeLogChunk47_126 primeLogChunk47_127 primeLogChunk47_128 primeLogChunk47_129 primeLogChunk47_130 primeLogChunk47_131 primeLogChunk47_132 primeLogChunk47_133 primeLogChunk47_134 primeLogChunk47_135 primeLogChunk47_136 primeLogChunk47_137 primeLogChunk47_138 primeLogChunk47_139 primeLogChunk47_140 primeLogChunk47_141 primeLogChunk47_142 primeLogChunk47_143 primeLogChunk47_144 primeLogChunk47_145 primeLogChunk47_146 primeLogChunk47_147 primeLogChunk47_148 primeLogChunk47_149 primeLogChunk47_150 primeLogChunk47_151 primeLogChunk47_152 primeLogChunk47_153 primeLogChunk47_154 primeLogChunk47_155 primeLogChunk47_156 primeLogChunk47_157 primeLogChunk47_158 primeLogChunk47_159 primeLogChunk47_160 primeLogChunk47_161 primeLogChunk47_162 primeLogChunk47_163 primeLogChunk47_164 primeLogChunk47_165 primeLogChunk47_166 primeLogChunk47_167 primeLogChunk47_168 primeLogChunk47_169 primeLogChunk47_170 primeLogChunk47_171 primeLogChunk47_172 primeLogChunk47_173 primeLogChunk47_174 primeLogChunk47_175 primeLogChunk47_176 primeLogChunk47_177 primeLogChunk47_178 primeLogChunk47_179 primeLogChunk47_180 primeLogChunk47_181 primeLogChunk47_182 primeLogChunk47_183 primeLogChunk47_184 primeLogChunk47_185 primeLogChunk47_186 primeLogChunk47_187 primeLogChunk47_188 primeLogChunk47_189 primeLogChunk47_190 primeLogChunk47_191 primeLogChunk47_192 primeLogChunk47_193 primeLogChunk47_194 primeLogChunk47_195 primeLogChunk47_196 primeLogChunk47_197 primeLogChunk47_198 primeLogChunk47_199 primeLogChunk47_200 primeLogChunk47_201 primeLogChunk47_202 primeLogChunk47_203 primeLogChunk47_204 primeLogChunk47_205 primeLogChunk47_206 primeLogChunk47_207 primeLogChunk47_208 primeLogChunk47_209 primeLogChunk47_210 primeLogChunk47_211 primeLogChunk47_212 primeLogChunk47_213 primeLogChunk47_214 primeLogChunk47_215 primeLogChunk47_216 primeLogChunk47_217 primeLogChunk47_218 primeLogChunk47_219 primeLogChunk47_220 primeLogChunk47_221 primeLogChunk47_222 primeLogChunk47_223 primeLogChunk47_224 primeLogChunk47_225 primeLogChunk47_226 primeLogChunk47_227 primeLogChunk47_228 primeLogChunk47_229 primeLogChunk47_230 primeLogChunk47_231 primeLogChunk47_232 primeLogChunk47_233 primeLogChunk47_234 primeLogChunk47_235 primeLogChunk47_236 primeLogChunk47_237 primeLogChunk47_238 primeLogChunk47_239 primeLogChunk47_240 primeLogChunk47_241 primeLogChunk47_242 primeLogChunk47_243 primeLogChunk47_244 primeLogChunk47_245 primeLogChunk47_246 primeLogChunk47_247 primeLogChunk47_248 primeLogChunk47_249 primeLogChunk47_250 primeLogChunk47_251 primeLogChunk47_252 primeLogChunk47_253 primeLogChunk47_254 primeLogChunk47_255 primeLogChunk47_256 primeLogChunk47_257 primeLogChunk47_258 primeLogChunk47_259 primeLogChunk47_260 primeLogChunk47_261 primeLogChunk47_262 primeLogChunk47_263 primeLogChunk47_264 primeLogChunk47_265 primeLogChunk47_266 primeLogChunk47_267 primeLogChunk47_268 primeLogChunk47_269 primeLogChunk47_270 primeLogChunk47_271 primeLogChunk47_272 primeLogChunk47_273 primeLogChunk47_274 primeLogChunk47_275 primeLogChunk47_276 primeLogChunk47_277 primeLogChunk47_278 primeLogChunk47_279 primeLogChunk47_280 primeLogChunk47_281 primeLogChunk47_282 primeLogChunk47_283 primeLogChunk47_284 primeLogChunk47_285 primeLogChunk47_286 primeLogChunk47_287 primeLogChunk47_288 primeLogChunk47_289 primeLogChunk47_290 primeLogChunk47_291 primeLogChunk47_292 primeLogChunk47_293 primeLogChunk47_294 primeLogChunk47_295 primeLogChunk47_296 primeLogChunk47_297 primeLogChunk47_298 primeLogChunk47_299 primeLogChunk47_300 primeLogChunk47_301 primeLogChunk47_302 primeLogChunk47_303 primeLogChunk47_304 primeLogChunk47_305 primeLogChunk47_306 primeLogChunk47_307 primeLogChunk47_308 primeLogChunk47_309 primeLogChunk47_310 primeLogChunk47_311 primeLogChunk47_312 primeLogChunk47_313 primeLogChunk47_314 primeLogChunk47_315 primeLogChunk47_316 primeLogChunk47_317 primeLogChunk47_318 primeLogChunk47_319 primeLogChunk47_320 primeLogChunk47_321 primeLogChunk47_322 primeLogChunk47_323 primeLogChunk47_324 primeLogChunk47_325 primeLogChunk47_326 primeLogChunk47_327 primeLogChunk47_328 primeLogChunk47_329 primeLogChunk47_330 primeLogChunk47_331 primeLogChunk47_332 primeLogChunk47_333 primeLogChunk47_334 primeLogChunk47_335 primeLogChunk47_336 primeLogChunk47_337 primeLogChunk47_338 primeLogChunk47_339 primeLogChunk47_340 primeLogChunk47_341 primeLogChunk47_342 primeLogChunk47_343 primeLogChunk47_344 primeLogChunk47_345 primeLogChunk47_346 primeLogChunk47_347 primeLogChunk47_348 primeLogChunk47_349 primeLogChunk47_350 primeLogChunk47_351 primeLogChunk47_352 primeLogChunk47_353 primeLogChunk47_354 primeLogChunk47_355 primeLogChunk47_356 primeLogChunk47_357 primeLogChunk47_358 primeLogChunk47_359 primeLogChunk47_360 primeLogChunk47_361 primeLogChunk47_362 primeLogChunk47_363 primeLogChunk47_364 primeLogChunk47_365 primeLogChunk47_366 primeLogChunk47_367 primeLogChunk47_368 primeLogChunk47_369 primeLogChunk47_370 primeLogChunk47_371 primeLogChunk47_372 primeLogChunk47_373 primeLogChunk47_374 primeLogChunk47_375 primeLogChunk47_376 primeLogChunk47_377 primeLogChunk47_378 primeLogChunk47_379 primeLogChunk47_380 primeLogChunk47_381 primeLogChunk47_382 primeLogChunk47_383 primeLogChunk47_384 primeLogChunk47_385 primeLogChunk47_386 primeLogChunk47_387 primeLogChunk47_388 primeLogChunk47_389 primeLogChunk47_390 primeLogChunk47_391 primeLogChunk47_392 primeLogChunk47_393 primeLogChunk47_394 primeLogChunk47_395 primeLogChunk47_396 primeLogChunk47_397 primeLogChunk47_398 primeLogChunk47_399 primeLogChunk47_400 primeLogChunk47_401 primeLogChunk47_402 primeLogChunk47_403 primeLogChunk47_404 primeLogChunk47_405 primeLogChunk47_406 primeLogChunk47_407 primeLogChunk47_408 primeLogChunk47_409 primeLogChunk47_410 primeLogChunk47_411 primeLogChunk47_412 primeLogChunk47_413 primeLogChunk47_414 primeLogChunk47_415 primeLogChunk47_416 primeLogChunk47_417 primeLogChunk47_418 primeLogChunk47_419 primeLogChunk47_420 primeLogChunk47_421 primeLogChunk47_422 primeLogChunk47_423 primeLogChunk47_424 primeLogChunk47_425 primeLogChunk47_426 primeLogChunk47_427 primeLogChunk47_428 primeLogChunk47_429 primeLogChunk47_430 primeLogChunk47_431 primeLogChunk47_432 primeLogChunk47_433 primeLogChunk47_434 primeLogChunk47_435 primeLogChunk47_436 primeLogChunk47_437 primeLogChunk47_438 primeLogChunk47_439 primeLogChunk47_440 primeLogChunk47_441 primeLogChunk47_442 primeLogChunk47_443 primeLogChunk47_444 primeLogChunk47_445 primeLogChunk47_446 primeLogChunk47_447 primeLogChunk47_448 primeLogChunk47_449 primeLogChunk47_450 primeLogChunk47_451 primeLogChunk47_452 primeLogChunk47_453 primeLogChunk47_454 primeLogChunk47_455 primeLogChunk47_456 primeLogChunk47_457 primeLogChunk47_458 primeLogChunk47_459 primeLogChunk47_460 primeLogChunk47_461 primeLogChunk47_462 primeLogChunk47_463 primeLogChunk47_464 primeLogChunk47_465 primeLogChunk47_466 primeLogChunk47_467 primeLogChunk47_468 primeLogChunk47_469 primeLogChunk47_470 primeLogChunk47_471 primeLogChunk47_472 primeLogChunk47_473 primeLogChunk47_474 primeLogChunk47_475 primeLogChunk47_476 primeLogChunk47_477 primeLogChunk47_478 primeLogChunk47_479 primeLogChunk47_480 primeLogChunk47_481 primeLogChunk47_482 primeLogChunk47_483 primeLogChunk47_484 primeLogChunk47_485 primeLogChunk47_486 primeLogChunk47_487 primeLogChunk47_488 primeLogChunk47_489 primeLogChunk47_490 primeLogChunk47_491 primeLogChunk47_492 primeLogChunk47_493 primeLogChunk47_494 primeLogChunk47_495 primeLogChunk47_496 primeLogChunk47_497 primeLogChunk47_498 primeLogChunk47_499 primeLogChunk47_500 primeLogChunk47_501 primeLogChunk47_502 primeLogChunk47_503 primeLogChunk47_504 primeLogChunk47_505 primeLogChunk47_506 primeLogChunk47_507 primeLogChunk47_508 primeLogChunk47_509 primeLogChunk47_510 primeLogChunk47_511 primeLogChunk47_512 primeLogChunk47_513 primeLogChunk47_514 primeLogChunk47_515 primeLogChunk47_516 primeLogChunk47_517 primeLogChunk47_518 primeLogChunk47_519 primeLogChunk47_520 primeLogChunk47_521 primeLogChunk47_522 primeLogChunk47_523 primeLogChunk47_524 primeLogChunk47_525 primeLogChunk47_526 primeLogChunk47_527 primeLogChunk47_528 primeLogChunk47_529 primeLogChunk47_530 primeLogChunk47_531 primeLogChunk47_532 primeLogChunk47_533 primeLogChunk47_534 primeLogChunk47_535 primeLogChunk47_536 primeLogChunk47_537 primeLogChunk47_538 primeLogChunk47_539 primeLogChunk47_540 primeLogChunk47_541 primeLogChunk47_542 primeLogChunk47_543 primeLogChunk47_544 primeLogChunk47_545 primeLogChunk47_546 primeLogChunk47_547 primeLogChunk47_548 primeLogChunk47_549 primeLogChunk47_550 primeLogChunk47_551 primeLogChunk47_552 primeLogChunk47_553 primeLogChunk47_554 primeLogChunk47_555 primeLogChunk47_556 primeLogChunk47_557 primeLogChunk47_558 primeLogChunk47_559 primeLogChunk47_560 primeLogChunk47_561 primeLogChunk47_562 primeLogChunk47_563 primeLogChunk47_564 primeLogChunk47_565 primeLogChunk47_566 primeLogChunk47_567 primeLogChunk47_568 primeLogChunk47_569 primeLogChunk47_570 primeLogChunk47_571 primeLogChunk47_572 primeLogChunk47_573 primeLogChunk47_574 primeLogChunk47_575 primeLogChunk47_576 primeLogChunk47_577 primeLogChunk47_578 primeLogChunk47_579 primeLogChunk47_580 primeLogChunk47_581 primeLogChunk47_582 primeLogChunk47_583 primeLogChunk47_584 primeLogChunk47_585 primeLogChunk47_586 primeLogChunk47_587 primeLogChunk47_588 primeLogChunk47_589 primeLogChunk47_590 primeLogChunk47_591 primeLogChunk47_592 primeLogChunk47_593 primeLogChunk47_594 primeLogChunk47_595 primeLogChunk47_596 primeLogChunk47_597 primeLogChunk47_598 primeLogChunk47_599 primeLogChunk47_600 primeLogChunk47_601 primeLogChunk47_602 primeLogChunk47_603

theorem chunk_0 : logList primeLogChunk47_0≤2424 := by
  have h := logList_le_uniform (ps:=primeLogChunk47_0) (N:=1999) (B:=8)
    (by decide +kernel) (log_nat_le_of_checked 1999 8 (by decide +kernel))
  have hn : primeLogChunk47_0.length=303 := by decide +kernel
  rw [hn] at h
  norm_num at h
  exact h

theorem chunk_1 : logList primeLogChunk47_1≤7832 :=
  logList_le_weighted_nat (N:=5099) (v:=primeLogChunkIv47_1)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_1 (by decide +kernel)

theorem chunk_2 : logList primeLogChunk47_2≤5526 :=
  logList_le_weighted_nat (N:=8467) (v:=primeLogChunkIv47_2)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_2 (by decide +kernel)

theorem chunk_3 : logList primeLogChunk47_3≤4962 :=
  logList_le_weighted_nat (N:=11987) (v:=primeLogChunkIv47_3)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_3 (by decide +kernel)

theorem chunk_4 : logList primeLogChunk47_4≤4147 :=
  logList_le_weighted_nat (N:=15259) (v:=primeLogChunkIv47_4)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_4 (by decide +kernel)

theorem chunk_5 : logList primeLogChunk47_5≤4040 :=
  logList_le_weighted_nat (N:=18523) (v:=primeLogChunkIv47_5)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_5 (by decide +kernel)

theorem chunk_6 : logList primeLogChunk47_6≤4005 :=
  logList_le_weighted_nat (N:=21997) (v:=primeLogChunkIv47_6)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_6 (by decide +kernel)

theorem chunk_7 : logList primeLogChunk47_7≤5980 :=
  logList_le_weighted_nat (N:=26879) (v:=primeLogChunkIv47_7)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_7 (by decide +kernel)

theorem chunk_8 : logList primeLogChunk47_8≤5933 :=
  logList_le_weighted_nat (N:=31991) (v:=primeLogChunkIv47_8)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_8 (by decide +kernel)

theorem chunk_9 : logList primeLogChunk47_9≤5797 :=
  logList_le_weighted_nat (N:=36899) (v:=primeLogChunkIv47_9)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_9 (by decide +kernel)

theorem chunk_10 : logList primeLogChunk47_10≤5774 :=
  logList_le_weighted_nat (N:=41999) (v:=primeLogChunkIv47_10)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_10 (by decide +kernel)

theorem chunk_11 : logList primeLogChunk47_11≤5564 :=
  logList_le_weighted_nat (N:=47057) (v:=primeLogChunkIv47_11)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_11 (by decide +kernel)

theorem chunk_12 : logList primeLogChunk47_12≤5540 :=
  logList_le_weighted_nat (N:=51991) (v:=primeLogChunkIv47_12)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_12 (by decide +kernel)

theorem chunk_13 : logList primeLogChunk47_13≤5435 :=
  logList_le_weighted_nat (N:=56941) (v:=primeLogChunkIv47_13)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_13 (by decide +kernel)

theorem chunk_14 : logList primeLogChunk47_14≤5476 :=
  logList_le_weighted_nat (N:=61991) (v:=primeLogChunkIv47_14)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_14 (by decide +kernel)

theorem chunk_15 : logList primeLogChunk47_15≤5365 :=
  logList_le_weighted_nat (N:=67049) (v:=primeLogChunkIv47_15)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_15 (by decide +kernel)

theorem chunk_16 : logList primeLogChunk47_16≤5359 :=
  logList_le_weighted_nat (N:=71999) (v:=primeLogChunkIv47_16)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_16 (by decide +kernel)

theorem chunk_17 : logList primeLogChunk47_17≤5330 :=
  logList_le_weighted_nat (N:=77041) (v:=primeLogChunkIv47_17)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_17 (by decide +kernel)

theorem chunk_18 : logList primeLogChunk47_18≤5340 :=
  logList_le_weighted_nat (N:=81973) (v:=primeLogChunkIv47_18)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_18 (by decide +kernel)

theorem chunk_19 : logList primeLogChunk47_19≤5239 :=
  logList_le_weighted_nat (N:=87013) (v:=primeLogChunkIv47_19)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_19 (by decide +kernel)

theorem chunk_20 : logList primeLogChunk47_20≤5244 :=
  logList_le_weighted_nat (N:=91997) (v:=primeLogChunkIv47_20)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_20 (by decide +kernel)

theorem chunk_21 : logList primeLogChunk47_21≤5297 :=
  logList_le_weighted_nat (N:=96857) (v:=primeLogChunkIv47_21)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_21 (by decide +kernel)

theorem chunk_22 : logList primeLogChunk47_22≤5326 :=
  logList_le_weighted_nat (N:=101999) (v:=primeLogChunkIv47_22)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_22 (by decide +kernel)

theorem chunk_23 : logList primeLogChunk47_23≤5172 :=
  logList_le_weighted_nat (N:=106949) (v:=primeLogChunkIv47_23)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_23 (by decide +kernel)

theorem chunk_24 : logList primeLogChunk47_24≤5186 :=
  logList_le_weighted_nat (N:=111997) (v:=primeLogChunkIv47_24)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_24 (by decide +kernel)

theorem chunk_25 : logList primeLogChunk47_25≤5197 :=
  logList_le_weighted_nat (N:=117023) (v:=primeLogChunkIv47_25)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_25 (by decide +kernel)

theorem chunk_26 : logList primeLogChunk47_26≤5215 :=
  logList_le_weighted_nat (N:=121997) (v:=primeLogChunkIv47_26)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_26 (by decide +kernel)

theorem chunk_27 : logList primeLogChunk47_27≤5206 :=
  logList_le_weighted_nat (N:=126989) (v:=primeLogChunkIv47_27)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_27 (by decide +kernel)

theorem chunk_28 : logList primeLogChunk47_28≤5212 :=
  logList_le_weighted_nat (N:=131969) (v:=primeLogChunkIv47_28)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_28 (by decide +kernel)

theorem chunk_29 : logList primeLogChunk47_29≤5242 :=
  logList_le_weighted_nat (N:=136963) (v:=primeLogChunkIv47_29)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_29 (by decide +kernel)

theorem chunk_30 : logList primeLogChunk47_30≤5266 :=
  logList_le_weighted_nat (N:=141991) (v:=primeLogChunkIv47_30)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_30 (by decide +kernel)

theorem chunk_31 : logList primeLogChunk47_31≤5157 :=
  logList_le_weighted_nat (N:=147151) (v:=primeLogChunkIv47_31)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_31 (by decide +kernel)

theorem chunk_32 : logList primeLogChunk47_32≤5166 :=
  logList_le_weighted_nat (N:=151969) (v:=primeLogChunkIv47_32)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_32 (by decide +kernel)

theorem chunk_33 : logList primeLogChunk47_33≤5113 :=
  logList_le_weighted_nat (N:=157037) (v:=primeLogChunkIv47_33)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_33 (by decide +kernel)

theorem chunk_34 : logList primeLogChunk47_34≤5129 :=
  logList_le_weighted_nat (N:=161999) (v:=primeLogChunkIv47_34)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_34 (by decide +kernel)

theorem chunk_35 : logList primeLogChunk47_35≤5027 :=
  logList_le_weighted_nat (N:=167023) (v:=primeLogChunkIv47_35)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_35 (by decide +kernel)

theorem chunk_36 : logList primeLogChunk47_36≤5043 :=
  logList_le_weighted_nat (N:=171947) (v:=primeLogChunkIv47_36)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_36 (by decide +kernel)

theorem chunk_37 : logList primeLogChunk47_37≤5126 :=
  logList_le_weighted_nat (N:=176903) (v:=primeLogChunkIv47_37)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_37 (by decide +kernel)

theorem chunk_38 : logList primeLogChunk47_38≤5154 :=
  logList_le_weighted_nat (N:=181997) (v:=primeLogChunkIv47_38)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_38 (by decide +kernel)

theorem chunk_39 : logList primeLogChunk47_39≤5192 :=
  logList_le_weighted_nat (N:=186871) (v:=primeLogChunkIv47_39)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_39 (by decide +kernel)

theorem chunk_40 : logList primeLogChunk47_40≤5207 :=
  logList_le_weighted_nat (N:=191999) (v:=primeLogChunkIv47_40)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_40 (by decide +kernel)

theorem chunk_41 : logList primeLogChunk47_41≤5139 :=
  logList_le_weighted_nat (N:=197023) (v:=primeLogChunkIv47_41)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_41 (by decide +kernel)

theorem chunk_42 : logList primeLogChunk47_42≤5143 :=
  logList_le_weighted_nat (N:=201997) (v:=primeLogChunkIv47_42)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_42 (by decide +kernel)

theorem chunk_43 : logList primeLogChunk47_43≤5192 :=
  logList_le_weighted_nat (N:=207191) (v:=primeLogChunkIv47_43)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_43 (by decide +kernel)

theorem chunk_44 : logList primeLogChunk47_44≤5204 :=
  logList_le_weighted_nat (N:=211997) (v:=primeLogChunkIv47_44)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_44 (by decide +kernel)

theorem chunk_45 : logList primeLogChunk47_45≤5017 :=
  logList_le_weighted_nat (N:=217169) (v:=primeLogChunkIv47_45)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_45 (by decide +kernel)

theorem chunk_46 : logList primeLogChunk47_46≤5030 :=
  logList_le_weighted_nat (N:=221999) (v:=primeLogChunkIv47_46)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_46 (by decide +kernel)

theorem chunk_47 : logList primeLogChunk47_47≤5183 :=
  logList_le_weighted_nat (N:=227111) (v:=primeLogChunkIv47_47)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_47 (by decide +kernel)

theorem chunk_48 : logList primeLogChunk47_48≤5196 :=
  logList_le_weighted_nat (N:=231967) (v:=primeLogChunkIv47_48)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_48 (by decide +kernel)

theorem chunk_49 : logList primeLogChunk47_49≤5005 :=
  logList_le_weighted_nat (N:=237157) (v:=primeLogChunkIv47_49)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_49 (by decide +kernel)

theorem chunk_50 : logList primeLogChunk47_50≤5015 :=
  logList_le_weighted_nat (N:=241993) (v:=primeLogChunkIv47_50)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_50 (by decide +kernel)

theorem chunk_51 : logList primeLogChunk47_51≤5126 :=
  logList_le_weighted_nat (N:=246979) (v:=primeLogChunkIv47_51)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_51 (by decide +kernel)

theorem chunk_52 : logList primeLogChunk47_52≤5147 :=
  logList_le_weighted_nat (N:=251983) (v:=primeLogChunkIv47_52)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_52 (by decide +kernel)

theorem chunk_53 : logList primeLogChunk47_53≤4975 :=
  logList_le_weighted_nat (N:=256957) (v:=primeLogChunkIv47_53)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_53 (by decide +kernel)

theorem chunk_54 : logList primeLogChunk47_54≤4984 :=
  logList_le_weighted_nat (N:=261983) (v:=primeLogChunkIv47_54)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_54 (by decide +kernel)

theorem chunk_55 : logList primeLogChunk47_55≤5191 :=
  logList_le_weighted_nat (N:=266999) (v:=primeLogChunkIv47_55)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_55 (by decide +kernel)

theorem chunk_56 : logList primeLogChunk47_56≤5211 :=
  logList_le_weighted_nat (N:=271981) (v:=primeLogChunkIv47_56)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_56 (by decide +kernel)

theorem chunk_57 : logList primeLogChunk47_57≤5100 :=
  logList_le_weighted_nat (N:=276977) (v:=primeLogChunkIv47_57)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_57 (by decide +kernel)

theorem chunk_58 : logList primeLogChunk47_58≤5104 :=
  logList_le_weighted_nat (N:=281993) (v:=primeLogChunkIv47_58)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_58 (by decide +kernel)

theorem chunk_59 : logList primeLogChunk47_59≤4987 :=
  logList_le_weighted_nat (N:=287057) (v:=primeLogChunkIv47_59)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_59 (by decide +kernel)

theorem chunk_60 : logList primeLogChunk47_60≤5001 :=
  logList_le_weighted_nat (N:=291997) (v:=primeLogChunkIv47_60)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_60 (by decide +kernel)

theorem chunk_61 : logList primeLogChunk47_61≤3906 :=
  logList_le_weighted_nat (N:=295993) (v:=primeLogChunkIv47_61)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_61 (by decide +kernel)

theorem chunk_62 : logList primeLogChunk47_62≤3923 :=
  logList_le_weighted_nat (N:=300007) (v:=primeLogChunkIv47_62)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_62 (by decide +kernel)

theorem chunk_63 : logList primeLogChunk47_63≤2121 :=
  logList_le_weighted_nat (N:=301999) (v:=primeLogChunkIv47_63)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_63 (by decide +kernel)

theorem chunk_64 : logList primeLogChunk47_64≤5015 :=
  logList_le_weighted_nat (N:=306829) (v:=primeLogChunkIv47_64)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_64 (by decide +kernel)

theorem chunk_65 : logList primeLogChunk47_65≤5041 :=
  logList_le_weighted_nat (N:=311981) (v:=primeLogChunkIv47_65)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_65 (by decide +kernel)

theorem chunk_66 : logList primeLogChunk47_66≤5261 :=
  logList_le_weighted_nat (N:=316991) (v:=primeLogChunkIv47_66)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_66 (by decide +kernel)

theorem chunk_67 : logList primeLogChunk47_67≤5280 :=
  logList_le_weighted_nat (N:=321991) (v:=primeLogChunkIv47_67)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_67 (by decide +kernel)

theorem chunk_68 : logList primeLogChunk47_68≤5142 :=
  logList_le_weighted_nat (N:=327007) (v:=primeLogChunkIv47_68)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_68 (by decide +kernel)

theorem chunk_69 : logList primeLogChunk47_69≤5160 :=
  logList_le_weighted_nat (N:=331999) (v:=primeLogChunkIv47_69)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_69 (by decide +kernel)

theorem chunk_70 : logList primeLogChunk47_70≤5009 :=
  logList_le_weighted_nat (N:=336977) (v:=primeLogChunkIv47_70)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_70 (by decide +kernel)

theorem chunk_71 : logList primeLogChunk47_71≤5028 :=
  logList_le_weighted_nat (N:=341993) (v:=primeLogChunkIv47_71)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_71 (by decide +kernel)

theorem chunk_72 : logList primeLogChunk47_72≤5097 :=
  logList_le_weighted_nat (N:=347003) (v:=primeLogChunkIv47_72)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_72 (by decide +kernel)

theorem chunk_73 : logList primeLogChunk47_73≤5115 :=
  logList_le_weighted_nat (N:=351991) (v:=primeLogChunkIv47_73)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_73 (by decide +kernel)

theorem chunk_74 : logList primeLogChunk47_74≤5005 :=
  logList_le_weighted_nat (N:=356959) (v:=primeLogChunkIv47_74)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_74 (by decide +kernel)

theorem chunk_75 : logList primeLogChunk47_75≤5009 :=
  logList_le_weighted_nat (N:=361993) (v:=primeLogChunkIv47_75)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_75 (by decide +kernel)

theorem chunk_76 : logList primeLogChunk47_76≤4958 :=
  logList_le_weighted_nat (N:=366829) (v:=primeLogChunkIv47_76)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_76 (by decide +kernel)

theorem chunk_77 : logList primeLogChunk47_77≤4968 :=
  logList_le_weighted_nat (N:=371999) (v:=primeLogChunkIv47_77)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_77 (by decide +kernel)

theorem chunk_78 : logList primeLogChunk47_78≤5070 :=
  logList_le_weighted_nat (N:=376847) (v:=primeLogChunkIv47_78)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_78 (by decide +kernel)

theorem chunk_79 : logList primeLogChunk47_79≤5078 :=
  logList_le_weighted_nat (N:=381991) (v:=primeLogChunkIv47_79)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_79 (by decide +kernel)

theorem chunk_80 : logList primeLogChunk47_80≤5068 :=
  logList_le_weighted_nat (N:=386987) (v:=primeLogChunkIv47_80)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_80 (by decide +kernel)

theorem chunk_81 : logList primeLogChunk47_81≤5084 :=
  logList_le_weighted_nat (N:=391999) (v:=primeLogChunkIv47_81)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_81 (by decide +kernel)

theorem chunk_82 : logList primeLogChunk47_82≤5053 :=
  logList_le_weighted_nat (N:=396919) (v:=primeLogChunkIv47_82)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_82 (by decide +kernel)

theorem chunk_83 : logList primeLogChunk47_83≤5058 :=
  logList_le_weighted_nat (N:=401993) (v:=primeLogChunkIv47_83)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_83 (by decide +kernel)

theorem chunk_84 : logList primeLogChunk47_84≤5011 :=
  logList_le_weighted_nat (N:=407203) (v:=primeLogChunkIv47_84)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_84 (by decide +kernel)

theorem chunk_85 : logList primeLogChunk47_85≤5022 :=
  logList_le_weighted_nat (N:=411991) (v:=primeLogChunkIv47_85)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_85 (by decide +kernel)

theorem chunk_86 : logList primeLogChunk47_86≤5042 :=
  logList_le_weighted_nat (N:=417037) (v:=primeLogChunkIv47_86)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_86 (by decide +kernel)

theorem chunk_87 : logList primeLogChunk47_87≤5046 :=
  logList_le_weighted_nat (N:=421997) (v:=primeLogChunkIv47_87)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_87 (by decide +kernel)

theorem chunk_88 : logList primeLogChunk47_88≤5103 :=
  logList_le_weighted_nat (N:=427039) (v:=primeLogChunkIv47_88)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_88 (by decide +kernel)

theorem chunk_89 : logList primeLogChunk47_89≤5117 :=
  logList_le_weighted_nat (N:=431993) (v:=primeLogChunkIv47_89)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_89 (by decide +kernel)

theorem chunk_90 : logList primeLogChunk47_90≤5080 :=
  logList_le_weighted_nat (N:=436741) (v:=primeLogChunkIv47_90)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_90 (by decide +kernel)

theorem chunk_91 : logList primeLogChunk47_91≤5101 :=
  logList_le_weighted_nat (N:=441971) (v:=primeLogChunkIv47_91)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_91 (by decide +kernel)

theorem chunk_92 : logList primeLogChunk47_92≤5146 :=
  logList_le_weighted_nat (N:=446983) (v:=primeLogChunkIv47_92)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_92 (by decide +kernel)

theorem chunk_93 : logList primeLogChunk47_93≤5145 :=
  logList_le_weighted_nat (N:=451987) (v:=primeLogChunkIv47_93)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_93 (by decide +kernel)

theorem chunk_94 : logList primeLogChunk47_94≤4806 :=
  logList_le_weighted_nat (N:=457001) (v:=primeLogChunkIv47_94)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_94 (by decide +kernel)

theorem chunk_95 : logList primeLogChunk47_95≤4812 :=
  logList_le_weighted_nat (N:=461983) (v:=primeLogChunkIv47_95)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_95 (by decide +kernel)

theorem chunk_96 : logList primeLogChunk47_96≤5174 :=
  logList_le_weighted_nat (N:=467171) (v:=primeLogChunkIv47_96)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_96 (by decide +kernel)

theorem chunk_97 : logList primeLogChunk47_97≤5173 :=
  logList_le_weighted_nat (N:=471997) (v:=primeLogChunkIv47_97)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_97 (by decide +kernel)

theorem chunk_98 : logList primeLogChunk47_98≤5097 :=
  logList_le_weighted_nat (N:=476891) (v:=primeLogChunkIv47_98)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_98 (by decide +kernel)

theorem chunk_99 : logList primeLogChunk47_99≤5103 :=
  logList_le_weighted_nat (N:=481997) (v:=primeLogChunkIv47_99)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_99 (by decide +kernel)

theorem chunk_100 : logList primeLogChunk47_100≤5029 :=
  logList_le_weighted_nat (N:=487177) (v:=primeLogChunkIv47_100)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_100 (by decide +kernel)

theorem chunk_101 : logList primeLogChunk47_101≤5028 :=
  logList_le_weighted_nat (N:=491983) (v:=primeLogChunkIv47_101)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_101 (by decide +kernel)

theorem chunk_102 : logList primeLogChunk47_102≤5099 :=
  logList_le_weighted_nat (N:=497011) (v:=primeLogChunkIv47_102)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_102 (by decide +kernel)

theorem chunk_103 : logList primeLogChunk47_103≤5116 :=
  logList_le_weighted_nat (N:=501997) (v:=primeLogChunkIv47_103)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_103 (by decide +kernel)

theorem chunk_104 : logList primeLogChunk47_104≤4999 :=
  logList_le_weighted_nat (N:=506993) (v:=primeLogChunkIv47_104)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_104 (by decide +kernel)

theorem chunk_105 : logList primeLogChunk47_105≤5003 :=
  logList_le_weighted_nat (N:=511997) (v:=primeLogChunkIv47_105)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_105 (by decide +kernel)

theorem chunk_106 : logList primeLogChunk47_106≤5126 :=
  logList_le_weighted_nat (N:=517081) (v:=primeLogChunkIv47_106)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_106 (by decide +kernel)

theorem chunk_107 : logList primeLogChunk47_107≤5129 :=
  logList_le_weighted_nat (N:=521999) (v:=primeLogChunkIv47_107)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_107 (by decide +kernel)

theorem chunk_108 : logList primeLogChunk47_108≤5024 :=
  logList_le_weighted_nat (N:=526871) (v:=primeLogChunkIv47_108)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_108 (by decide +kernel)

theorem chunk_109 : logList primeLogChunk47_109≤5031 :=
  logList_le_weighted_nat (N:=531997) (v:=primeLogChunkIv47_109)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_109 (by decide +kernel)

theorem chunk_110 : logList primeLogChunk47_110≤4978 :=
  logList_le_weighted_nat (N:=536909) (v:=primeLogChunkIv47_110)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_110 (by decide +kernel)

theorem chunk_111 : logList primeLogChunk47_111≤4997 :=
  logList_le_weighted_nat (N:=541999) (v:=primeLogChunkIv47_111)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_111 (by decide +kernel)

theorem chunk_112 : logList primeLogChunk47_112≤5028 :=
  logList_le_weighted_nat (N:=547103) (v:=primeLogChunkIv47_112)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_112 (by decide +kernel)

theorem chunk_113 : logList primeLogChunk47_113≤5027 :=
  logList_le_weighted_nat (N:=551981) (v:=primeLogChunkIv47_113)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_113 (by decide +kernel)

theorem chunk_114 : logList primeLogChunk47_114≤4951 :=
  logList_le_weighted_nat (N:=556939) (v:=primeLogChunkIv47_114)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_114 (by decide +kernel)

theorem chunk_115 : logList primeLogChunk47_115≤4969 :=
  logList_le_weighted_nat (N:=561997) (v:=primeLogChunkIv47_115)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_115 (by decide +kernel)

theorem chunk_116 : logList primeLogChunk47_116≤5052 :=
  logList_le_weighted_nat (N:=567011) (v:=primeLogChunkIv47_116)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_116 (by decide +kernel)

theorem chunk_117 : logList primeLogChunk47_117≤5066 :=
  logList_le_weighted_nat (N:=571973) (v:=primeLogChunkIv47_117)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_117 (by decide +kernel)

theorem chunk_118 : logList primeLogChunk47_118≤5111 :=
  logList_le_weighted_nat (N:=576977) (v:=primeLogChunkIv47_118)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_118 (by decide +kernel)

theorem chunk_119 : logList primeLogChunk47_119≤5113 :=
  logList_le_weighted_nat (N:=581983) (v:=primeLogChunkIv47_119)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_119 (by decide +kernel)

theorem chunk_120 : logList primeLogChunk47_120≤5008 :=
  logList_le_weighted_nat (N:=586909) (v:=primeLogChunkIv47_120)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_120 (by decide +kernel)

theorem chunk_121 : logList primeLogChunk47_121≤5028 :=
  logList_le_weighted_nat (N:=591973) (v:=primeLogChunkIv47_121)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_121 (by decide +kernel)

theorem chunk_122 : logList primeLogChunk47_122≤5081 :=
  logList_le_weighted_nat (N:=596861) (v:=primeLogChunkIv47_122)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_122 (by decide +kernel)

theorem chunk_123 : logList primeLogChunk47_123≤5086 :=
  logList_le_weighted_nat (N:=601981) (v:=primeLogChunkIv47_123)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_123 (by decide +kernel)

theorem chunk_124 : logList primeLogChunk47_124≤5088 :=
  logList_le_weighted_nat (N:=607001) (v:=primeLogChunkIv47_124)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_124 (by decide +kernel)

theorem chunk_125 : logList primeLogChunk47_125≤5091 :=
  logList_le_weighted_nat (N:=611999) (v:=primeLogChunkIv47_125)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_125 (by decide +kernel)

theorem chunk_126 : logList primeLogChunk47_126≤5065 :=
  logList_le_weighted_nat (N:=616877) (v:=primeLogChunkIv47_126)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_126 (by decide +kernel)

theorem chunk_127 : logList primeLogChunk47_127≤5071 :=
  logList_le_weighted_nat (N:=621997) (v:=primeLogChunkIv47_127)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_127 (by decide +kernel)

theorem chunk_128 : logList primeLogChunk47_128≤4910 :=
  logList_le_weighted_nat (N:=626963) (v:=primeLogChunkIv47_128)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_128 (by decide +kernel)

theorem chunk_129 : logList primeLogChunk47_129≤4912 :=
  logList_le_weighted_nat (N:=631993) (v:=primeLogChunkIv47_129)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_129 (by decide +kernel)

theorem chunk_130 : logList primeLogChunk47_130≤4927 :=
  logList_le_weighted_nat (N:=636809) (v:=primeLogChunkIv47_130)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_130 (by decide +kernel)

theorem chunk_131 : logList primeLogChunk47_131≤4946 :=
  logList_le_weighted_nat (N:=641981) (v:=primeLogChunkIv47_131)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_131 (by decide +kernel)

theorem chunk_132 : logList primeLogChunk47_132≤5014 :=
  logList_le_weighted_nat (N:=646991) (v:=primeLogChunkIv47_132)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_132 (by decide +kernel)

theorem chunk_133 : logList primeLogChunk47_133≤5019 :=
  logList_le_weighted_nat (N:=651997) (v:=primeLogChunkIv47_133)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_133 (by decide +kernel)

theorem chunk_134 : logList primeLogChunk47_134≤5062 :=
  logList_le_weighted_nat (N:=656989) (v:=primeLogChunkIv47_134)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_134 (by decide +kernel)

theorem chunk_135 : logList primeLogChunk47_135≤5077 :=
  logList_le_weighted_nat (N:=661993) (v:=primeLogChunkIv47_135)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_135 (by decide +kernel)

theorem chunk_136 : logList primeLogChunk47_136≤5011 :=
  logList_le_weighted_nat (N:=666889) (v:=primeLogChunkIv47_136)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_136 (by decide +kernel)

theorem chunk_137 : logList primeLogChunk47_137≤5028 :=
  logList_le_weighted_nat (N:=671999) (v:=primeLogChunkIv47_137)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_137 (by decide +kernel)

theorem chunk_138 : logList primeLogChunk47_138≤5112 :=
  logList_le_weighted_nat (N:=677029) (v:=primeLogChunkIv47_138)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_138 (by decide +kernel)

theorem chunk_139 : logList primeLogChunk47_139≤5113 :=
  logList_le_weighted_nat (N:=681997) (v:=primeLogChunkIv47_139)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_139 (by decide +kernel)

theorem chunk_140 : logList primeLogChunk47_140≤4994 :=
  logList_le_weighted_nat (N:=687023) (v:=primeLogChunkIv47_140)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_140 (by decide +kernel)

theorem chunk_141 : logList primeLogChunk47_141≤4998 :=
  logList_le_weighted_nat (N:=691997) (v:=primeLogChunkIv47_141)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_141 (by decide +kernel)

theorem chunk_142 : logList primeLogChunk47_142≤4972 :=
  logList_le_weighted_nat (N:=696853) (v:=primeLogChunkIv47_142)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_142 (by decide +kernel)

theorem chunk_143 : logList primeLogChunk47_143≤4989 :=
  logList_le_weighted_nat (N:=701969) (v:=primeLogChunkIv47_143)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_143 (by decide +kernel)

theorem chunk_144 : logList primeLogChunk47_144≤5221 :=
  logList_le_weighted_nat (N:=706943) (v:=primeLogChunkIv47_144)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_144 (by decide +kernel)

theorem chunk_145 : logList primeLogChunk47_145≤5237 :=
  logList_le_weighted_nat (N:=711983) (v:=primeLogChunkIv47_145)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_145 (by decide +kernel)

theorem chunk_146 : logList primeLogChunk47_146≤4914 :=
  logList_le_weighted_nat (N:=716981) (v:=primeLogChunkIv47_146)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_146 (by decide +kernel)

theorem chunk_147 : logList primeLogChunk47_147≤4916 :=
  logList_le_weighted_nat (N:=721997) (v:=primeLogChunkIv47_147)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_147 (by decide +kernel)

theorem chunk_148 : logList primeLogChunk47_148≤5095 :=
  logList_le_weighted_nat (N:=726941) (v:=primeLogChunkIv47_148)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_148 (by decide +kernel)

theorem chunk_149 : logList primeLogChunk47_149≤5098 :=
  logList_le_weighted_nat (N:=731999) (v:=primeLogChunkIv47_149)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_149 (by decide +kernel)

theorem chunk_150 : logList primeLogChunk47_150≤5019 :=
  logList_le_weighted_nat (N:=737017) (v:=primeLogChunkIv47_150)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_150 (by decide +kernel)

theorem chunk_151 : logList primeLogChunk47_151≤5021 :=
  logList_le_weighted_nat (N:=741991) (v:=primeLogChunkIv47_151)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_151 (by decide +kernel)

theorem chunk_152 : logList primeLogChunk47_152≤4889 :=
  logList_le_weighted_nat (N:=747223) (v:=primeLogChunkIv47_152)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_152 (by decide +kernel)

theorem chunk_153 : logList primeLogChunk47_153≤4901 :=
  logList_le_weighted_nat (N:=751997) (v:=primeLogChunkIv47_153)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_153 (by decide +kernel)

theorem chunk_154 : logList primeLogChunk47_154≤5071 :=
  logList_le_weighted_nat (N:=757171) (v:=primeLogChunkIv47_154)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_154 (by decide +kernel)

theorem chunk_155 : logList primeLogChunk47_155≤5069 :=
  logList_le_weighted_nat (N:=761993) (v:=primeLogChunkIv47_155)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_155 (by decide +kernel)

theorem chunk_156 : logList primeLogChunk47_156≤5113 :=
  logList_le_weighted_nat (N:=766939) (v:=primeLogChunkIv47_156)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_156 (by decide +kernel)

theorem chunk_157 : logList primeLogChunk47_157≤5116 :=
  logList_le_weighted_nat (N:=771997) (v:=primeLogChunkIv47_157)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_157 (by decide +kernel)

theorem chunk_158 : logList primeLogChunk47_158≤5010 :=
  logList_le_weighted_nat (N:=777151) (v:=primeLogChunkIv47_158)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_158 (by decide +kernel)

theorem chunk_159 : logList primeLogChunk47_159≤5024 :=
  logList_le_weighted_nat (N:=781999) (v:=primeLogChunkIv47_159)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_159 (by decide +kernel)

theorem chunk_160 : logList primeLogChunk47_160≤5014 :=
  logList_le_weighted_nat (N:=787043) (v:=primeLogChunkIv47_160)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_160 (by decide +kernel)

theorem chunk_161 : logList primeLogChunk47_161≤5029 :=
  logList_le_weighted_nat (N:=791993) (v:=primeLogChunkIv47_161)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_161 (by decide +kernel)

theorem chunk_162 : logList primeLogChunk47_162≤5099 :=
  logList_le_weighted_nat (N:=796877) (v:=primeLogChunkIv47_162)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_162 (by decide +kernel)

theorem chunk_163 : logList primeLogChunk47_163≤5116 :=
  logList_le_weighted_nat (N:=801989) (v:=primeLogChunkIv47_163)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_163 (by decide +kernel)

theorem chunk_164 : logList primeLogChunk47_164≤4995 :=
  logList_le_weighted_nat (N:=807011) (v:=primeLogChunkIv47_164)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_164 (by decide +kernel)

theorem chunk_165 : logList primeLogChunk47_165≤5010 :=
  logList_le_weighted_nat (N:=811997) (v:=primeLogChunkIv47_165)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_165 (by decide +kernel)

theorem chunk_166 : logList primeLogChunk47_166≤4999 :=
  logList_le_weighted_nat (N:=817027) (v:=primeLogChunkIv47_166)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_166 (by decide +kernel)

theorem chunk_167 : logList primeLogChunk47_167≤5001 :=
  logList_le_weighted_nat (N:=821999) (v:=primeLogChunkIv47_167)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_167 (by decide +kernel)

theorem chunk_168 : logList primeLogChunk47_168≤5153 :=
  logList_le_weighted_nat (N:=826799) (v:=primeLogChunkIv47_168)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_168 (by decide +kernel)

theorem chunk_169 : logList primeLogChunk47_169≤5170 :=
  logList_le_weighted_nat (N:=831983) (v:=primeLogChunkIv47_169)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_169 (by decide +kernel)

theorem chunk_170 : logList primeLogChunk47_170≤4883 :=
  logList_le_weighted_nat (N:=836881) (v:=primeLogChunkIv47_170)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_170 (by decide +kernel)

theorem chunk_171 : logList primeLogChunk47_171≤4899 :=
  logList_le_weighted_nat (N:=841987) (v:=primeLogChunkIv47_171)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_171 (by decide +kernel)

theorem chunk_172 : logList primeLogChunk47_172≤5039 :=
  logList_le_weighted_nat (N:=846983) (v:=primeLogChunkIv47_172)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_172 (by decide +kernel)

theorem chunk_173 : logList primeLogChunk47_173≤5054 :=
  logList_le_weighted_nat (N:=851971) (v:=primeLogChunkIv47_173)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_173 (by decide +kernel)

theorem chunk_174 : logList primeLogChunk47_174≤5001 :=
  logList_le_weighted_nat (N:=857011) (v:=primeLogChunkIv47_174)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_174 (by decide +kernel)

theorem chunk_175 : logList primeLogChunk47_175≤5017 :=
  logList_le_weighted_nat (N:=861997) (v:=primeLogChunkIv47_175)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_175 (by decide +kernel)

theorem chunk_176 : logList primeLogChunk47_176≤5074 :=
  logList_le_weighted_nat (N:=866953) (v:=primeLogChunkIv47_176)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_176 (by decide +kernel)

theorem chunk_177 : logList primeLogChunk47_177≤5091 :=
  logList_le_weighted_nat (N:=871993) (v:=primeLogChunkIv47_177)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_177 (by decide +kernel)

theorem chunk_178 : logList primeLogChunk47_178≤5091 :=
  logList_le_weighted_nat (N:=876947) (v:=primeLogChunkIv47_178)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_178 (by decide +kernel)

theorem chunk_179 : logList primeLogChunk47_179≤5093 :=
  logList_le_weighted_nat (N:=881987) (v:=primeLogChunkIv47_179)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_179 (by decide +kernel)

theorem chunk_180 : logList primeLogChunk47_180≤5026 :=
  logList_le_weighted_nat (N:=886987) (v:=primeLogChunkIv47_180)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_180 (by decide +kernel)

theorem chunk_181 : logList primeLogChunk47_181≤5042 :=
  logList_le_weighted_nat (N:=891997) (v:=primeLogChunkIv47_181)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_181 (by decide +kernel)

theorem chunk_182 : logList primeLogChunk47_182≤4948 :=
  logList_le_weighted_nat (N:=896983) (v:=primeLogChunkIv47_182)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_182 (by decide +kernel)

theorem chunk_183 : logList primeLogChunk47_183≤4950 :=
  logList_le_weighted_nat (N:=901997) (v:=primeLogChunkIv47_183)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_183 (by decide +kernel)

theorem chunk_184 : logList primeLogChunk47_184≤5158 :=
  logList_le_weighted_nat (N:=907141) (v:=primeLogChunkIv47_184)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_184 (by decide +kernel)

theorem chunk_185 : logList primeLogChunk47_185≤5160 :=
  logList_le_weighted_nat (N:=911969) (v:=primeLogChunkIv47_185)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_185 (by decide +kernel)

theorem chunk_186 : logList primeLogChunk47_186≤4886 :=
  logList_le_weighted_nat (N:=917153) (v:=primeLogChunkIv47_186)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_186 (by decide +kernel)

theorem chunk_187 : logList primeLogChunk47_187≤4901 :=
  logList_le_weighted_nat (N:=921989) (v:=primeLogChunkIv47_187)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_187 (by decide +kernel)

theorem chunk_188 : logList primeLogChunk47_188≤5068 :=
  logList_le_weighted_nat (N:=926767) (v:=primeLogChunkIv47_188)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_188 (by decide +kernel)

theorem chunk_189 : logList primeLogChunk47_189≤5072 :=
  logList_le_weighted_nat (N:=931999) (v:=primeLogChunkIv47_189)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_189 (by decide +kernel)

theorem chunk_190 : logList primeLogChunk47_190≤5031 :=
  logList_le_weighted_nat (N:=936967) (v:=primeLogChunkIv47_190)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_190 (by decide +kernel)

theorem chunk_191 : logList primeLogChunk47_191≤5033 :=
  logList_le_weighted_nat (N:=941999) (v:=primeLogChunkIv47_191)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_191 (by decide +kernel)

theorem chunk_192 : logList primeLogChunk47_192≤4925 :=
  logList_le_weighted_nat (N:=946969) (v:=primeLogChunkIv47_192)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_192 (by decide +kernel)

theorem chunk_193 : logList primeLogChunk47_193≤4940 :=
  logList_le_weighted_nat (N:=951997) (v:=primeLogChunkIv47_193)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_193 (by decide +kernel)

theorem chunk_194 : logList primeLogChunk47_194≤4984 :=
  logList_le_weighted_nat (N:=957109) (v:=primeLogChunkIv47_194)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_194 (by decide +kernel)

theorem chunk_195 : logList primeLogChunk47_195≤4997 :=
  logList_le_weighted_nat (N:=961993) (v:=primeLogChunkIv47_195)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_195 (by decide +kernel)

theorem chunk_196 : logList primeLogChunk47_196≤5056 :=
  logList_le_weighted_nat (N:=967049) (v:=primeLogChunkIv47_196)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_196 (by decide +kernel)

theorem chunk_197 : logList primeLogChunk47_197≤5057 :=
  logList_le_weighted_nat (N:=971989) (v:=primeLogChunkIv47_197)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_197 (by decide +kernel)

theorem chunk_198 : logList primeLogChunk47_198≤4879 :=
  logList_le_weighted_nat (N:=976883) (v:=primeLogChunkIv47_198)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_198 (by decide +kernel)

theorem chunk_199 : logList primeLogChunk47_199≤4895 :=
  logList_le_weighted_nat (N:=981983) (v:=primeLogChunkIv47_199)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_199 (by decide +kernel)

theorem chunk_200 : logList primeLogChunk47_200≤4979 :=
  logList_le_weighted_nat (N:=986963) (v:=primeLogChunkIv47_200)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_200 (by decide +kernel)

theorem chunk_201 : logList primeLogChunk47_201≤4981 :=
  logList_le_weighted_nat (N:=991999) (v:=primeLogChunkIv47_201)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_201 (by decide +kernel)

theorem chunk_202 : logList primeLogChunk47_202≤5011 :=
  logList_le_weighted_nat (N:=997099) (v:=primeLogChunkIv47_202)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_202 (by decide +kernel)

theorem chunk_203 : logList primeLogChunk47_203≤5026 :=
  logList_le_weighted_nat (N:=1001989) (v:=primeLogChunkIv47_203)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_203 (by decide +kernel)

theorem chunk_204 : logList primeLogChunk47_204≤5112 :=
  logList_le_weighted_nat (N:=1006969) (v:=primeLogChunkIv47_204)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_204 (by decide +kernel)

theorem chunk_205 : logList primeLogChunk47_205≤5128 :=
  logList_le_weighted_nat (N:=1011979) (v:=primeLogChunkIv47_205)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_205 (by decide +kernel)

theorem chunk_206 : logList primeLogChunk47_206≤5116 :=
  logList_le_weighted_nat (N:=1017007) (v:=primeLogChunkIv47_206)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_206 (by decide +kernel)

theorem chunk_207 : logList primeLogChunk47_207≤5116 :=
  logList_le_weighted_nat (N:=1021973) (v:=primeLogChunkIv47_207)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_207 (by decide +kernel)

theorem chunk_208 : logList primeLogChunk47_208≤4951 :=
  logList_le_weighted_nat (N:=1026911) (v:=primeLogChunkIv47_208)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_208 (by decide +kernel)

theorem chunk_209 : logList primeLogChunk47_209≤4954 :=
  logList_le_weighted_nat (N:=1031999) (v:=primeLogChunkIv47_209)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_209 (by decide +kernel)

theorem chunk_210 : logList primeLogChunk47_210≤4996 :=
  logList_le_weighted_nat (N:=1036873) (v:=primeLogChunkIv47_210)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_210 (by decide +kernel)

theorem chunk_211 : logList primeLogChunk47_211≤5012 :=
  logList_le_weighted_nat (N:=1041991) (v:=primeLogChunkIv47_211)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_211 (by decide +kernel)

theorem chunk_212 : logList primeLogChunk47_212≤4972 :=
  logList_le_weighted_nat (N:=1046999) (v:=primeLogChunkIv47_212)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_212 (by decide +kernel)

theorem chunk_213 : logList primeLogChunk47_213≤4988 :=
  logList_le_weighted_nat (N:=1051991) (v:=primeLogChunkIv47_213)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_213 (by decide +kernel)

theorem chunk_214 : logList primeLogChunk47_214≤4905 :=
  logList_le_weighted_nat (N:=1057013) (v:=primeLogChunkIv47_214)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_214 (by decide +kernel)

theorem chunk_215 : logList primeLogChunk47_215≤4921 :=
  logList_le_weighted_nat (N:=1061993) (v:=primeLogChunkIv47_215)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_215 (by decide +kernel)

theorem chunk_216 : logList primeLogChunk47_216≤5034 :=
  logList_le_weighted_nat (N:=1067137) (v:=primeLogChunkIv47_216)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_216 (by decide +kernel)

theorem chunk_217 : logList primeLogChunk47_217≤5049 :=
  logList_le_weighted_nat (N:=1071991) (v:=primeLogChunkIv47_217)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_217 (by decide +kernel)

theorem chunk_218 : logList primeLogChunk47_218≤5064 :=
  logList_le_weighted_nat (N:=1077023) (v:=primeLogChunkIv47_218)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_218 (by decide +kernel)

theorem chunk_219 : logList primeLogChunk47_219≤5066 :=
  logList_le_weighted_nat (N:=1081981) (v:=primeLogChunkIv47_219)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_219 (by decide +kernel)

theorem chunk_220 : logList primeLogChunk47_220≤4929 :=
  logList_le_weighted_nat (N:=1086991) (v:=primeLogChunkIv47_220)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_220 (by decide +kernel)

theorem chunk_221 : logList primeLogChunk47_221≤4930 :=
  logList_le_weighted_nat (N:=1091983) (v:=primeLogChunkIv47_221)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_221 (by decide +kernel)

theorem chunk_222 : logList primeLogChunk47_222≤5085 :=
  logList_le_weighted_nat (N:=1096831) (v:=primeLogChunkIv47_222)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_222 (by decide +kernel)

theorem chunk_223 : logList primeLogChunk47_223≤5101 :=
  logList_le_weighted_nat (N:=1101967) (v:=primeLogChunkIv47_223)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_223 (by decide +kernel)

theorem chunk_224 : logList primeLogChunk47_224≤5186 :=
  logList_le_weighted_nat (N:=1106957) (v:=primeLogChunkIv47_224)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_224 (by decide +kernel)

theorem chunk_225 : logList primeLogChunk47_225≤5188 :=
  logList_le_weighted_nat (N:=1111991) (v:=primeLogChunkIv47_225)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_225 (by decide +kernel)

theorem chunk_226 : logList primeLogChunk47_226≤4980 :=
  logList_le_weighted_nat (N:=1116977) (v:=primeLogChunkIv47_226)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_226 (by decide +kernel)

theorem chunk_227 : logList primeLogChunk47_227≤4996 :=
  logList_le_weighted_nat (N:=1121993) (v:=primeLogChunkIv47_227)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_227 (by decide +kernel)

theorem chunk_228 : logList primeLogChunk47_228≤5039 :=
  logList_le_weighted_nat (N:=1127183) (v:=primeLogChunkIv47_228)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_228 (by decide +kernel)

theorem chunk_229 : logList primeLogChunk47_229≤5039 :=
  logList_le_weighted_nat (N:=1131997) (v:=primeLogChunkIv47_229)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_229 (by decide +kernel)

theorem chunk_230 : logList primeLogChunk47_230≤4957 :=
  logList_le_weighted_nat (N:=1136843) (v:=primeLogChunkIv47_230)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_230 (by decide +kernel)

theorem chunk_231 : logList primeLogChunk47_231≤4973 :=
  logList_le_weighted_nat (N:=1141999) (v:=primeLogChunkIv47_231)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_231 (by decide +kernel)

theorem chunk_232 : logList primeLogChunk47_232≤4989 :=
  logList_le_weighted_nat (N:=1147099) (v:=primeLogChunkIv47_232)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_232 (by decide +kernel)

theorem chunk_233 : logList primeLogChunk47_233≤4989 :=
  logList_le_weighted_nat (N:=1151999) (v:=primeLogChunkIv47_233)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_233 (by decide +kernel)

theorem chunk_234 : logList primeLogChunk47_234≤5089 :=
  logList_le_weighted_nat (N:=1157069) (v:=primeLogChunkIv47_234)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_234 (by decide +kernel)

theorem chunk_235 : logList primeLogChunk47_235≤5091 :=
  logList_le_weighted_nat (N:=1161997) (v:=primeLogChunkIv47_235)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_235 (by decide +kernel)

theorem chunk_236 : logList primeLogChunk47_236≤5120 :=
  logList_le_weighted_nat (N:=1166849) (v:=primeLogChunkIv47_236)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_236 (by decide +kernel)

theorem chunk_237 : logList primeLogChunk47_237≤5123 :=
  logList_le_weighted_nat (N:=1171999) (v:=primeLogChunkIv47_237)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_237 (by decide +kernel)

theorem chunk_238 : logList primeLogChunk47_238≤5138 :=
  logList_le_weighted_nat (N:=1177159) (v:=primeLogChunkIv47_238)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_238 (by decide +kernel)

theorem chunk_239 : logList primeLogChunk47_239≤5138 :=
  logList_le_weighted_nat (N:=1181987) (v:=primeLogChunkIv47_239)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_239 (by decide +kernel)

theorem chunk_240 : logList primeLogChunk47_240≤5085 :=
  logList_le_weighted_nat (N:=1187051) (v:=primeLogChunkIv47_240)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_240 (by decide +kernel)

theorem chunk_241 : logList primeLogChunk47_241≤5100 :=
  logList_le_weighted_nat (N:=1191991) (v:=primeLogChunkIv47_241)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_241 (by decide +kernel)

theorem chunk_242 : logList primeLogChunk47_242≤4933 :=
  logList_le_weighted_nat (N:=1196939) (v:=primeLogChunkIv47_242)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_242 (by decide +kernel)

theorem chunk_243 : logList primeLogChunk47_243≤4949 :=
  logList_le_weighted_nat (N:=1201999) (v:=primeLogChunkIv47_243)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_243 (by decide +kernel)

theorem chunk_244 : logList primeLogChunk47_244≤4880 :=
  logList_le_weighted_nat (N:=1207039) (v:=primeLogChunkIv47_244)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_244 (by decide +kernel)

theorem chunk_245 : logList primeLogChunk47_245≤4894 :=
  logList_le_weighted_nat (N:=1211999) (v:=primeLogChunkIv47_245)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_245 (by decide +kernel)

theorem chunk_246 : logList primeLogChunk47_246≤5065 :=
  logList_le_weighted_nat (N:=1216937) (v:=primeLogChunkIv47_246)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_246 (by decide +kernel)

theorem chunk_247 : logList primeLogChunk47_247≤5067 :=
  logList_le_weighted_nat (N:=1221971) (v:=primeLogChunkIv47_247)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_247 (by decide +kernel)

theorem chunk_248 : logList primeLogChunk47_248≤5039 :=
  logList_le_weighted_nat (N:=1226977) (v:=primeLogChunkIv47_248)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_248 (by decide +kernel)

theorem chunk_249 : logList primeLogChunk47_249≤5040 :=
  logList_le_weighted_nat (N:=1231999) (v:=primeLogChunkIv47_249)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_249 (by decide +kernel)

theorem chunk_250 : logList primeLogChunk47_250≤4817 :=
  logList_le_weighted_nat (N:=1237231) (v:=primeLogChunkIv47_250)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_250 (by decide +kernel)

theorem chunk_251 : logList primeLogChunk47_251≤4831 :=
  logList_le_weighted_nat (N:=1241987) (v:=primeLogChunkIv47_251)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_251 (by decide +kernel)

theorem chunk_252 : logList primeLogChunk47_252≤5045 :=
  logList_le_weighted_nat (N:=1246997) (v:=primeLogChunkIv47_252)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_252 (by decide +kernel)

theorem chunk_253 : logList primeLogChunk47_253≤5061 :=
  logList_le_weighted_nat (N:=1251983) (v:=primeLogChunkIv47_253)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_253 (by decide +kernel)

theorem chunk_254 : logList primeLogChunk47_254≤5062 :=
  logList_le_weighted_nat (N:=1257041) (v:=primeLogChunkIv47_254)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_254 (by decide +kernel)

theorem chunk_255 : logList primeLogChunk47_255≤5063 :=
  logList_le_weighted_nat (N:=1261973) (v:=primeLogChunkIv47_255)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_255 (by decide +kernel)

theorem chunk_256 : logList primeLogChunk47_256≤5148 :=
  logList_le_weighted_nat (N:=1266899) (v:=primeLogChunkIv47_256)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_256 (by decide +kernel)

theorem chunk_257 : logList primeLogChunk47_257≤5165 :=
  logList_le_weighted_nat (N:=1271999) (v:=primeLogChunkIv47_257)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_257 (by decide +kernel)

theorem chunk_258 : logList primeLogChunk47_258≤4898 :=
  logList_le_weighted_nat (N:=1277021) (v:=primeLogChunkIv47_258)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_258 (by decide +kernel)

theorem chunk_259 : logList primeLogChunk47_259≤4913 :=
  logList_le_weighted_nat (N:=1281983) (v:=primeLogChunkIv47_259)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_259 (by decide +kernel)

theorem chunk_260 : logList primeLogChunk47_260≤5041 :=
  logList_le_weighted_nat (N:=1286941) (v:=primeLogChunkIv47_260)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_260 (by decide +kernel)

theorem chunk_261 : logList primeLogChunk47_261≤5058 :=
  logList_le_weighted_nat (N:=1291999) (v:=primeLogChunkIv47_261)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_261 (by decide +kernel)

theorem chunk_262 : logList primeLogChunk47_262≤4974 :=
  logList_le_weighted_nat (N:=1297019) (v:=primeLogChunkIv47_262)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_262 (by decide +kernel)

theorem chunk_263 : logList primeLogChunk47_263≤4974 :=
  logList_le_weighted_nat (N:=1301959) (v:=primeLogChunkIv47_263)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_263 (by decide +kernel)

theorem chunk_264 : logList primeLogChunk47_264≤5033 :=
  logList_le_weighted_nat (N:=1307051) (v:=primeLogChunkIv47_264)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_264 (by decide +kernel)

theorem chunk_265 : logList primeLogChunk47_265≤5034 :=
  logList_le_weighted_nat (N:=1311991) (v:=primeLogChunkIv47_265)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_265 (by decide +kernel)

theorem chunk_266 : logList primeLogChunk47_266≤4950 :=
  logList_le_weighted_nat (N:=1317091) (v:=primeLogChunkIv47_266)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_266 (by decide +kernel)

theorem chunk_267 : logList primeLogChunk47_267≤4951 :=
  logList_le_weighted_nat (N:=1321997) (v:=primeLogChunkIv47_267)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_267 (by decide +kernel)

theorem chunk_268 : logList primeLogChunk47_268≤5009 :=
  logList_le_weighted_nat (N:=1326821) (v:=primeLogChunkIv47_268)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_268 (by decide +kernel)

theorem chunk_269 : logList primeLogChunk47_269≤5025 :=
  logList_le_weighted_nat (N:=1331989) (v:=primeLogChunkIv47_269)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_269 (by decide +kernel)

theorem chunk_270 : logList primeLogChunk47_270≤5012 :=
  logList_le_weighted_nat (N:=1337023) (v:=primeLogChunkIv47_270)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_270 (by decide +kernel)

theorem chunk_271 : logList primeLogChunk47_271≤5027 :=
  logList_le_weighted_nat (N:=1341983) (v:=primeLogChunkIv47_271)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_271 (by decide +kernel)

theorem chunk_272 : logList primeLogChunk47_272≤4958 :=
  logList_le_weighted_nat (N:=1346977) (v:=primeLogChunkIv47_272)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_272 (by decide +kernel)

theorem chunk_273 : logList primeLogChunk47_273≤4959 :=
  logList_le_weighted_nat (N:=1351997) (v:=primeLogChunkIv47_273)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_273 (by decide +kernel)

theorem chunk_274 : logList primeLogChunk47_274≤5002 :=
  logList_le_weighted_nat (N:=1356877) (v:=primeLogChunkIv47_274)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_274 (by decide +kernel)

theorem chunk_275 : logList primeLogChunk47_275≤5004 :=
  logList_le_weighted_nat (N:=1361999) (v:=primeLogChunkIv47_275)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_275 (by decide +kernel)

theorem chunk_276 : logList primeLogChunk47_276≤5005 :=
  logList_le_weighted_nat (N:=1366991) (v:=primeLogChunkIv47_276)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_276 (by decide +kernel)

theorem chunk_277 : logList primeLogChunk47_277≤5007 :=
  logList_le_weighted_nat (N:=1371991) (v:=primeLogChunkIv47_277)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_277 (by decide +kernel)

theorem chunk_278 : logList primeLogChunk47_278≤5164 :=
  logList_le_weighted_nat (N:=1377157) (v:=primeLogChunkIv47_278)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_278 (by decide +kernel)

theorem chunk_279 : logList primeLogChunk47_279≤5179 :=
  logList_le_weighted_nat (N:=1381999) (v:=primeLogChunkIv47_279)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_279 (by decide +kernel)

theorem chunk_280 : logList primeLogChunk47_280≤4896 :=
  logList_le_weighted_nat (N:=1387021) (v:=primeLogChunkIv47_280)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_280 (by decide +kernel)

theorem chunk_281 : logList primeLogChunk47_281≤4898 :=
  logList_le_weighted_nat (N:=1391989) (v:=primeLogChunkIv47_281)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_281 (by decide +kernel)

theorem chunk_282 : logList primeLogChunk47_282≤5182 :=
  logList_le_weighted_nat (N:=1397023) (v:=primeLogChunkIv47_282)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_282 (by decide +kernel)

theorem chunk_283 : logList primeLogChunk47_283≤5185 :=
  logList_le_weighted_nat (N:=1401989) (v:=primeLogChunkIv47_283)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_283 (by decide +kernel)

theorem chunk_284 : logList primeLogChunk47_284≤4902 :=
  logList_le_weighted_nat (N:=1407113) (v:=primeLogChunkIv47_284)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_284 (by decide +kernel)

theorem chunk_285 : logList primeLogChunk47_285≤4917 :=
  logList_le_weighted_nat (N:=1411997) (v:=primeLogChunkIv47_285)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_285 (by decide +kernel)

theorem chunk_286 : logList primeLogChunk47_286≤4819 :=
  logList_le_weighted_nat (N:=1417057) (v:=primeLogChunkIv47_286)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_286 (by decide +kernel)

theorem chunk_287 : logList primeLogChunk47_287≤4834 :=
  logList_le_weighted_nat (N:=1421989) (v:=primeLogChunkIv47_287)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_287 (by decide +kernel)

theorem chunk_288 : logList primeLogChunk47_288≤5133 :=
  logList_le_weighted_nat (N:=1426913) (v:=primeLogChunkIv47_288)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_288 (by decide +kernel)

theorem chunk_289 : logList primeLogChunk47_289≤5135 :=
  logList_le_weighted_nat (N:=1431977) (v:=primeLogChunkIv47_289)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_289 (by decide +kernel)

theorem chunk_290 : logList primeLogChunk47_290≤5107 :=
  logList_le_weighted_nat (N:=1436923) (v:=primeLogChunkIv47_290)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_290 (by decide +kernel)

theorem chunk_291 : logList primeLogChunk47_291≤5123 :=
  logList_le_weighted_nat (N:=1441981) (v:=primeLogChunkIv47_291)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_291 (by decide +kernel)

theorem chunk_292 : logList primeLogChunk47_292≤4982 :=
  logList_le_weighted_nat (N:=1447001) (v:=primeLogChunkIv47_292)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_292 (by decide +kernel)

theorem chunk_293 : logList primeLogChunk47_293≤4997 :=
  logList_le_weighted_nat (N:=1451969) (v:=primeLogChunkIv47_293)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_293 (by decide +kernel)

theorem chunk_294 : logList primeLogChunk47_294≤5084 :=
  logList_le_weighted_nat (N:=1456919) (v:=primeLogChunkIv47_294)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_294 (by decide +kernel)

theorem chunk_295 : logList primeLogChunk47_295≤5085 :=
  logList_le_weighted_nat (N:=1461989) (v:=primeLogChunkIv47_295)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_295 (by decide +kernel)

theorem chunk_296 : logList primeLogChunk47_296≤4957 :=
  logList_le_weighted_nat (N:=1466783) (v:=primeLogChunkIv47_296)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_296 (by decide +kernel)

theorem chunk_297 : logList primeLogChunk47_297≤4959 :=
  logList_le_weighted_nat (N:=1471937) (v:=primeLogChunkIv47_297)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_297 (by decide +kernel)

theorem chunk_298 : logList primeLogChunk47_298≤5075 :=
  logList_le_weighted_nat (N:=1477097) (v:=primeLogChunkIv47_298)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_298 (by decide +kernel)

theorem chunk_299 : logList primeLogChunk47_299≤5075 :=
  logList_le_weighted_nat (N:=1481999) (v:=primeLogChunkIv47_299)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_299 (by decide +kernel)

theorem chunk_300 : logList primeLogChunk47_300≤5077 :=
  logList_le_weighted_nat (N:=1487081) (v:=primeLogChunkIv47_300)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_300 (by decide +kernel)

theorem chunk_301 : logList primeLogChunk47_301≤5091 :=
  logList_le_weighted_nat (N:=1491991) (v:=primeLogChunkIv47_301)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_301 (by decide +kernel)

theorem chunk_302 : logList primeLogChunk47_302≤5007 :=
  logList_le_weighted_nat (N:=1496827) (v:=primeLogChunkIv47_302)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_302 (by decide +kernel)

theorem chunk_303 : logList primeLogChunk47_303≤5023 :=
  logList_le_weighted_nat (N:=1501999) (v:=primeLogChunkIv47_303)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_303 (by decide +kernel)

theorem chunk_304 : logList primeLogChunk47_304≤5180 :=
  logList_le_weighted_nat (N:=1506877) (v:=primeLogChunkIv47_304)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_304 (by decide +kernel)

theorem chunk_305 : logList primeLogChunk47_305≤5196 :=
  logList_le_weighted_nat (N:=1511999) (v:=primeLogChunkIv47_305)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_305 (by decide +kernel)

theorem chunk_306 : logList primeLogChunk47_306≤4912 :=
  logList_le_weighted_nat (N:=1516967) (v:=primeLogChunkIv47_306)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_306 (by decide +kernel)

theorem chunk_307 : logList primeLogChunk47_307≤4913 :=
  logList_le_weighted_nat (N:=1521991) (v:=primeLogChunkIv47_307)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_307 (by decide +kernel)

theorem chunk_308 : logList primeLogChunk47_308≤4871 :=
  logList_le_weighted_nat (N:=1526929) (v:=primeLogChunkIv47_308)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_308 (by decide +kernel)

theorem chunk_309 : logList primeLogChunk47_309≤4873 :=
  logList_le_weighted_nat (N:=1531997) (v:=primeLogChunkIv47_309)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_309 (by decide +kernel)

theorem chunk_310 : logList primeLogChunk47_310≤5030 :=
  logList_le_weighted_nat (N:=1537007) (v:=primeLogChunkIv47_310)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_310 (by decide +kernel)

theorem chunk_311 : logList primeLogChunk47_311≤5032 :=
  logList_le_weighted_nat (N:=1541999) (v:=primeLogChunkIv47_311)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_311 (by decide +kernel)

theorem chunk_312 : logList primeLogChunk47_312≤4961 :=
  logList_le_weighted_nat (N:=1547131) (v:=primeLogChunkIv47_312)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_312 (by decide +kernel)

theorem chunk_313 : logList primeLogChunk47_313≤4962 :=
  logList_le_weighted_nat (N:=1551997) (v:=primeLogChunkIv47_313)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_313 (by decide +kernel)

theorem chunk_314 : logList primeLogChunk47_314≤5020 :=
  logList_le_weighted_nat (N:=1556909) (v:=primeLogChunkIv47_314)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_314 (by decide +kernel)

theorem chunk_315 : logList primeLogChunk47_315≤5036 :=
  logList_le_weighted_nat (N:=1561919) (v:=primeLogChunkIv47_315)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_315 (by decide +kernel)

theorem chunk_316 : logList primeLogChunk47_316≤4994 :=
  logList_le_weighted_nat (N:=1566923) (v:=primeLogChunkIv47_316)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_316 (by decide +kernel)

theorem chunk_317 : logList primeLogChunk47_317≤4995 :=
  logList_le_weighted_nat (N:=1571989) (v:=primeLogChunkIv47_317)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_317 (by decide +kernel)

theorem chunk_318 : logList primeLogChunk47_318≤4953 :=
  logList_le_weighted_nat (N:=1576907) (v:=primeLogChunkIv47_318)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_318 (by decide +kernel)

theorem chunk_319 : logList primeLogChunk47_319≤4954 :=
  logList_le_weighted_nat (N:=1581949) (v:=primeLogChunkIv47_319)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_319 (by decide +kernel)

theorem chunk_320 : logList primeLogChunk47_320≤4884 :=
  logList_le_weighted_nat (N:=1586971) (v:=primeLogChunkIv47_320)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_320 (by decide +kernel)

theorem chunk_321 : logList primeLogChunk47_321≤4885 :=
  logList_le_weighted_nat (N:=1591981) (v:=primeLogChunkIv47_321)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_321 (by decide +kernel)

theorem chunk_322 : logList primeLogChunk47_322≤5001 :=
  logList_le_weighted_nat (N:=1597067) (v:=primeLogChunkIv47_322)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_322 (by decide +kernel)

theorem chunk_323 : logList primeLogChunk47_323≤5016 :=
  logList_le_weighted_nat (N:=1601969) (v:=primeLogChunkIv47_323)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_323 (by decide +kernel)

theorem chunk_324 : logList primeLogChunk47_324≤5117 :=
  logList_le_weighted_nat (N:=1606837) (v:=primeLogChunkIv47_324)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_324 (by decide +kernel)

theorem chunk_325 : logList primeLogChunk47_325≤5133 :=
  logList_le_weighted_nat (N:=1611971) (v:=primeLogChunkIv47_325)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_325 (by decide +kernel)

theorem chunk_326 : logList primeLogChunk47_326≤4947 :=
  logList_le_weighted_nat (N:=1617079) (v:=primeLogChunkIv47_326)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_326 (by decide +kernel)

theorem chunk_327 : logList primeLogChunk47_327≤4948 :=
  logList_le_weighted_nat (N:=1621993) (v:=primeLogChunkIv47_327)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_327 (by decide +kernel)

theorem chunk_328 : logList primeLogChunk47_328≤5064 :=
  logList_le_weighted_nat (N:=1626983) (v:=primeLogChunkIv47_328)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_328 (by decide +kernel)

theorem chunk_329 : logList primeLogChunk47_329≤5080 :=
  logList_le_weighted_nat (N:=1631989) (v:=primeLogChunkIv47_329)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_329 (by decide +kernel)

theorem chunk_330 : logList primeLogChunk47_330≤4907 :=
  logList_le_weighted_nat (N:=1636619) (v:=primeLogChunkIv47_330)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_330 (by decide +kernel)

theorem chunk_331 : logList primeLogChunk47_331≤4910 :=
  logList_le_weighted_nat (N:=1641971) (v:=primeLogChunkIv47_331)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_331 (by decide +kernel)

theorem chunk_332 : logList primeLogChunk47_332≤5025 :=
  logList_le_weighted_nat (N:=1646861) (v:=primeLogChunkIv47_332)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_332 (by decide +kernel)

theorem chunk_333 : logList primeLogChunk47_333≤5027 :=
  logList_le_weighted_nat (N:=1651981) (v:=primeLogChunkIv47_333)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_333 (by decide +kernel)

theorem chunk_334 : logList primeLogChunk47_334≤4998 :=
  logList_le_weighted_nat (N:=1656773) (v:=primeLogChunkIv47_334)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_334 (by decide +kernel)

theorem chunk_335 : logList primeLogChunk47_335≤5015 :=
  logList_le_weighted_nat (N:=1661983) (v:=primeLogChunkIv47_335)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_335 (by decide +kernel)

theorem chunk_336 : logList primeLogChunk47_336≤5101 :=
  logList_le_weighted_nat (N:=1667051) (v:=primeLogChunkIv47_336)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_336 (by decide +kernel)

theorem chunk_337 : logList primeLogChunk47_337≤5103 :=
  logList_le_weighted_nat (N:=1671997) (v:=primeLogChunkIv47_337)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_337 (by decide +kernel)

theorem chunk_338 : logList primeLogChunk47_338≤5132 :=
  logList_le_weighted_nat (N:=1677019) (v:=primeLogChunkIv47_338)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_338 (by decide +kernel)

theorem chunk_339 : logList primeLogChunk47_339≤5133 :=
  logList_le_weighted_nat (N:=1681991) (v:=primeLogChunkIv47_339)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_339 (by decide +kernel)

theorem chunk_340 : logList primeLogChunk47_340≤4860 :=
  logList_le_weighted_nat (N:=1686983) (v:=primeLogChunkIv47_340)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_340 (by decide +kernel)

theorem chunk_341 : logList primeLogChunk47_341≤4876 :=
  logList_le_weighted_nat (N:=1691983) (v:=primeLogChunkIv47_341)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_341 (by decide +kernel)

theorem chunk_342 : logList primeLogChunk47_342≤5180 :=
  logList_le_weighted_nat (N:=1697197) (v:=primeLogChunkIv47_342)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_342 (by decide +kernel)

theorem chunk_343 : logList primeLogChunk47_343≤5180 :=
  logList_le_weighted_nat (N:=1701991) (v:=primeLogChunkIv47_343)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_343 (by decide +kernel)

theorem chunk_344 : logList primeLogChunk47_344≤4937 :=
  logList_le_weighted_nat (N:=1707127) (v:=primeLogChunkIv47_344)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_344 (by decide +kernel)

theorem chunk_345 : logList primeLogChunk47_345≤4952 :=
  logList_le_weighted_nat (N:=1711993) (v:=primeLogChunkIv47_345)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_345 (by decide +kernel)

theorem chunk_346 : logList primeLogChunk47_346≤4938 :=
  logList_le_weighted_nat (N:=1716971) (v:=primeLogChunkIv47_346)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_346 (by decide +kernel)

theorem chunk_347 : logList primeLogChunk47_347≤4939 :=
  logList_le_weighted_nat (N:=1721983) (v:=primeLogChunkIv47_347)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_347 (by decide +kernel)

theorem chunk_348 : logList primeLogChunk47_348≤4897 :=
  logList_le_weighted_nat (N:=1726969) (v:=primeLogChunkIv47_348)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_348 (by decide +kernel)

theorem chunk_349 : logList primeLogChunk47_349≤4898 :=
  logList_le_weighted_nat (N:=1731991) (v:=primeLogChunkIv47_349)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_349 (by decide +kernel)

theorem chunk_350 : logList primeLogChunk47_350≤5000 :=
  logList_le_weighted_nat (N:=1737017) (v:=primeLogChunkIv47_350)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_350 (by decide +kernel)

theorem chunk_351 : logList primeLogChunk47_351≤5001 :=
  logList_le_weighted_nat (N:=1741979) (v:=primeLogChunkIv47_351)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_351 (by decide +kernel)

theorem chunk_352 : logList primeLogChunk47_352≤5131 :=
  logList_le_weighted_nat (N:=1747061) (v:=primeLogChunkIv47_352)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_352 (by decide +kernel)

theorem chunk_353 : logList primeLogChunk47_353≤5132 :=
  logList_le_weighted_nat (N:=1751993) (v:=primeLogChunkIv47_353)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_353 (by decide +kernel)

theorem chunk_354 : logList primeLogChunk47_354≤4816 :=
  logList_le_weighted_nat (N:=1756789) (v:=primeLogChunkIv47_354)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_354 (by decide +kernel)

theorem chunk_355 : logList primeLogChunk47_355≤4832 :=
  logList_le_weighted_nat (N:=1761989) (v:=primeLogChunkIv47_355)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_355 (by decide +kernel)

theorem chunk_356 : logList primeLogChunk47_356≤4948 :=
  logList_le_weighted_nat (N:=1767037) (v:=primeLogChunkIv47_356)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_356 (by decide +kernel)

theorem chunk_357 : logList primeLogChunk47_357≤4949 :=
  logList_le_weighted_nat (N:=1771999) (v:=primeLogChunkIv47_357)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_357 (by decide +kernel)

theorem chunk_358 : logList primeLogChunk47_358≤5138 :=
  logList_le_weighted_nat (N:=1776989) (v:=primeLogChunkIv47_358)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_358 (by decide +kernel)

theorem chunk_359 : logList primeLogChunk47_359≤5153 :=
  logList_le_weighted_nat (N:=1781981) (v:=primeLogChunkIv47_359)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_359 (by decide +kernel)

theorem chunk_360 : logList primeLogChunk47_360≤4966 :=
  logList_le_weighted_nat (N:=1786979) (v:=primeLogChunkIv47_360)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_360 (by decide +kernel)

theorem chunk_361 : logList primeLogChunk47_361≤4967 :=
  logList_le_weighted_nat (N:=1791991) (v:=primeLogChunkIv47_361)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_361 (by decide +kernel)

theorem chunk_362 : logList primeLogChunk47_362≤5098 :=
  logList_le_weighted_nat (N:=1797031) (v:=primeLogChunkIv47_362)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_362 (by decide +kernel)

theorem chunk_363 : logList primeLogChunk47_363≤5099 :=
  logList_le_weighted_nat (N:=1801997) (v:=primeLogChunkIv47_363)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_363 (by decide +kernel)

theorem chunk_364 : logList primeLogChunk47_364≤5056 :=
  logList_le_weighted_nat (N:=1807037) (v:=primeLogChunkIv47_364)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_364 (by decide +kernel)

theorem chunk_365 : logList primeLogChunk47_365≤5072 :=
  logList_le_weighted_nat (N:=1811993) (v:=primeLogChunkIv47_365)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_365 (by decide +kernel)

theorem chunk_366 : logList primeLogChunk47_366≤4885 :=
  logList_le_weighted_nat (N:=1816949) (v:=primeLogChunkIv47_366)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_366 (by decide +kernel)

theorem chunk_367 : logList primeLogChunk47_367≤4886 :=
  logList_le_weighted_nat (N:=1821997) (v:=primeLogChunkIv47_367)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_367 (by decide +kernel)

theorem chunk_368 : logList primeLogChunk47_368≤5248 :=
  logList_le_weighted_nat (N:=1826899) (v:=primeLogChunkIv47_368)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_368 (by decide +kernel)

theorem chunk_369 : logList primeLogChunk47_369≤5263 :=
  logList_le_weighted_nat (N:=1831993) (v:=primeLogChunkIv47_369)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_369 (by decide +kernel)

theorem chunk_370 : logList primeLogChunk47_370≤4759 :=
  logList_le_weighted_nat (N:=1836979) (v:=primeLogChunkIv47_370)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_370 (by decide +kernel)

theorem chunk_371 : logList primeLogChunk47_371≤4759 :=
  logList_le_weighted_nat (N:=1841969) (v:=primeLogChunkIv47_371)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_371 (by decide +kernel)

theorem chunk_372 : logList primeLogChunk47_372≤5122 :=
  logList_le_weighted_nat (N:=1846909) (v:=primeLogChunkIv47_372)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_372 (by decide +kernel)

theorem chunk_373 : logList primeLogChunk47_373≤5123 :=
  logList_le_weighted_nat (N:=1851991) (v:=primeLogChunkIv47_373)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_373 (by decide +kernel)

theorem chunk_374 : logList primeLogChunk47_374≤5124 :=
  logList_le_weighted_nat (N:=1856963) (v:=primeLogChunkIv47_374)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_374 (by decide +kernel)

theorem chunk_375 : logList primeLogChunk47_375≤5125 :=
  logList_le_weighted_nat (N:=1861991) (v:=primeLogChunkIv47_375)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_375 (by decide +kernel)

theorem chunk_376 : logList primeLogChunk47_376≤5096 :=
  logList_le_weighted_nat (N:=1866871) (v:=primeLogChunkIv47_376)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_376 (by decide +kernel)

theorem chunk_377 : logList primeLogChunk47_377≤5112 :=
  logList_le_weighted_nat (N:=1871983) (v:=primeLogChunkIv47_377)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_377 (by decide +kernel)

theorem chunk_378 : logList primeLogChunk47_378≤5026 :=
  logList_le_weighted_nat (N:=1877069) (v:=primeLogChunkIv47_378)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_378 (by decide +kernel)

theorem chunk_379 : logList primeLogChunk47_379≤5026 :=
  logList_le_weighted_nat (N:=1881989) (v:=primeLogChunkIv47_379)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_379 (by decide +kernel)

theorem chunk_380 : logList primeLogChunk47_380≤5028 :=
  logList_le_weighted_nat (N:=1887071) (v:=primeLogChunkIv47_380)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_380 (by decide +kernel)

theorem chunk_381 : logList primeLogChunk47_381≤5043 :=
  logList_le_weighted_nat (N:=1891997) (v:=primeLogChunkIv47_381)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_381 (by decide +kernel)

theorem chunk_382 : logList primeLogChunk47_382≤4913 :=
  logList_le_weighted_nat (N:=1896887) (v:=primeLogChunkIv47_382)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_382 (by decide +kernel)

theorem chunk_383 : logList primeLogChunk47_383≤4915 :=
  logList_le_weighted_nat (N:=1901993) (v:=primeLogChunkIv47_383)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_383 (by decide +kernel)

theorem chunk_384 : logList primeLogChunk47_384≤5046 :=
  logList_le_weighted_nat (N:=1907153) (v:=primeLogChunkIv47_384)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_384 (by decide +kernel)

theorem chunk_385 : logList primeLogChunk47_385≤5061 :=
  logList_le_weighted_nat (N:=1911991) (v:=primeLogChunkIv47_385)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_385 (by decide +kernel)

theorem chunk_386 : logList primeLogChunk47_386≤5076 :=
  logList_le_weighted_nat (N:=1916909) (v:=primeLogChunkIv47_386)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_386 (by decide +kernel)

theorem chunk_387 : logList primeLogChunk47_387≤5078 :=
  logList_le_weighted_nat (N:=1921981) (v:=primeLogChunkIv47_387)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_387 (by decide +kernel)

theorem chunk_388 : logList primeLogChunk47_388≤5107 :=
  logList_le_weighted_nat (N:=1927067) (v:=primeLogChunkIv47_388)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_388 (by decide +kernel)

theorem chunk_389 : logList primeLogChunk47_389≤5108 :=
  logList_le_weighted_nat (N:=1931989) (v:=primeLogChunkIv47_389)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_389 (by decide +kernel)

theorem chunk_390 : logList primeLogChunk47_390≤4949 :=
  logList_le_weighted_nat (N:=1937063) (v:=primeLogChunkIv47_390)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_390 (by decide +kernel)

theorem chunk_391 : logList primeLogChunk47_391≤4964 :=
  logList_le_weighted_nat (N:=1941983) (v:=primeLogChunkIv47_391)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_391 (by decide +kernel)

theorem chunk_392 : logList primeLogChunk47_392≤5023 :=
  logList_le_weighted_nat (N:=1946767) (v:=primeLogChunkIv47_392)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_392 (by decide +kernel)

theorem chunk_393 : logList primeLogChunk47_393≤5025 :=
  logList_le_weighted_nat (N:=1951997) (v:=primeLogChunkIv47_393)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_393 (by decide +kernel)

theorem chunk_394 : logList primeLogChunk47_394≤5040 :=
  logList_le_weighted_nat (N:=1956953) (v:=primeLogChunkIv47_394)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_394 (by decide +kernel)

theorem chunk_395 : logList primeLogChunk47_395≤5040 :=
  logList_le_weighted_nat (N:=1961989) (v:=primeLogChunkIv47_395)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_395 (by decide +kernel)

theorem chunk_396 : logList primeLogChunk47_396≤4736 :=
  logList_le_weighted_nat (N:=1966879) (v:=primeLogChunkIv47_396)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_396 (by decide +kernel)

theorem chunk_397 : logList primeLogChunk47_397≤4738 :=
  logList_le_weighted_nat (N:=1971967) (v:=primeLogChunkIv47_397)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_397 (by decide +kernel)

theorem chunk_398 : logList primeLogChunk47_398≤5014 :=
  logList_le_weighted_nat (N:=1977067) (v:=primeLogChunkIv47_398)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_398 (by decide +kernel)

theorem chunk_399 : logList primeLogChunk47_399≤5015 :=
  logList_le_weighted_nat (N:=1981997) (v:=primeLogChunkIv47_399)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_399 (by decide +kernel)

theorem chunk_400 : logList primeLogChunk47_400≤5045 :=
  logList_le_weighted_nat (N:=1987031) (v:=primeLogChunkIv47_400)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_400 (by decide +kernel)

theorem chunk_401 : logList primeLogChunk47_401≤5046 :=
  logList_le_weighted_nat (N:=1991999) (v:=primeLogChunkIv47_401)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_401 (by decide +kernel)

theorem chunk_402 : logList primeLogChunk47_402≤5090 :=
  logList_le_weighted_nat (N:=1996937) (v:=primeLogChunkIv47_402)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_402 (by decide +kernel)

theorem chunk_403 : logList primeLogChunk47_403≤5106 :=
  logList_le_weighted_nat (N:=2001997) (v:=primeLogChunkIv47_403)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_403 (by decide +kernel)

theorem chunk_404 : logList primeLogChunk47_404≤5078 :=
  logList_le_weighted_nat (N:=2007029) (v:=primeLogChunkIv47_404)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_404 (by decide +kernel)

theorem chunk_405 : logList primeLogChunk47_405≤5093 :=
  logList_le_weighted_nat (N:=2011987) (v:=primeLogChunkIv47_405)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_405 (by decide +kernel)

theorem chunk_406 : logList primeLogChunk47_406≤5122 :=
  logList_le_weighted_nat (N:=2016857) (v:=primeLogChunkIv47_406)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_406 (by decide +kernel)

theorem chunk_407 : logList primeLogChunk47_407≤5123 :=
  logList_le_weighted_nat (N:=2021959) (v:=primeLogChunkIv47_407)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_407 (by decide +kernel)

theorem chunk_408 : logList primeLogChunk47_408≤4921 :=
  logList_le_weighted_nat (N:=2027057) (v:=primeLogChunkIv47_408)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_408 (by decide +kernel)

theorem chunk_409 : logList primeLogChunk47_409≤4922 :=
  logList_le_weighted_nat (N:=2031983) (v:=primeLogChunkIv47_409)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_409 (by decide +kernel)

theorem chunk_410 : logList primeLogChunk47_410≤5053 :=
  logList_le_weighted_nat (N:=2036807) (v:=primeLogChunkIv47_410)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_410 (by decide +kernel)

theorem chunk_411 : logList primeLogChunk47_411≤5055 :=
  logList_le_weighted_nat (N:=2041997) (v:=primeLogChunkIv47_411)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_411 (by decide +kernel)

theorem chunk_412 : logList primeLogChunk47_412≤4953 :=
  logList_le_weighted_nat (N:=2046871) (v:=primeLogChunkIv47_412)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_412 (by decide +kernel)

theorem chunk_413 : logList primeLogChunk47_413≤4954 :=
  logList_le_weighted_nat (N:=2051999) (v:=primeLogChunkIv47_413)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_413 (by decide +kernel)

theorem chunk_414 : logList primeLogChunk47_414≤4984 :=
  logList_le_weighted_nat (N:=2057009) (v:=primeLogChunkIv47_414)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_414 (by decide +kernel)

theorem chunk_415 : logList primeLogChunk47_415≤4985 :=
  logList_le_weighted_nat (N:=2061971) (v:=primeLogChunkIv47_415)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_415 (by decide +kernel)

theorem chunk_416 : logList primeLogChunk47_416≤5131 :=
  logList_le_weighted_nat (N:=2066903) (v:=primeLogChunkIv47_416)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_416 (by decide +kernel)

theorem chunk_417 : logList primeLogChunk47_417≤5132 :=
  logList_le_weighted_nat (N:=2071999) (v:=primeLogChunkIv47_417)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_417 (by decide +kernel)

theorem chunk_418 : logList primeLogChunk47_418≤4856 :=
  logList_le_weighted_nat (N:=2077121) (v:=primeLogChunkIv47_418)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_418 (by decide +kernel)

theorem chunk_419 : logList primeLogChunk47_419≤4871 :=
  logList_le_weighted_nat (N:=2081969) (v:=primeLogChunkIv47_419)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_419 (by decide +kernel)

theorem chunk_420 : logList primeLogChunk47_420≤5047 :=
  logList_le_weighted_nat (N:=2087027) (v:=primeLogChunkIv47_420)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_420 (by decide +kernel)

theorem chunk_421 : logList primeLogChunk47_421≤5048 :=
  logList_le_weighted_nat (N:=2091997) (v:=primeLogChunkIv47_421)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_421 (by decide +kernel)

theorem chunk_422 : logList primeLogChunk47_422≤4961 :=
  logList_le_weighted_nat (N:=2097097) (v:=primeLogChunkIv47_422)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_422 (by decide +kernel)

theorem chunk_423 : logList primeLogChunk47_423≤4961 :=
  logList_le_weighted_nat (N:=2101961) (v:=primeLogChunkIv47_423)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_423 (by decide +kernel)

theorem chunk_424 : logList primeLogChunk47_424≤5079 :=
  logList_le_weighted_nat (N:=2106919) (v:=primeLogChunkIv47_424)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_424 (by decide +kernel)

theorem chunk_425 : logList primeLogChunk47_425≤5080 :=
  logList_le_weighted_nat (N:=2111971) (v:=primeLogChunkIv47_425)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_425 (by decide +kernel)

theorem chunk_426 : logList primeLogChunk47_426≤4949 :=
  logList_le_weighted_nat (N:=2116949) (v:=primeLogChunkIv47_426)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_426 (by decide +kernel)

theorem chunk_427 : logList primeLogChunk47_427≤4950 :=
  logList_le_weighted_nat (N:=2121989) (v:=primeLogChunkIv47_427)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_427 (by decide +kernel)

theorem chunk_428 : logList primeLogChunk47_428≤5038 :=
  logList_le_weighted_nat (N:=2126951) (v:=primeLogChunkIv47_428)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_428 (by decide +kernel)

theorem chunk_429 : logList primeLogChunk47_429≤5040 :=
  logList_le_weighted_nat (N:=2131991) (v:=primeLogChunkIv47_429)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_429 (by decide +kernel)

theorem chunk_430 : logList primeLogChunk47_430≤5011 :=
  logList_le_weighted_nat (N:=2136983) (v:=primeLogChunkIv47_430)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_430 (by decide +kernel)

theorem chunk_431 : logList primeLogChunk47_431≤5026 :=
  logList_le_weighted_nat (N:=2141987) (v:=primeLogChunkIv47_431)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_431 (by decide +kernel)

theorem chunk_432 : logList primeLogChunk47_432≤4998 :=
  logList_le_weighted_nat (N:=2146817) (v:=primeLogChunkIv47_432)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_432 (by decide +kernel)

theorem chunk_433 : logList primeLogChunk47_433≤4999 :=
  logList_le_weighted_nat (N:=2151991) (v:=primeLogChunkIv47_433)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_433 (by decide +kernel)

theorem chunk_434 : logList primeLogChunk47_434≤5190 :=
  logList_le_weighted_nat (N:=2157037) (v:=primeLogChunkIv47_434)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_434 (by decide +kernel)

theorem chunk_435 : logList primeLogChunk47_435≤5191 :=
  logList_le_weighted_nat (N:=2161987) (v:=primeLogChunkIv47_435)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_435 (by decide +kernel)

theorem chunk_436 : logList primeLogChunk47_436≤4899 :=
  logList_le_weighted_nat (N:=2167073) (v:=primeLogChunkIv47_436)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_436 (by decide +kernel)

theorem chunk_437 : logList primeLogChunk47_437≤4914 :=
  logList_le_weighted_nat (N:=2171999) (v:=primeLogChunkIv47_437)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_437 (by decide +kernel)

theorem chunk_438 : logList primeLogChunk47_438≤5017 :=
  logList_le_weighted_nat (N:=2176843) (v:=primeLogChunkIv47_438)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_438 (by decide +kernel)

theorem chunk_439 : logList primeLogChunk47_439≤5033 :=
  logList_le_weighted_nat (N:=2181973) (v:=primeLogChunkIv47_439)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_439 (by decide +kernel)

theorem chunk_440 : logList primeLogChunk47_440≤4975 :=
  logList_le_weighted_nat (N:=2186993) (v:=primeLogChunkIv47_440)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_440 (by decide +kernel)

theorem chunk_441 : logList primeLogChunk47_441≤4990 :=
  logList_le_weighted_nat (N:=2191993) (v:=primeLogChunkIv47_441)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_441 (by decide +kernel)

theorem chunk_442 : logList primeLogChunk47_442≤4888 :=
  logList_le_weighted_nat (N:=2196763) (v:=primeLogChunkIv47_442)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_442 (by decide +kernel)

theorem chunk_443 : logList primeLogChunk47_443≤4889 :=
  logList_le_weighted_nat (N:=2201989) (v:=primeLogChunkIv47_443)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_443 (by decide +kernel)

theorem chunk_444 : logList primeLogChunk47_444≤5124 :=
  logList_le_weighted_nat (N:=2207033) (v:=primeLogChunkIv47_444)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_444 (by decide +kernel)

theorem chunk_445 : logList primeLogChunk47_445≤5140 :=
  logList_le_weighted_nat (N:=2211997) (v:=primeLogChunkIv47_445)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_445 (by decide +kernel)

theorem chunk_446 : logList primeLogChunk47_446≤4774 :=
  logList_le_weighted_nat (N:=2216969) (v:=primeLogChunkIv47_446)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_446 (by decide +kernel)

theorem chunk_447 : logList primeLogChunk47_447≤4775 :=
  logList_le_weighted_nat (N:=2221997) (v:=primeLogChunkIv47_447)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_447 (by decide +kernel)

theorem chunk_448 : logList primeLogChunk47_448≤5113 :=
  logList_le_weighted_nat (N:=2226989) (v:=primeLogChunkIv47_448)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_448 (by decide +kernel)

theorem chunk_449 : logList primeLogChunk47_449≤5128 :=
  logList_le_weighted_nat (N:=2231941) (v:=primeLogChunkIv47_449)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_449 (by decide +kernel)

theorem chunk_450 : logList primeLogChunk47_450≤5011 :=
  logList_le_weighted_nat (N:=2236873) (v:=primeLogChunkIv47_450)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_450 (by decide +kernel)

theorem chunk_451 : logList primeLogChunk47_451≤5012 :=
  logList_le_weighted_nat (N:=2241989) (v:=primeLogChunkIv47_451)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_451 (by decide +kernel)

theorem chunk_452 : logList primeLogChunk47_452≤4910 :=
  logList_le_weighted_nat (N:=2246971) (v:=primeLogChunkIv47_452)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_452 (by decide +kernel)

theorem chunk_453 : logList primeLogChunk47_453≤4926 :=
  logList_le_weighted_nat (N:=2251993) (v:=primeLogChunkIv47_453)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_453 (by decide +kernel)

theorem chunk_454 : logList primeLogChunk47_454≤5175 :=
  logList_le_weighted_nat (N:=2256923) (v:=primeLogChunkIv47_454)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_454 (by decide +kernel)

theorem chunk_455 : logList primeLogChunk47_455≤5177 :=
  logList_le_weighted_nat (N:=2261993) (v:=primeLogChunkIv47_455)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_455 (by decide +kernel)

theorem chunk_456 : logList primeLogChunk47_456≤5177 :=
  logList_le_weighted_nat (N:=2267093) (v:=primeLogChunkIv47_456)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_456 (by decide +kernel)

theorem chunk_457 : logList primeLogChunk47_457≤5192 :=
  logList_le_weighted_nat (N:=2271989) (v:=primeLogChunkIv47_457)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_457 (by decide +kernel)

theorem chunk_458 : logList primeLogChunk47_458≤4944 :=
  logList_le_weighted_nat (N:=2276867) (v:=primeLogChunkIv47_458)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_458 (by decide +kernel)

theorem chunk_459 : logList primeLogChunk47_459≤4960 :=
  logList_le_weighted_nat (N:=2281987) (v:=primeLogChunkIv47_459)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_459 (by decide +kernel)

theorem chunk_460 : logList primeLogChunk47_460≤4916 :=
  logList_le_weighted_nat (N:=2287133) (v:=primeLogChunkIv47_460)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_460 (by decide +kernel)

theorem chunk_461 : logList primeLogChunk47_461≤4917 :=
  logList_le_weighted_nat (N:=2291999) (v:=primeLogChunkIv47_461)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_461 (by decide +kernel)

theorem chunk_462 : logList primeLogChunk47_462≤5094 :=
  logList_le_weighted_nat (N:=2297221) (v:=primeLogChunkIv47_462)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_462 (by decide +kernel)

theorem chunk_463 : logList primeLogChunk47_463≤5109 :=
  logList_le_weighted_nat (N:=2301997) (v:=primeLogChunkIv47_463)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_463 (by decide +kernel)

theorem chunk_464 : logList primeLogChunk47_464≤4993 :=
  logList_le_weighted_nat (N:=2307229) (v:=primeLogChunkIv47_464)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_464 (by decide +kernel)

theorem chunk_465 : logList primeLogChunk47_465≤4993 :=
  logList_le_weighted_nat (N:=2311993) (v:=primeLogChunkIv47_465)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_465 (by decide +kernel)

theorem chunk_466 : logList primeLogChunk47_466≤4744 :=
  logList_le_weighted_nat (N:=2317067) (v:=primeLogChunkIv47_466)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_466 (by decide +kernel)

theorem chunk_467 : logList primeLogChunk47_467≤4745 :=
  logList_le_weighted_nat (N:=2321999) (v:=primeLogChunkIv47_467)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_467 (by decide +kernel)

theorem chunk_468 : logList primeLogChunk47_468≤4922 :=
  logList_le_weighted_nat (N:=2326937) (v:=primeLogChunkIv47_468)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_468 (by decide +kernel)

theorem chunk_469 : logList primeLogChunk47_469≤4938 :=
  logList_le_weighted_nat (N:=2331997) (v:=primeLogChunkIv47_469)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_469 (by decide +kernel)

theorem chunk_470 : logList primeLogChunk47_470≤5085 :=
  logList_le_weighted_nat (N:=2336897) (v:=primeLogChunkIv47_470)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_470 (by decide +kernel)

theorem chunk_471 : logList primeLogChunk47_471≤5086 :=
  logList_le_weighted_nat (N:=2341993) (v:=primeLogChunkIv47_471)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_471 (by decide +kernel)

theorem chunk_472 : logList primeLogChunk47_472≤4867 :=
  logList_le_weighted_nat (N:=2347151) (v:=primeLogChunkIv47_472)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_472 (by decide +kernel)

theorem chunk_473 : logList primeLogChunk47_473≤4866 :=
  logList_le_weighted_nat (N:=2351989) (v:=primeLogChunkIv47_473)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_473 (by decide +kernel)

theorem chunk_474 : logList primeLogChunk47_474≤5014 :=
  logList_le_weighted_nat (N:=2357039) (v:=primeLogChunkIv47_474)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_474 (by decide +kernel)

theorem chunk_475 : logList primeLogChunk47_475≤5015 :=
  logList_le_weighted_nat (N:=2361991) (v:=primeLogChunkIv47_475)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_475 (by decide +kernel)

theorem chunk_476 : logList primeLogChunk47_476≤5074 :=
  logList_le_weighted_nat (N:=2366827) (v:=primeLogChunkIv47_476)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_476 (by decide +kernel)

theorem chunk_477 : logList primeLogChunk47_477≤5076 :=
  logList_le_weighted_nat (N:=2371991) (v:=primeLogChunkIv47_477)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_477 (by decide +kernel)

theorem chunk_478 : logList primeLogChunk47_478≤5017 :=
  logList_le_weighted_nat (N:=2377069) (v:=primeLogChunkIv47_478)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_478 (by decide +kernel)

theorem chunk_479 : logList primeLogChunk47_479≤5032 :=
  logList_le_weighted_nat (N:=2381999) (v:=primeLogChunkIv47_479)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_479 (by decide +kernel)

theorem chunk_480 : logList primeLogChunk47_480≤5077 :=
  logList_le_weighted_nat (N:=2387107) (v:=primeLogChunkIv47_480)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_480 (by decide +kernel)

theorem chunk_481 : logList primeLogChunk47_481≤5078 :=
  logList_le_weighted_nat (N:=2391997) (v:=primeLogChunkIv47_481)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_481 (by decide +kernel)

theorem chunk_482 : logList primeLogChunk47_482≤4917 :=
  logList_le_weighted_nat (N:=2397103) (v:=primeLogChunkIv47_482)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_482 (by decide +kernel)

theorem chunk_483 : logList primeLogChunk47_483≤4918 :=
  logList_le_weighted_nat (N:=2401991) (v:=primeLogChunkIv47_483)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_483 (by decide +kernel)

theorem chunk_484 : logList primeLogChunk47_484≤4903 :=
  logList_le_weighted_nat (N:=2406847) (v:=primeLogChunkIv47_484)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_484 (by decide +kernel)

theorem chunk_485 : logList primeLogChunk47_485≤4904 :=
  logList_le_weighted_nat (N:=2411971) (v:=primeLogChunkIv47_485)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_485 (by decide +kernel)

theorem chunk_486 : logList primeLogChunk47_486≤5170 :=
  logList_le_weighted_nat (N:=2416963) (v:=primeLogChunkIv47_486)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_486 (by decide +kernel)

theorem chunk_487 : logList primeLogChunk47_487≤5171 :=
  logList_le_weighted_nat (N:=2421997) (v:=primeLogChunkIv47_487)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_487 (by decide +kernel)

theorem chunk_488 : logList primeLogChunk47_488≤4921 :=
  logList_le_weighted_nat (N:=2426953) (v:=primeLogChunkIv47_488)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_488 (by decide +kernel)

theorem chunk_489 : logList primeLogChunk47_489≤4936 :=
  logList_le_weighted_nat (N:=2431999) (v:=primeLogChunkIv47_489)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_489 (by decide +kernel)

theorem chunk_490 : logList primeLogChunk47_490≤4937 :=
  logList_le_weighted_nat (N:=2436979) (v:=primeLogChunkIv47_490)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_490 (by decide +kernel)

theorem chunk_491 : logList primeLogChunk47_491≤4937 :=
  logList_le_weighted_nat (N:=2441987) (v:=primeLogChunkIv47_491)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_491 (by decide +kernel)

theorem chunk_492 : logList primeLogChunk47_492≤5041 :=
  logList_le_weighted_nat (N:=2446981) (v:=primeLogChunkIv47_492)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_492 (by decide +kernel)

theorem chunk_493 : logList primeLogChunk47_493≤5057 :=
  logList_le_weighted_nat (N:=2451991) (v:=primeLogChunkIv47_493)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_493 (by decide +kernel)

theorem chunk_494 : logList primeLogChunk47_494≤5132 :=
  logList_le_weighted_nat (N:=2457073) (v:=primeLogChunkIv47_494)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_494 (by decide +kernel)

theorem chunk_495 : logList primeLogChunk47_495≤5132 :=
  logList_le_weighted_nat (N:=2461997) (v:=primeLogChunkIv47_495)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_495 (by decide +kernel)

theorem chunk_496 : logList primeLogChunk47_496≤4911 :=
  logList_le_weighted_nat (N:=2466973) (v:=primeLogChunkIv47_496)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_496 (by decide +kernel)

theorem chunk_497 : logList primeLogChunk47_497≤4912 :=
  logList_le_weighted_nat (N:=2471993) (v:=primeLogChunkIv47_497)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_497 (by decide +kernel)

theorem chunk_498 : logList primeLogChunk47_498≤4928 :=
  logList_le_weighted_nat (N:=2477063) (v:=primeLogChunkIv47_498)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_498 (by decide +kernel)

theorem chunk_499 : logList primeLogChunk47_499≤4943 :=
  logList_le_weighted_nat (N:=2481979) (v:=primeLogChunkIv47_499)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_499 (by decide +kernel)

theorem chunk_500 : logList primeLogChunk47_500≤5017 :=
  logList_le_weighted_nat (N:=2486963) (v:=primeLogChunkIv47_500)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_500 (by decide +kernel)

theorem chunk_501 : logList primeLogChunk47_501≤5033 :=
  logList_le_weighted_nat (N:=2491967) (v:=primeLogChunkIv47_501)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_501 (by decide +kernel)

theorem chunk_502 : logList primeLogChunk47_502≤4959 :=
  logList_le_weighted_nat (N:=2497007) (v:=primeLogChunkIv47_502)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_502 (by decide +kernel)

theorem chunk_503 : logList primeLogChunk47_503≤4975 :=
  logList_le_weighted_nat (N:=2501999) (v:=primeLogChunkIv47_503)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_503 (by decide +kernel)

theorem chunk_504 : logList primeLogChunk47_504≤5064 :=
  logList_le_weighted_nat (N:=2506859) (v:=primeLogChunkIv47_504)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_504 (by decide +kernel)

theorem chunk_505 : logList primeLogChunk47_505≤5080 :=
  logList_le_weighted_nat (N:=2511997) (v:=primeLogChunkIv47_505)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_505 (by decide +kernel)

theorem chunk_506 : logList primeLogChunk47_506≤4889 :=
  logList_le_weighted_nat (N:=2516957) (v:=primeLogChunkIv47_506)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_506 (by decide +kernel)

theorem chunk_507 : logList primeLogChunk47_507≤4904 :=
  logList_le_weighted_nat (N:=2521979) (v:=primeLogChunkIv47_507)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_507 (by decide +kernel)

theorem chunk_508 : logList primeLogChunk47_508≤5273 :=
  logList_le_weighted_nat (N:=2526847) (v:=primeLogChunkIv47_508)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_508 (by decide +kernel)

theorem chunk_509 : logList primeLogChunk47_509≤5274 :=
  logList_le_weighted_nat (N:=2531993) (v:=primeLogChunkIv47_509)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_509 (by decide +kernel)

theorem chunk_510 : logList primeLogChunk47_510≤4861 :=
  logList_le_weighted_nat (N:=2536991) (v:=primeLogChunkIv47_510)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_510 (by decide +kernel)

theorem chunk_511 : logList primeLogChunk47_511≤4877 :=
  logList_le_weighted_nat (N:=2541997) (v:=primeLogChunkIv47_511)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_511 (by decide +kernel)

theorem chunk_512 : logList primeLogChunk47_512≤4907 :=
  logList_le_weighted_nat (N:=2546941) (v:=primeLogChunkIv47_512)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_512 (by decide +kernel)

theorem chunk_513 : logList primeLogChunk47_513≤4922 :=
  logList_le_weighted_nat (N:=2551999) (v:=primeLogChunkIv47_513)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_513 (by decide +kernel)

theorem chunk_514 : logList primeLogChunk47_514≤5101 :=
  logList_le_weighted_nat (N:=2557007) (v:=primeLogChunkIv47_514)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_514 (by decide +kernel)

theorem chunk_515 : logList primeLogChunk47_515≤5115 :=
  logList_le_weighted_nat (N:=2561987) (v:=primeLogChunkIv47_515)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_515 (by decide +kernel)

theorem chunk_516 : logList primeLogChunk47_516≤4925 :=
  logList_le_weighted_nat (N:=2567111) (v:=primeLogChunkIv47_516)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_516 (by decide +kernel)

theorem chunk_517 : logList primeLogChunk47_517≤4940 :=
  logList_le_weighted_nat (N:=2571979) (v:=primeLogChunkIv47_517)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_517 (by decide +kernel)

theorem chunk_518 : logList primeLogChunk47_518≤5281 :=
  logList_le_weighted_nat (N:=2577007) (v:=primeLogChunkIv47_518)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_518 (by decide +kernel)

theorem chunk_519 : logList primeLogChunk47_519≤5281 :=
  logList_le_weighted_nat (N:=2581991) (v:=primeLogChunkIv47_519)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_519 (by decide +kernel)

theorem chunk_520 : logList primeLogChunk47_520≤4986 :=
  logList_le_weighted_nat (N:=2586989) (v:=primeLogChunkIv47_520)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_520 (by decide +kernel)

theorem chunk_521 : logList primeLogChunk47_521≤4987 :=
  logList_le_weighted_nat (N:=2591987) (v:=primeLogChunkIv47_521)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_521 (by decide +kernel)

theorem chunk_522 : logList primeLogChunk47_522≤4972 :=
  logList_le_weighted_nat (N:=2596927) (v:=primeLogChunkIv47_522)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_522 (by decide +kernel)

theorem chunk_523 : logList primeLogChunk47_523≤4973 :=
  logList_le_weighted_nat (N:=2601997) (v:=primeLogChunkIv47_523)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_523 (by decide +kernel)

theorem chunk_524 : logList primeLogChunk47_524≤4915 :=
  logList_le_weighted_nat (N:=2607083) (v:=primeLogChunkIv47_524)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_524 (by decide +kernel)

theorem chunk_525 : logList primeLogChunk47_525≤4915 :=
  logList_le_weighted_nat (N:=2611997) (v:=primeLogChunkIv47_525)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_525 (by decide +kernel)

theorem chunk_526 : logList primeLogChunk47_526≤4989 :=
  logList_le_weighted_nat (N:=2616787) (v:=primeLogChunkIv47_526)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_526 (by decide +kernel)

theorem chunk_527 : logList primeLogChunk47_527≤5006 :=
  logList_le_weighted_nat (N:=2621987) (v:=primeLogChunkIv47_527)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_527 (by decide +kernel)

theorem chunk_528 : logList primeLogChunk47_528≤5065 :=
  logList_le_weighted_nat (N:=2627059) (v:=primeLogChunkIv47_528)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_528 (by decide +kernel)

theorem chunk_529 : logList primeLogChunk47_529≤5065 :=
  logList_le_weighted_nat (N:=2631989) (v:=primeLogChunkIv47_529)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_529 (by decide +kernel)

theorem chunk_530 : logList primeLogChunk47_530≤5022 :=
  logList_le_weighted_nat (N:=2636971) (v:=primeLogChunkIv47_530)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_530 (by decide +kernel)

theorem chunk_531 : logList primeLogChunk47_531≤5037 :=
  logList_le_weighted_nat (N:=2641993) (v:=primeLogChunkIv47_531)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_531 (by decide +kernel)

theorem chunk_532 : logList primeLogChunk47_532≤5097 :=
  logList_le_weighted_nat (N:=2647039) (v:=primeLogChunkIv47_532)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_532 (by decide +kernel)

theorem chunk_533 : logList primeLogChunk47_533≤5098 :=
  logList_le_weighted_nat (N:=2651989) (v:=primeLogChunkIv47_533)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_533 (by decide +kernel)

theorem chunk_534 : logList primeLogChunk47_534≤5083 :=
  logList_le_weighted_nat (N:=2656987) (v:=primeLogChunkIv47_534)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_534 (by decide +kernel)

theorem chunk_535 : logList primeLogChunk47_535≤5084 :=
  logList_le_weighted_nat (N:=2661991) (v:=primeLogChunkIv47_535)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_535 (by decide +kernel)

theorem chunk_536 : logList primeLogChunk47_536≤4832 :=
  logList_le_weighted_nat (N:=2666809) (v:=primeLogChunkIv47_536)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_536 (by decide +kernel)

theorem chunk_537 : logList primeLogChunk47_537≤4849 :=
  logList_le_weighted_nat (N:=2671987) (v:=primeLogChunkIv47_537)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_537 (by decide +kernel)

theorem chunk_538 : logList primeLogChunk47_538≤5012 :=
  logList_le_weighted_nat (N:=2676917) (v:=primeLogChunkIv47_538)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_538 (by decide +kernel)

theorem chunk_539 : logList primeLogChunk47_539≤5013 :=
  logList_le_weighted_nat (N:=2681993) (v:=primeLogChunkIv47_539)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_539 (by decide +kernel)

theorem chunk_540 : logList primeLogChunk47_540≤5058 :=
  logList_le_weighted_nat (N:=2687059) (v:=primeLogChunkIv47_540)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_540 (by decide +kernel)

theorem chunk_541 : logList primeLogChunk47_541≤5073 :=
  logList_le_weighted_nat (N:=2691979) (v:=primeLogChunkIv47_541)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_541 (by decide +kernel)

theorem chunk_542 : logList primeLogChunk47_542≤5074 :=
  logList_le_weighted_nat (N:=2697007) (v:=primeLogChunkIv47_542)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_542 (by decide +kernel)

theorem chunk_543 : logList primeLogChunk47_543≤5075 :=
  logList_le_weighted_nat (N:=2701987) (v:=primeLogChunkIv47_543)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_543 (by decide +kernel)

theorem chunk_544 : logList primeLogChunk47_544≤5001 :=
  logList_le_weighted_nat (N:=2706973) (v:=primeLogChunkIv47_544)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_544 (by decide +kernel)

theorem chunk_545 : logList primeLogChunk47_545≤5002 :=
  logList_le_weighted_nat (N:=2711981) (v:=primeLogChunkIv47_545)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_545 (by decide +kernel)

theorem chunk_546 : logList primeLogChunk47_546≤5076 :=
  logList_le_weighted_nat (N:=2716951) (v:=primeLogChunkIv47_546)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_546 (by decide +kernel)

theorem chunk_547 : logList primeLogChunk47_547≤5092 :=
  logList_le_weighted_nat (N:=2721947) (v:=primeLogChunkIv47_547)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_547 (by decide +kernel)

theorem chunk_548 : logList primeLogChunk47_548≤4929 :=
  logList_le_weighted_nat (N:=2727097) (v:=primeLogChunkIv47_548)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_548 (by decide +kernel)

theorem chunk_549 : logList primeLogChunk47_549≤4929 :=
  logList_le_weighted_nat (N:=2731997) (v:=primeLogChunkIv47_549)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_549 (by decide +kernel)

theorem chunk_550 : logList primeLogChunk47_550≤4886 :=
  logList_le_weighted_nat (N:=2737171) (v:=primeLogChunkIv47_550)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_550 (by decide +kernel)

theorem chunk_551 : logList primeLogChunk47_551≤4901 :=
  logList_le_weighted_nat (N:=2741993) (v:=primeLogChunkIv47_551)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_551 (by decide +kernel)

theorem chunk_552 : logList primeLogChunk47_552≤4976 :=
  logList_le_weighted_nat (N:=2746999) (v:=primeLogChunkIv47_552)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_552 (by decide +kernel)

theorem chunk_553 : logList primeLogChunk47_553≤4977 :=
  logList_le_weighted_nat (N:=2751997) (v:=primeLogChunkIv47_553)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_553 (by decide +kernel)

theorem chunk_554 : logList primeLogChunk47_554≤5007 :=
  logList_le_weighted_nat (N:=2757091) (v:=primeLogChunkIv47_554)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_554 (by decide +kernel)

theorem chunk_555 : logList primeLogChunk47_555≤5022 :=
  logList_le_weighted_nat (N:=2761999) (v:=primeLogChunkIv47_555)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_555 (by decide +kernel)

theorem chunk_556 : logList primeLogChunk47_556≤5038 :=
  logList_le_weighted_nat (N:=2766997) (v:=primeLogChunkIv47_556)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_556 (by decide +kernel)

theorem chunk_557 : logList primeLogChunk47_557≤5038 :=
  logList_le_weighted_nat (N:=2771999) (v:=primeLogChunkIv47_557)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_557 (by decide +kernel)

theorem chunk_558 : logList primeLogChunk47_558≤4905 :=
  logList_le_weighted_nat (N:=2776999) (v:=primeLogChunkIv47_558)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_558 (by decide +kernel)

theorem chunk_559 : logList primeLogChunk47_559≤4921 :=
  logList_le_weighted_nat (N:=2781991) (v:=primeLogChunkIv47_559)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_559 (by decide +kernel)

theorem chunk_560 : logList primeLogChunk47_560≤4980 :=
  logList_le_weighted_nat (N:=2786783) (v:=primeLogChunkIv47_560)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_560 (by decide +kernel)

theorem chunk_561 : logList primeLogChunk47_561≤4981 :=
  logList_le_weighted_nat (N:=2791991) (v:=primeLogChunkIv47_561)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_561 (by decide +kernel)

theorem chunk_562 : logList primeLogChunk47_562≤5027 :=
  logList_le_weighted_nat (N:=2797211) (v:=primeLogChunkIv47_562)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_562 (by decide +kernel)

theorem chunk_563 : logList primeLogChunk47_563≤5042 :=
  logList_le_weighted_nat (N:=2801977) (v:=primeLogChunkIv47_563)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_563 (by decide +kernel)

theorem chunk_564 : logList primeLogChunk47_564≤5236 :=
  logList_le_weighted_nat (N:=2807009) (v:=primeLogChunkIv47_564)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_564 (by decide +kernel)

theorem chunk_565 : logList primeLogChunk47_565≤5236 :=
  logList_le_weighted_nat (N:=2811989) (v:=primeLogChunkIv47_565)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_565 (by decide +kernel)

theorem chunk_566 : logList primeLogChunk47_566≤5163 :=
  logList_le_weighted_nat (N:=2817091) (v:=primeLogChunkIv47_566)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_566 (by decide +kernel)

theorem chunk_567 : logList primeLogChunk47_567≤5163 :=
  logList_le_weighted_nat (N:=2821999) (v:=primeLogChunkIv47_567)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_567 (by decide +kernel)

theorem chunk_568 : logList primeLogChunk47_568≤4911 :=
  logList_le_weighted_nat (N:=2826997) (v:=primeLogChunkIv47_568)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_568 (by decide +kernel)

theorem chunk_569 : logList primeLogChunk47_569≤4926 :=
  logList_le_weighted_nat (N:=2831999) (v:=primeLogChunkIv47_569)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_569 (by decide +kernel)

theorem chunk_570 : logList primeLogChunk47_570≤5180 :=
  logList_le_weighted_nat (N:=2836817) (v:=primeLogChunkIv47_570)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_570 (by decide +kernel)

theorem chunk_571 : logList primeLogChunk47_571≤5181 :=
  logList_le_weighted_nat (N:=2841989) (v:=primeLogChunkIv47_571)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_571 (by decide +kernel)

theorem chunk_572 : logList primeLogChunk47_572≤5033 :=
  logList_le_weighted_nat (N:=2847139) (v:=primeLogChunkIv47_572)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_572 (by decide +kernel)

theorem chunk_573 : logList primeLogChunk47_573≤5048 :=
  logList_le_weighted_nat (N:=2851991) (v:=primeLogChunkIv47_573)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_573 (by decide +kernel)

theorem chunk_574 : logList primeLogChunk47_574≤4885 :=
  logList_le_weighted_nat (N:=2857093) (v:=primeLogChunkIv47_574)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_574 (by decide +kernel)

theorem chunk_575 : logList primeLogChunk47_575≤4900 :=
  logList_le_weighted_nat (N:=2861977) (v:=primeLogChunkIv47_575)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_575 (by decide +kernel)

theorem chunk_576 : logList primeLogChunk47_576≤4930 :=
  logList_le_weighted_nat (N:=2866807) (v:=primeLogChunkIv47_576)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_576 (by decide +kernel)

theorem chunk_577 : logList primeLogChunk47_577≤4946 :=
  logList_le_weighted_nat (N:=2871991) (v:=primeLogChunkIv47_577)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_577 (by decide +kernel)

theorem chunk_578 : logList primeLogChunk47_578≤4917 :=
  logList_le_weighted_nat (N:=2876933) (v:=primeLogChunkIv47_578)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_578 (by decide +kernel)

theorem chunk_579 : logList primeLogChunk47_579≤4917 :=
  logList_le_weighted_nat (N:=2881951) (v:=primeLogChunkIv47_579)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_579 (by decide +kernel)

theorem chunk_580 : logList primeLogChunk47_580≤5022 :=
  logList_le_weighted_nat (N:=2886941) (v:=primeLogChunkIv47_580)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_580 (by decide +kernel)

theorem chunk_581 : logList primeLogChunk47_581≤5023 :=
  logList_le_weighted_nat (N:=2891981) (v:=primeLogChunkIv47_581)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_581 (by decide +kernel)

theorem chunk_582 : logList primeLogChunk47_582≤4963 :=
  logList_le_weighted_nat (N:=2897003) (v:=primeLogChunkIv47_582)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_582 (by decide +kernel)

theorem chunk_583 : logList primeLogChunk47_583≤4964 :=
  logList_le_weighted_nat (N:=2901989) (v:=primeLogChunkIv47_583)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_583 (by decide +kernel)

theorem chunk_584 : logList primeLogChunk47_584≤5024 :=
  logList_le_weighted_nat (N:=2907013) (v:=primeLogChunkIv47_584)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_584 (by decide +kernel)

theorem chunk_585 : logList primeLogChunk47_585≤5025 :=
  logList_le_weighted_nat (N:=2911973) (v:=primeLogChunkIv47_585)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_585 (by decide +kernel)

theorem chunk_586 : logList primeLogChunk47_586≤5011 :=
  logList_le_weighted_nat (N:=2917157) (v:=primeLogChunkIv47_586)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_586 (by decide +kernel)

theorem chunk_587 : logList primeLogChunk47_587≤5011 :=
  logList_le_weighted_nat (N:=2921987) (v:=primeLogChunkIv47_587)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_587 (by decide +kernel)

theorem chunk_588 : logList primeLogChunk47_588≤4952 :=
  logList_le_weighted_nat (N:=2926799) (v:=primeLogChunkIv47_588)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_588 (by decide +kernel)

theorem chunk_589 : logList primeLogChunk47_589≤4968 :=
  logList_le_weighted_nat (N:=2931997) (v:=primeLogChunkIv47_589)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_589 (by decide +kernel)

theorem chunk_590 : logList primeLogChunk47_590≤5013 :=
  logList_le_weighted_nat (N:=2936977) (v:=primeLogChunkIv47_590)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_590 (by decide +kernel)

theorem chunk_591 : logList primeLogChunk47_591≤5028 :=
  logList_le_weighted_nat (N:=2941957) (v:=primeLogChunkIv47_591)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_591 (by decide +kernel)

theorem chunk_592 : logList primeLogChunk47_592≤4969 :=
  logList_le_weighted_nat (N:=2947157) (v:=primeLogChunkIv47_592)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_592 (by decide +kernel)

theorem chunk_593 : logList primeLogChunk47_593≤4984 :=
  logList_le_weighted_nat (N:=2951987) (v:=primeLogChunkIv47_593)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_593 (by decide +kernel)

theorem chunk_594 : logList primeLogChunk47_594≤4866 :=
  logList_le_weighted_nat (N:=2957177) (v:=primeLogChunkIv47_594)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_594 (by decide +kernel)

theorem chunk_595 : logList primeLogChunk47_595≤4881 :=
  logList_le_weighted_nat (N:=2961997) (v:=primeLogChunkIv47_595)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_595 (by decide +kernel)

theorem chunk_596 : logList primeLogChunk47_596≤5061 :=
  logList_le_weighted_nat (N:=2966897) (v:=primeLogChunkIv47_596)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_596 (by decide +kernel)

theorem chunk_597 : logList primeLogChunk47_597≤5062 :=
  logList_le_weighted_nat (N:=2971993) (v:=primeLogChunkIv47_597)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_597 (by decide +kernel)

theorem chunk_598 : logList primeLogChunk47_598≤5062 :=
  logList_le_weighted_nat (N:=2977043) (v:=primeLogChunkIv47_598)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_598 (by decide +kernel)

theorem chunk_599 : logList primeLogChunk47_599≤5062 :=
  logList_le_weighted_nat (N:=2981999) (v:=primeLogChunkIv47_599)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_599 (by decide +kernel)

theorem chunk_600 : logList primeLogChunk47_600≤4928 :=
  logList_le_weighted_nat (N:=2986729) (v:=primeLogChunkIv47_600)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_600 (by decide +kernel)

theorem chunk_601 : logList primeLogChunk47_601≤4944 :=
  logList_le_weighted_nat (N:=2991971) (v:=primeLogChunkIv47_601)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_601 (by decide +kernel)

theorem chunk_602 : logList primeLogChunk47_602≤5079 :=
  logList_le_weighted_nat (N:=2997031) (v:=primeLogChunkIv47_602)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_602 (by decide +kernel)

theorem chunk_603 : logList primeLogChunk47_603≤5095 :=
  logList_le_weighted_nat (N:=3001991) (v:=primeLogChunkIv47_603)
    (by decide) (by decide +kernel) primeLogChunkSound47_3001999_603 (by decide +kernel)

theorem logList_prime_prefix {M : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 M ps) (hn : ps.Nodup) :
    logList ps = supportCumulative primeThetaWeight (M:ℝ) := by
  have he : ps.toFinset=(Finset.range (M+1)).filter Nat.Prime := by
    ext p
    constructor
    · intro h
      obtain ⟨hp,hm,_⟩ := (hc p).mp (List.mem_toFinset.mp h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
    · intro h
      obtain ⟨hm,hp⟩ := Finset.mem_filter.mp h
      exact List.mem_toFinset.mpr ((hc p).mpr ⟨hp,by have hm' := Finset.mem_range.mp hm;omega,Nat.coprime_one_right p⟩)
  rw [primeThetaWeight_cumulative,Nat.floor_natCast]
  unfold logList primeThetaNat
  rw [←List.sum_toFinset _ hn,he]

end
end JacobsthalFormal.V5Transfer.ThetaCoarse
