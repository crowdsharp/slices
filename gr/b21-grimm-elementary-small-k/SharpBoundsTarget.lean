import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Grimm's conjecture holds for every composite run of length
    `k ≤ K` (`n+1, …, n+k` all composite ⇒ injective choice of distinct prime factors). -/
def B21GrimmElementarySmallKBound (K : ℝ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → (k : ℝ) ≤ K →
    (∀ j : Fin k, 2 ≤ n + j.1 + 1 ∧ ¬ (n + j.1 + 1).Prime) →
    ∃ f : Fin k → ℕ, Function.Injective f ∧ ∀ j : Fin k, (f j).Prime ∧ f j ∣ (n + j.1 + 1)

end SharpBounds
namespace SharpBounds
private theorem prime_check (p : ℕ) : Nat.Prime p ↔ 2 ≤ p ∧ ∀ d ∈ Finset.Icc 2 (Nat.sqrt p), ¬d ∣ p := by
  rw [Nat.prime_def_le_sqrt]
  simp only [Finset.mem_Icc, and_imp]
local instance (p : ℕ) : Decidable (Nat.Prime p) :=
  decidable_of_iff _ (prime_check p).symm
private def assign : ℕ → ℕ
  | 114 => 19
  | 115 => 23
  | 116 => 29
  | 117 => 13
  | 118 => 59
  | 119 => 17
  | 120 => 3
  | 121 => 11
  | 122 => 2
  | 123 => 41
  | 124 => 31
  | 125 => 5
  | 126 => 7
  | _ => 0

private def Covers (lo hi : ℕ) : Prop :=
  ∀ a b : ℕ, lo ≤ a → a ≤ b → b ≤ hi → (∀ m ∈ Finset.Icc a b, ¬ Nat.Prime m) →
    ∃ f : ℕ → ℕ, Set.InjOn f (Set.Icc a b) ∧ ∀ m ∈ Set.Icc a b, (f m).Prime ∧ f m ∣ m

private theorem restrictMap (lo hi : ℕ) (f : ℕ → ℕ)
    (valid : ∀ m ∈ Finset.Icc lo hi, (f m).Prime ∧ f m ∣ m)
    (inj : ∀ i ∈ Finset.Icc lo hi, ∀ j ∈ Finset.Icc lo hi, f i = f j → i = j) : Covers lo hi := by
  intro a b ha _ hb _
  have mem {m : ℕ} (h : m ∈ Set.Icc a b) : m ∈ Finset.Icc lo hi :=
    Finset.mem_Icc.mpr ⟨ha.trans h.1, h.2.trans hb⟩
  exact ⟨f,fun _ hi _ hj => inj _ (mem hi) _ (mem hj),fun _ h => valid _ (mem h)⟩

private theorem join {lo hi : ℕ} (p : ℕ) (hp : p.Prime)
    (left : Covers lo (p-1)) (right : Covers (p+1) hi) : Covers lo hi := by
  intro a b ha hab hb hc
  by_cases h : b < p
  · exact left a b ha hab (by omega) hc
  · have hpa : p < a := by
      by_contra! he
      exact hc p (Finset.mem_Icc.mpr ⟨he, by omega⟩) hp
    exact right a b (by omega) hab hb hc

private def tableMap (lo : ℕ) (primes : List ℕ) (m : ℕ) : ℕ :=
  primes.getD (m - lo) 0

private theorem block_4_4 : Covers 4 4 :=
  restrictMap _ _ (tableMap 4 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_6_6 : Covers 6 6 :=
  restrictMap _ _ (tableMap 6 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_4_6 : Covers 4 6 := join 5 (by decide +kernel) block_4_4 block_6_6
private theorem block_8_10 : Covers 8 10 :=
  restrictMap _ _ (tableMap 8 [2,3,5]) (by decide +kernel) (by decide +kernel)
private theorem block_4_10 : Covers 4 10 := join 7 (by decide +kernel) block_4_6 block_8_10
private theorem block_12_12 : Covers 12 12 :=
  restrictMap _ _ (tableMap 12 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_14_16 : Covers 14 16 :=
  restrictMap _ _ (tableMap 14 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_12_16 : Covers 12 16 := join 13 (by decide +kernel) block_12_12 block_14_16
private theorem block_18_18 : Covers 18 18 :=
  restrictMap _ _ (tableMap 18 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_12_18 : Covers 12 18 := join 17 (by decide +kernel) block_12_16 block_18_18
private theorem block_4_18 : Covers 4 18 := join 11 (by decide +kernel) block_4_10 block_12_18
private theorem block_20_22 : Covers 20 22 :=
  restrictMap _ _ (tableMap 20 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_24_28 : Covers 24 28 :=
  restrictMap _ _ (tableMap 24 [2,5,13,3,7]) (by decide +kernel) (by decide +kernel)
private theorem block_20_28 : Covers 20 28 := join 23 (by decide +kernel) block_20_22 block_24_28
private theorem block_30_30 : Covers 30 30 :=
  restrictMap _ _ (tableMap 30 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_20_30 : Covers 20 30 := join 29 (by decide +kernel) block_20_28 block_30_30
private theorem block_32_36 : Covers 32 36 :=
  restrictMap _ _ (tableMap 32 [2,11,17,5,3]) (by decide +kernel) (by decide +kernel)
private theorem block_38_40 : Covers 38 40 :=
  restrictMap _ _ (tableMap 38 [19,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_32_40 : Covers 32 40 := join 37 (by decide +kernel) block_32_36 block_38_40
private theorem block_42_42 : Covers 42 42 :=
  restrictMap _ _ (tableMap 42 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_32_42 : Covers 32 42 := join 41 (by decide +kernel) block_32_40 block_42_42
private theorem block_20_42 : Covers 20 42 := join 31 (by decide +kernel) block_20_30 block_32_42
private theorem block_4_42 : Covers 4 42 := join 19 (by decide +kernel) block_4_18 block_20_42
private theorem block_44_46 : Covers 44 46 :=
  restrictMap _ _ (tableMap 44 [11,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_48_52 : Covers 48 52 :=
  restrictMap _ _ (tableMap 48 [3,7,5,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_44_52 : Covers 44 52 := join 47 (by decide +kernel) block_44_46 block_48_52
private theorem block_54_58 : Covers 54 58 :=
  restrictMap _ _ (tableMap 54 [3,5,7,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_44_58 : Covers 44 58 := join 53 (by decide +kernel) block_44_52 block_54_58
private theorem block_60_60 : Covers 60 60 :=
  restrictMap _ _ (tableMap 60 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_62_66 : Covers 62 66 :=
  restrictMap _ _ (tableMap 62 [31,7,2,5,3]) (by decide +kernel) (by decide +kernel)
private theorem block_60_66 : Covers 60 66 := join 61 (by decide +kernel) block_60_60 block_62_66
private theorem block_68_70 : Covers 68 70 :=
  restrictMap _ _ (tableMap 68 [17,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_60_70 : Covers 60 70 := join 67 (by decide +kernel) block_60_66 block_68_70
private theorem block_44_70 : Covers 44 70 := join 59 (by decide +kernel) block_44_58 block_60_70
private theorem block_72_72 : Covers 72 72 :=
  restrictMap _ _ (tableMap 72 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_74_78 : Covers 74 78 :=
  restrictMap _ _ (tableMap 74 [37,3,19,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_72_78 : Covers 72 78 := join 73 (by decide +kernel) block_72_72 block_74_78
private theorem block_80_82 : Covers 80 82 :=
  restrictMap _ _ (tableMap 80 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_72_82 : Covers 72 82 := join 79 (by decide +kernel) block_72_78 block_80_82
private theorem block_84_88 : Covers 84 88 :=
  restrictMap _ _ (tableMap 84 [3,5,43,29,2]) (by decide +kernel) (by decide +kernel)
private theorem block_90_96 : Covers 90 96 :=
  restrictMap _ _ (tableMap 90 [3,7,23,31,47,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_84_96 : Covers 84 96 := join 89 (by decide +kernel) block_84_88 block_90_96
private theorem block_98_100 : Covers 98 100 :=
  restrictMap _ _ (tableMap 98 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_84_100 : Covers 84 100 := join 97 (by decide +kernel) block_84_96 block_98_100
private theorem block_72_100 : Covers 72 100 := join 83 (by decide +kernel) block_72_82 block_84_100
private theorem block_44_100 : Covers 44 100 := join 71 (by decide +kernel) block_44_70 block_72_100
private theorem block_4_100 : Covers 4 100 := join 43 (by decide +kernel) block_4_42 block_44_100
private theorem block_102_102 : Covers 102 102 :=
  restrictMap _ _ (tableMap 102 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_104_106 : Covers 104 106 :=
  restrictMap _ _ (tableMap 104 [13,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_102_106 : Covers 102 106 := join 103 (by decide +kernel) block_102_102 block_104_106
private theorem block_108_108 : Covers 108 108 :=
  restrictMap _ _ (tableMap 108 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_102_108 : Covers 102 108 := join 107 (by decide +kernel) block_102_106 block_108_108
private theorem block_110_112 : Covers 110 112 :=
  restrictMap _ _ (tableMap 110 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_114_126 : Covers 114 126 :=
  restrictMap _ _ assign (by decide +kernel) (by decide +kernel)
private theorem block_110_126 : Covers 110 126 := join 113 (by decide +kernel) block_110_112 block_114_126
private theorem block_128_130 : Covers 128 130 :=
  restrictMap _ _ (tableMap 128 [2,3,5]) (by decide +kernel) (by decide +kernel)
private theorem block_110_130 : Covers 110 130 := join 127 (by decide +kernel) block_110_126 block_128_130
private theorem block_102_130 : Covers 102 130 := join 109 (by decide +kernel) block_102_108 block_110_130
private theorem block_132_136 : Covers 132 136 :=
  restrictMap _ _ (tableMap 132 [3,7,67,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_138_138 : Covers 138 138 :=
  restrictMap _ _ (tableMap 138 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_132_138 : Covers 132 138 := join 137 (by decide +kernel) block_132_136 block_138_138
private theorem block_140_148 : Covers 140 148 :=
  restrictMap _ _ (tableMap 140 [5,47,71,11,3,29,73,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_132_148 : Covers 132 148 := join 139 (by decide +kernel) block_132_138 block_140_148
private theorem block_150_150 : Covers 150 150 :=
  restrictMap _ _ (tableMap 150 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_152_156 : Covers 152 156 :=
  restrictMap _ _ (tableMap 152 [19,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_150_156 : Covers 150 156 := join 151 (by decide +kernel) block_150_150 block_152_156
private theorem block_158_162 : Covers 158 162 :=
  restrictMap _ _ (tableMap 158 [79,3,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_150_162 : Covers 150 162 := join 157 (by decide +kernel) block_150_156 block_158_162
private theorem block_132_162 : Covers 132 162 := join 149 (by decide +kernel) block_132_148 block_150_162
private theorem block_102_162 : Covers 102 162 := join 131 (by decide +kernel) block_102_130 block_132_162
private theorem block_164_166 : Covers 164 166 :=
  restrictMap _ _ (tableMap 164 [41,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_168_172 : Covers 168 172 :=
  restrictMap _ _ (tableMap 168 [3,13,5,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_164_172 : Covers 164 172 := join 167 (by decide +kernel) block_164_166 block_168_172
private theorem block_174_178 : Covers 174 178 :=
  restrictMap _ _ (tableMap 174 [3,5,11,59,2]) (by decide +kernel) (by decide +kernel)
private theorem block_164_178 : Covers 164 178 := join 173 (by decide +kernel) block_164_172 block_174_178
private theorem block_180_180 : Covers 180 180 :=
  restrictMap _ _ (tableMap 180 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_182_190 : Covers 182 190 :=
  restrictMap _ _ (tableMap 182 [13,61,23,5,3,11,47,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_180_190 : Covers 180 190 := join 181 (by decide +kernel) block_180_180 block_182_190
private theorem block_192_192 : Covers 192 192 :=
  restrictMap _ _ (tableMap 192 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_180_192 : Covers 180 192 := join 191 (by decide +kernel) block_180_190 block_192_192
private theorem block_164_192 : Covers 164 192 := join 179 (by decide +kernel) block_164_178 block_180_192
private theorem block_194_196 : Covers 194 196 :=
  restrictMap _ _ (tableMap 194 [97,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_198_198 : Covers 198 198 :=
  restrictMap _ _ (tableMap 198 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_194_198 : Covers 194 198 := join 197 (by decide +kernel) block_194_196 block_198_198
private theorem block_200_210 : Covers 200 210 :=
  restrictMap _ _ (tableMap 200 [5,67,101,7,3,41,103,23,13,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_194_210 : Covers 194 210 := join 199 (by decide +kernel) block_194_198 block_200_210
private theorem block_212_222 : Covers 212 222 :=
  restrictMap _ _ (tableMap 212 [53,71,107,43,3,7,109,73,5,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_224_226 : Covers 224 226 :=
  restrictMap _ _ (tableMap 224 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_212_226 : Covers 212 226 := join 223 (by decide +kernel) block_212_222 block_224_226
private theorem block_194_226 : Covers 194 226 := join 211 (by decide +kernel) block_194_210 block_212_226
private theorem block_164_226 : Covers 164 226 := join 193 (by decide +kernel) block_164_192 block_194_226
private theorem block_102_226 : Covers 102 226 := join 163 (by decide +kernel) block_102_162 block_164_226
private theorem block_4_226 : Covers 4 226 := join 101 (by decide +kernel) block_4_100 block_102_226
private theorem block_228_228 : Covers 228 228 :=
  restrictMap _ _ (tableMap 228 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_230_232 : Covers 230 232 :=
  restrictMap _ _ (tableMap 230 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_228_232 : Covers 228 232 := join 229 (by decide +kernel) block_228_228 block_230_232
private theorem block_234_238 : Covers 234 238 :=
  restrictMap _ _ (tableMap 234 [3,5,59,79,2]) (by decide +kernel) (by decide +kernel)
private theorem block_228_238 : Covers 228 238 := join 233 (by decide +kernel) block_228_232 block_234_238
private theorem block_240_240 : Covers 240 240 :=
  restrictMap _ _ (tableMap 240 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_242_250 : Covers 242 250 :=
  restrictMap _ _ (tableMap 242 [11,3,61,5,41,13,31,83,2]) (by decide +kernel) (by decide +kernel)
private theorem block_240_250 : Covers 240 250 := join 241 (by decide +kernel) block_240_240 block_242_250
private theorem block_252_256 : Covers 252 256 :=
  restrictMap _ _ (tableMap 252 [3,11,127,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_240_256 : Covers 240 256 := join 251 (by decide +kernel) block_240_250 block_252_256
private theorem block_228_256 : Covers 228 256 := join 239 (by decide +kernel) block_228_238 block_240_256
private theorem block_258_262 : Covers 258 262 :=
  restrictMap _ _ (tableMap 258 [3,7,5,29,2]) (by decide +kernel) (by decide +kernel)
private theorem block_264_268 : Covers 264 268 :=
  restrictMap _ _ (tableMap 264 [3,5,7,89,2]) (by decide +kernel) (by decide +kernel)
private theorem block_258_268 : Covers 258 268 := join 263 (by decide +kernel) block_258_262 block_264_268
private theorem block_270_270 : Covers 270 270 :=
  restrictMap _ _ (tableMap 270 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_258_270 : Covers 258 270 := join 269 (by decide +kernel) block_258_268 block_270_270
private theorem block_272_276 : Covers 272 276 :=
  restrictMap _ _ (tableMap 272 [17,3,137,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_278_280 : Covers 278 280 :=
  restrictMap _ _ (tableMap 278 [139,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_272_280 : Covers 272 280 := join 277 (by decide +kernel) block_272_276 block_278_280
private theorem block_282_282 : Covers 282 282 :=
  restrictMap _ _ (tableMap 282 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_272_282 : Covers 272 282 := join 281 (by decide +kernel) block_272_280 block_282_282
private theorem block_258_282 : Covers 258 282 := join 271 (by decide +kernel) block_258_270 block_272_282
private theorem block_228_282 : Covers 228 282 := join 257 (by decide +kernel) block_228_256 block_258_282
private theorem block_284_292 : Covers 284 292 :=
  restrictMap _ _ (tableMap 284 [71,19,11,7,3,17,5,97,2]) (by decide +kernel) (by decide +kernel)
private theorem block_294_306 : Covers 294 306 :=
  restrictMap _ _ (tableMap 294 [7,59,37,11,149,13,3,43,151,101,19,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_284_306 : Covers 284 306 := join 293 (by decide +kernel) block_284_292 block_294_306
private theorem block_308_310 : Covers 308 310 :=
  restrictMap _ _ (tableMap 308 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_284_310 : Covers 284 310 := join 307 (by decide +kernel) block_284_306 block_308_310
private theorem block_312_312 : Covers 312 312 :=
  restrictMap _ _ (tableMap 312 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_314_316 : Covers 314 316 :=
  restrictMap _ _ (tableMap 314 [157,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_312_316 : Covers 312 316 := join 313 (by decide +kernel) block_312_312 block_314_316
private theorem block_318_330 : Covers 318 330 :=
  restrictMap _ _ (tableMap 318 [53,11,5,107,7,17,3,13,163,109,41,47,2]) (by decide +kernel) (by decide +kernel)
private theorem block_312_330 : Covers 312 330 := join 317 (by decide +kernel) block_312_316 block_318_330
private theorem block_284_330 : Covers 284 330 := join 311 (by decide +kernel) block_284_310 block_312_330
private theorem block_332_336 : Covers 332 336 :=
  restrictMap _ _ (tableMap 332 [83,3,167,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_338_346 : Covers 338 346 :=
  restrictMap _ _ (tableMap 338 [13,113,17,11,3,7,43,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_332_346 : Covers 332 346 := join 337 (by decide +kernel) block_332_336 block_338_346
private theorem block_348_348 : Covers 348 348 :=
  restrictMap _ _ (tableMap 348 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_332_348 : Covers 332 348 := join 347 (by decide +kernel) block_332_346 block_348_348
private theorem block_350_352 : Covers 350 352 :=
  restrictMap _ _ (tableMap 350 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_354_358 : Covers 354 358 :=
  restrictMap _ _ (tableMap 354 [3,5,89,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_350_358 : Covers 350 358 := join 353 (by decide +kernel) block_350_352 block_354_358
private theorem block_332_358 : Covers 332 358 := join 349 (by decide +kernel) block_332_348 block_350_358
private theorem block_284_358 : Covers 284 358 := join 331 (by decide +kernel) block_284_330 block_332_358
private theorem block_228_358 : Covers 228 358 := join 283 (by decide +kernel) block_228_282 block_284_358
private theorem block_360_366 : Covers 360 366 :=
  restrictMap _ _ (tableMap 360 [3,19,181,11,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_368_372 : Covers 368 372 :=
  restrictMap _ _ (tableMap 368 [23,3,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_360_372 : Covers 360 372 := join 367 (by decide +kernel) block_360_366 block_368_372
private theorem block_374_378 : Covers 374 378 :=
  restrictMap _ _ (tableMap 374 [11,3,47,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_360_378 : Covers 360 378 := join 373 (by decide +kernel) block_360_372 block_374_378
private theorem block_380_382 : Covers 380 382 :=
  restrictMap _ _ (tableMap 380 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_384_388 : Covers 384 388 :=
  restrictMap _ _ (tableMap 384 [3,5,193,43,2]) (by decide +kernel) (by decide +kernel)
private theorem block_380_388 : Covers 380 388 := join 383 (by decide +kernel) block_380_382 block_384_388
private theorem block_390_396 : Covers 390 396 :=
  restrictMap _ _ (tableMap 390 [3,17,7,131,197,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_380_396 : Covers 380 396 := join 389 (by decide +kernel) block_380_388 block_390_396
private theorem block_360_396 : Covers 360 396 := join 379 (by decide +kernel) block_360_378 block_380_396
private theorem block_398_400 : Covers 398 400 :=
  restrictMap _ _ (tableMap 398 [199,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_402_408 : Covers 402 408 :=
  restrictMap _ _ (tableMap 402 [3,13,101,5,7,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_398_408 : Covers 398 408 := join 401 (by decide +kernel) block_398_400 block_402_408
private theorem block_410_418 : Covers 410 418 :=
  restrictMap _ _ (tableMap 410 [5,137,103,7,3,83,13,139,2]) (by decide +kernel) (by decide +kernel)
private theorem block_398_418 : Covers 398 418 := join 409 (by decide +kernel) block_398_408 block_410_418
private theorem block_420_420 : Covers 420 420 :=
  restrictMap _ _ (tableMap 420 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_422_430 : Covers 422 430 :=
  restrictMap _ _ (tableMap 422 [211,47,53,5,3,7,107,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_420_430 : Covers 420 430 := join 421 (by decide +kernel) block_420_420 block_422_430
private theorem block_432_432 : Covers 432 432 :=
  restrictMap _ _ (tableMap 432 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_420_432 : Covers 420 432 := join 431 (by decide +kernel) block_420_430 block_432_432
private theorem block_398_432 : Covers 398 432 := join 419 (by decide +kernel) block_398_418 block_420_432
private theorem block_360_432 : Covers 360 432 := join 397 (by decide +kernel) block_360_396 block_398_432
private theorem block_434_438 : Covers 434 438 :=
  restrictMap _ _ (tableMap 434 [7,3,109,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_440_442 : Covers 440 442 :=
  restrictMap _ _ (tableMap 440 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_434_442 : Covers 434 442 := join 439 (by decide +kernel) block_434_438 block_440_442
private theorem block_444_448 : Covers 444 448 :=
  restrictMap _ _ (tableMap 444 [3,5,223,149,2]) (by decide +kernel) (by decide +kernel)
private theorem block_434_448 : Covers 434 448 := join 443 (by decide +kernel) block_434_442 block_444_448
private theorem block_450_456 : Covers 450 456 :=
  restrictMap _ _ (tableMap 450 [3,11,113,151,227,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_458_460 : Covers 458 460 :=
  restrictMap _ _ (tableMap 458 [229,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_450_460 : Covers 450 460 := join 457 (by decide +kernel) block_450_456 block_458_460
private theorem block_462_462 : Covers 462 462 :=
  restrictMap _ _ (tableMap 462 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_450_462 : Covers 450 462 := join 461 (by decide +kernel) block_450_460 block_462_462
private theorem block_434_462 : Covers 434 462 := join 449 (by decide +kernel) block_434_448 block_450_462
private theorem block_464_466 : Covers 464 466 :=
  restrictMap _ _ (tableMap 464 [29,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_468_478 : Covers 468 478 :=
  restrictMap _ _ (tableMap 468 [13,67,5,157,59,11,3,19,7,53,2]) (by decide +kernel) (by decide +kernel)
private theorem block_464_478 : Covers 464 478 := join 467 (by decide +kernel) block_464_466 block_468_478
private theorem block_480_486 : Covers 480 486 :=
  restrictMap _ _ (tableMap 480 [3,13,241,7,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_464_486 : Covers 464 486 := join 479 (by decide +kernel) block_464_478 block_480_486
private theorem block_488_490 : Covers 488 490 :=
  restrictMap _ _ (tableMap 488 [61,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_492_498 : Covers 492 498 :=
  restrictMap _ _ (tableMap 492 [3,17,13,5,31,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_488_498 : Covers 488 498 := join 491 (by decide +kernel) block_488_490 block_492_498
private theorem block_464_498 : Covers 464 498 := join 487 (by decide +kernel) block_464_486 block_488_498
private theorem block_434_498 : Covers 434 498 := join 463 (by decide +kernel) block_434_462 block_464_498
private theorem block_360_498 : Covers 360 498 := join 433 (by decide +kernel) block_360_432 block_434_498
private theorem block_228_498 : Covers 228 498 := join 359 (by decide +kernel) block_228_358 block_360_498
private theorem block_4_498 : Covers 4 498 := join 227 (by decide +kernel) block_4_226 block_228_498
private theorem block_500_502 : Covers 500 502 :=
  restrictMap _ _ (tableMap 500 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_504_508 : Covers 504 508 :=
  restrictMap _ _ (tableMap 504 [3,5,11,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_500_508 : Covers 500 508 := join 503 (by decide +kernel) block_500_502 block_504_508
private theorem block_510_520 : Covers 510 520 :=
  restrictMap _ _ (tableMap 510 [3,73,2,19,257,103,43,11,7,173,5]) (by decide +kernel) (by decide +kernel)
private theorem block_500_520 : Covers 500 520 := join 509 (by decide +kernel) block_500_508 block_510_520
private theorem block_522_522 : Covers 522 522 :=
  restrictMap _ _ (tableMap 522 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_524_540 : Covers 524 540 :=
  restrictMap _ _ (tableMap 524 [131,5,263,17,11,23,53,59,19,13,3,107,67,179,269,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_522_540 : Covers 522 540 := join 523 (by decide +kernel) block_522_522 block_524_540
private theorem block_542_546 : Covers 542 546 :=
  restrictMap _ _ (tableMap 542 [271,3,17,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_522_546 : Covers 522 546 := join 541 (by decide +kernel) block_522_540 block_542_546
private theorem block_500_546 : Covers 500 546 := join 521 (by decide +kernel) block_500_520 block_522_546
private theorem block_548_556 : Covers 548 556 :=
  restrictMap _ _ (tableMap 548 [137,61,11,19,3,7,277,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_558_562 : Covers 558 562 :=
  restrictMap _ _ (tableMap 558 [3,13,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_548_562 : Covers 548 562 := join 557 (by decide +kernel) block_548_556 block_558_562
private theorem block_564_568 : Covers 564 568 :=
  restrictMap _ _ (tableMap 564 [3,5,283,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_548_568 : Covers 548 568 := join 563 (by decide +kernel) block_548_562 block_564_568
private theorem block_570_570 : Covers 570 570 :=
  restrictMap _ _ (tableMap 570 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_572_576 : Covers 572 576 :=
  restrictMap _ _ (tableMap 572 [11,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_570_576 : Covers 570 576 := join 571 (by decide +kernel) block_570_570 block_572_576
private theorem block_578_586 : Covers 578 586 :=
  restrictMap _ _ (tableMap 578 [17,193,29,7,3,11,73,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_570_586 : Covers 570 586 := join 577 (by decide +kernel) block_570_576 block_578_586
private theorem block_548_586 : Covers 548 586 := join 569 (by decide +kernel) block_548_568 block_570_586
private theorem block_500_586 : Covers 500 586 := join 547 (by decide +kernel) block_500_546 block_548_586
private theorem block_588_592 : Covers 588 592 :=
  restrictMap _ _ (tableMap 588 [3,19,5,197,2]) (by decide +kernel) (by decide +kernel)
private theorem block_594_598 : Covers 594 598 :=
  restrictMap _ _ (tableMap 594 [3,5,149,199,2]) (by decide +kernel) (by decide +kernel)
private theorem block_588_598 : Covers 588 598 := join 593 (by decide +kernel) block_588_592 block_594_598
private theorem block_600_600 : Covers 600 600 :=
  restrictMap _ _ (tableMap 600 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_588_600 : Covers 588 600 := join 599 (by decide +kernel) block_588_598 block_600_600
private theorem block_602_606 : Covers 602 606 :=
  restrictMap _ _ (tableMap 602 [7,3,151,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_608_612 : Covers 608 612 :=
  restrictMap _ _ (tableMap 608 [19,3,5,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_602_612 : Covers 602 612 := join 607 (by decide +kernel) block_602_606 block_608_612
private theorem block_614_616 : Covers 614 616 :=
  restrictMap _ _ (tableMap 614 [307,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_602_616 : Covers 602 616 := join 613 (by decide +kernel) block_602_612 block_614_616
private theorem block_588_616 : Covers 588 616 := join 601 (by decide +kernel) block_588_600 block_602_616
private theorem block_618_618 : Covers 618 618 :=
  restrictMap _ _ (tableMap 618 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_620_630 : Covers 620 630 :=
  restrictMap _ _ (tableMap 620 [31,23,311,7,3,5,313,11,157,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_618_630 : Covers 618 630 := join 619 (by decide +kernel) block_618_618 block_620_630
private theorem block_632_640 : Covers 632 640 :=
  restrictMap _ _ (tableMap 632 [79,211,317,5,3,7,11,71,2]) (by decide +kernel) (by decide +kernel)
private theorem block_618_640 : Covers 618 640 := join 631 (by decide +kernel) block_618_630 block_632_640
private theorem block_642_642 : Covers 642 642 :=
  restrictMap _ _ (tableMap 642 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_644_646 : Covers 644 646 :=
  restrictMap _ _ (tableMap 644 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_642_646 : Covers 642 646 := join 643 (by decide +kernel) block_642_642 block_644_646
private theorem block_618_646 : Covers 618 646 := join 641 (by decide +kernel) block_618_640 block_642_646
private theorem block_588_646 : Covers 588 646 := join 617 (by decide +kernel) block_588_616 block_618_646
private theorem block_500_646 : Covers 500 646 := join 587 (by decide +kernel) block_500_586 block_588_646
private theorem block_648_652 : Covers 648 652 :=
  restrictMap _ _ (tableMap 648 [3,11,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_654_658 : Covers 654 658 :=
  restrictMap _ _ (tableMap 654 [3,5,41,73,2]) (by decide +kernel) (by decide +kernel)
private theorem block_648_658 : Covers 648 658 := join 653 (by decide +kernel) block_648_652 block_654_658
private theorem block_660_660 : Covers 660 660 :=
  restrictMap _ _ (tableMap 660 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_648_660 : Covers 648 660 := join 659 (by decide +kernel) block_648_658 block_660_660
private theorem block_662_672 : Covers 662 672 :=
  restrictMap _ _ (tableMap 662 [331,13,83,7,3,23,167,223,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_674_676 : Covers 674 676 :=
  restrictMap _ _ (tableMap 674 [337,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_662_676 : Covers 662 676 := join 673 (by decide +kernel) block_662_672 block_674_676
private theorem block_678_682 : Covers 678 682 :=
  restrictMap _ _ (tableMap 678 [3,7,5,227,2]) (by decide +kernel) (by decide +kernel)
private theorem block_662_682 : Covers 662 682 := join 677 (by decide +kernel) block_662_676 block_678_682
private theorem block_648_682 : Covers 648 682 := join 661 (by decide +kernel) block_648_660 block_662_682
private theorem block_684_690 : Covers 684 690 :=
  restrictMap _ _ (tableMap 684 [3,5,7,229,43,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_692_700 : Covers 692 700 :=
  restrictMap _ _ (tableMap 692 [173,7,347,5,3,17,349,233,2]) (by decide +kernel) (by decide +kernel)
private theorem block_684_700 : Covers 684 700 := join 691 (by decide +kernel) block_684_690 block_692_700
private theorem block_702_708 : Covers 702 708 :=
  restrictMap _ _ (tableMap 702 [3,19,11,5,353,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_684_708 : Covers 684 708 := join 701 (by decide +kernel) block_684_700 block_702_708
private theorem block_710_718 : Covers 710 718 :=
  restrictMap _ _ (tableMap 710 [5,79,89,23,3,11,179,239,2]) (by decide +kernel) (by decide +kernel)
private theorem block_720_726 : Covers 720 726 :=
  restrictMap _ _ (tableMap 720 [3,7,19,241,181,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_710_726 : Covers 710 726 := join 719 (by decide +kernel) block_710_718 block_720_726
private theorem block_728_732 : Covers 728 732 :=
  restrictMap _ _ (tableMap 728 [7,3,5,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_710_732 : Covers 710 732 := join 727 (by decide +kernel) block_710_726 block_728_732
private theorem block_684_732 : Covers 684 732 := join 709 (by decide +kernel) block_684_708 block_710_732
private theorem block_648_732 : Covers 648 732 := join 683 (by decide +kernel) block_648_682 block_684_732
private theorem block_734_738 : Covers 734 738 :=
  restrictMap _ _ (tableMap 734 [367,3,23,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_740_742 : Covers 740 742 :=
  restrictMap _ _ (tableMap 740 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_734_742 : Covers 734 742 := join 739 (by decide +kernel) block_734_738 block_740_742
private theorem block_744_750 : Covers 744 750 :=
  restrictMap _ _ (tableMap 744 [3,5,373,83,11,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_734_750 : Covers 734 750 := join 743 (by decide +kernel) block_734_742 block_744_750
private theorem block_752_756 : Covers 752 756 :=
  restrictMap _ _ (tableMap 752 [47,3,13,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_758_760 : Covers 758 760 :=
  restrictMap _ _ (tableMap 758 [379,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_752_760 : Covers 752 760 := join 757 (by decide +kernel) block_752_756 block_758_760
private theorem block_762_768 : Covers 762 768 :=
  restrictMap _ _ (tableMap 762 [3,7,191,5,383,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_752_768 : Covers 752 768 := join 761 (by decide +kernel) block_752_760 block_762_768
private theorem block_734_768 : Covers 734 768 := join 751 (by decide +kernel) block_734_750 block_752_768
private theorem block_770_772 : Covers 770 772 :=
  restrictMap _ _ (tableMap 770 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_774_786 : Covers 774 786 :=
  restrictMap _ _ (tableMap 774 [43,31,97,3,389,19,5,11,17,29,7,157,2]) (by decide +kernel) (by decide +kernel)
private theorem block_770_786 : Covers 770 786 := join 773 (by decide +kernel) block_770_772 block_774_786
private theorem block_788_796 : Covers 788 796 :=
  restrictMap _ _ (tableMap 788 [197,263,79,7,3,13,397,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_770_796 : Covers 770 796 := join 787 (by decide +kernel) block_770_786 block_788_796
private theorem block_798_808 : Covers 798 808 :=
  restrictMap _ _ (tableMap 798 [3,17,5,89,401,11,67,7,13,269,2]) (by decide +kernel) (by decide +kernel)
private theorem block_810_810 : Covers 810 810 :=
  restrictMap _ _ (tableMap 810 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_798_810 : Covers 798 810 := join 809 (by decide +kernel) block_798_808 block_810_810
private theorem block_770_810 : Covers 770 810 := join 797 (by decide +kernel) block_770_796 block_798_810
private theorem block_734_810 : Covers 734 810 := join 769 (by decide +kernel) block_734_768 block_770_810
private theorem block_648_810 : Covers 648 810 := join 733 (by decide +kernel) block_648_732 block_734_810
private theorem block_500_810 : Covers 500 810 := join 647 (by decide +kernel) block_500_646 block_648_810
private theorem block_812_820 : Covers 812 820 :=
  restrictMap _ _ (tableMap 812 [29,271,11,5,3,19,409,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_822_822 : Covers 822 822 :=
  restrictMap _ _ (tableMap 822 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_812_822 : Covers 812 822 := join 821 (by decide +kernel) block_812_820 block_822_822
private theorem block_824_826 : Covers 824 826 :=
  restrictMap _ _ (tableMap 824 [103,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_812_826 : Covers 812 826 := join 823 (by decide +kernel) block_812_822 block_824_826
private theorem block_828_828 : Covers 828 828 :=
  restrictMap _ _ (tableMap 828 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_830_838 : Covers 830 838 :=
  restrictMap _ _ (tableMap 830 [5,277,13,7,3,167,11,31,2]) (by decide +kernel) (by decide +kernel)
private theorem block_828_838 : Covers 828 838 := join 829 (by decide +kernel) block_828_828 block_830_838
private theorem block_840_852 : Covers 840 852 :=
  restrictMap _ _ (tableMap 840 [3,29,421,281,211,13,47,7,53,283,5,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_828_852 : Covers 828 852 := join 839 (by decide +kernel) block_828_838 block_840_852
private theorem block_812_852 : Covers 812 852 := join 827 (by decide +kernel) block_812_826 block_828_852
private theorem block_854_856 : Covers 854 856 :=
  restrictMap _ _ (tableMap 854 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_858_858 : Covers 858 858 :=
  restrictMap _ _ (tableMap 858 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_854_858 : Covers 854 858 := join 857 (by decide +kernel) block_854_856 block_858_858
private theorem block_860_862 : Covers 860 862 :=
  restrictMap _ _ (tableMap 860 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_854_862 : Covers 854 862 := join 859 (by decide +kernel) block_854_858 block_860_862
private theorem block_864_876 : Covers 864 876 :=
  restrictMap _ _ (tableMap 864 [3,173,433,17,31,11,5,13,109,97,19,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_878_880 : Covers 878 880 :=
  restrictMap _ _ (tableMap 878 [439,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_864_880 : Covers 864 880 := join 877 (by decide +kernel) block_864_876 block_878_880
private theorem block_882_882 : Covers 882 882 :=
  restrictMap _ _ (tableMap 882 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_864_882 : Covers 864 882 := join 881 (by decide +kernel) block_864_880 block_882_882
private theorem block_854_882 : Covers 854 882 := join 863 (by decide +kernel) block_854_862 block_864_882
private theorem block_812_882 : Covers 812 882 := join 853 (by decide +kernel) block_812_852 block_854_882
private theorem block_884_886 : Covers 884 886 :=
  restrictMap _ _ (tableMap 884 [13,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_888_906 : Covers 888 906 :=
  restrictMap _ _ (tableMap 888 [37,127,5,11,223,19,149,179,7,13,449,29,3,17,41,43,113,181,2]) (by decide +kernel) (by decide +kernel)
private theorem block_884_906 : Covers 884 906 := join 887 (by decide +kernel) block_884_886 block_888_906
private theorem block_908_910 : Covers 908 910 :=
  restrictMap _ _ (tableMap 908 [227,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_884_910 : Covers 884 910 := join 907 (by decide +kernel) block_884_906 block_908_910
private theorem block_912_918 : Covers 912 918 :=
  restrictMap _ _ (tableMap 912 [3,11,457,5,229,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_920_928 : Covers 920 928 :=
  restrictMap _ _ (tableMap 920 [5,307,461,13,3,37,463,103,2]) (by decide +kernel) (by decide +kernel)
private theorem block_912_928 : Covers 912 928 := join 919 (by decide +kernel) block_912_918 block_920_928
private theorem block_930_936 : Covers 930 936 :=
  restrictMap _ _ (tableMap 930 [3,7,233,311,467,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_912_936 : Covers 912 936 := join 929 (by decide +kernel) block_912_928 block_930_936
private theorem block_884_936 : Covers 884 936 := join 911 (by decide +kernel) block_884_910 block_912_936
private theorem block_938_940 : Covers 938 940 :=
  restrictMap _ _ (tableMap 938 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_942_946 : Covers 942 946 :=
  restrictMap _ _ (tableMap 942 [3,23,59,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_938_946 : Covers 938 946 := join 941 (by decide +kernel) block_938_940 block_942_946
private theorem block_948_952 : Covers 948 952 :=
  restrictMap _ _ (tableMap 948 [3,13,5,317,2]) (by decide +kernel) (by decide +kernel)
private theorem block_938_952 : Covers 938 952 := join 947 (by decide +kernel) block_938_946 block_948_952
private theorem block_954_966 : Covers 954 966 :=
  restrictMap _ _ (tableMap 954 [53,191,239,11,479,7,3,31,13,107,241,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_968_970 : Covers 968 970 :=
  restrictMap _ _ (tableMap 968 [11,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_954_970 : Covers 954 970 := join 967 (by decide +kernel) block_954_966 block_968_970
private theorem block_938_970 : Covers 938 970 := join 953 (by decide +kernel) block_938_952 block_954_970
private theorem block_884_970 : Covers 884 970 := join 937 (by decide +kernel) block_884_936 block_938_970
private theorem block_812_970 : Covers 812 970 := join 883 (by decide +kernel) block_812_882 block_884_970
private theorem block_972_976 : Covers 972 976 :=
  restrictMap _ _ (tableMap 972 [3,7,487,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_978_982 : Covers 978 982 :=
  restrictMap _ _ (tableMap 978 [3,11,5,109,2]) (by decide +kernel) (by decide +kernel)
private theorem block_972_982 : Covers 972 982 := join 977 (by decide +kernel) block_972_976 block_978_982
private theorem block_984_990 : Covers 984 990 :=
  restrictMap _ _ (tableMap 984 [3,5,17,7,13,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_972_990 : Covers 972 990 := join 983 (by decide +kernel) block_972_982 block_984_990
private theorem block_992_996 : Covers 992 996 :=
  restrictMap _ _ (tableMap 992 [31,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_998_1008 : Covers 998 1008 :=
  restrictMap _ _ (tableMap 998 [499,37,5,7,3,17,251,67,503,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_992_1008 : Covers 992 1008 := join 997 (by decide +kernel) block_992_996 block_998_1008
private theorem block_1010_1012 : Covers 1010 1012 :=
  restrictMap _ _ (tableMap 1010 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_992_1012 : Covers 992 1012 := join 1009 (by decide +kernel) block_992_1008 block_1010_1012
private theorem block_972_1012 : Covers 972 1012 := join 991 (by decide +kernel) block_972_990 block_992_1012
private theorem block_1014_1018 : Covers 1014 1018 :=
  restrictMap _ _ (tableMap 1014 [3,5,127,113,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1020_1020 : Covers 1020 1020 :=
  restrictMap _ _ (tableMap 1020 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1014_1020 : Covers 1014 1020 := join 1019 (by decide +kernel) block_1014_1018 block_1020_1020
private theorem block_1022_1030 : Covers 1022 1030 :=
  restrictMap _ _ (tableMap 1022 [7,11,2,41,19,13,257,3,5]) (by decide +kernel) (by decide +kernel)
private theorem block_1014_1030 : Covers 1014 1030 := join 1021 (by decide +kernel) block_1014_1020 block_1022_1030
private theorem block_1032_1032 : Covers 1032 1032 :=
  restrictMap _ _ (tableMap 1032 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1034_1038 : Covers 1034 1038 :=
  restrictMap _ _ (tableMap 1034 [11,3,7,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1032_1038 : Covers 1032 1038 := join 1033 (by decide +kernel) block_1032_1032 block_1034_1038
private theorem block_1040_1048 : Covers 1040 1048 :=
  restrictMap _ _ (tableMap 1040 [5,347,521,7,3,11,523,349,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1032_1048 : Covers 1032 1048 := join 1039 (by decide +kernel) block_1032_1038 block_1040_1048
private theorem block_1014_1048 : Covers 1014 1048 := join 1031 (by decide +kernel) block_1014_1030 block_1032_1048
private theorem block_972_1048 : Covers 972 1048 := join 1013 (by decide +kernel) block_972_1012 block_1014_1048
private theorem block_1050_1050 : Covers 1050 1050 :=
  restrictMap _ _ (tableMap 1050 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1052_1060 : Covers 1052 1060 :=
  restrictMap _ _ (tableMap 1052 [263,13,17,5,3,7,23,353,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1050_1060 : Covers 1050 1060 := join 1051 (by decide +kernel) block_1050_1050 block_1052_1060
private theorem block_1062_1062 : Covers 1062 1062 :=
  restrictMap _ _ (tableMap 1062 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1050_1062 : Covers 1050 1062 := join 1061 (by decide +kernel) block_1050_1060 block_1062_1062
private theorem block_1064_1068 : Covers 1064 1068 :=
  restrictMap _ _ (tableMap 1064 [7,3,13,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1070_1086 : Covers 1070 1086 :=
  restrictMap _ _ (tableMap 1070 [5,17,67,29,179,43,269,359,11,13,3,23,541,19,271,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1064_1086 : Covers 1064 1086 := join 1069 (by decide +kernel) block_1064_1068 block_1070_1086
private theorem block_1088_1090 : Covers 1088 1090 :=
  restrictMap _ _ (tableMap 1088 [17,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1064_1090 : Covers 1064 1090 := join 1087 (by decide +kernel) block_1064_1086 block_1088_1090
private theorem block_1050_1090 : Covers 1050 1090 := join 1063 (by decide +kernel) block_1050_1062 block_1064_1090
private theorem block_1092_1092 : Covers 1092 1092 :=
  restrictMap _ _ (tableMap 1092 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1094_1096 : Covers 1094 1096 :=
  restrictMap _ _ (tableMap 1094 [547,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1092_1096 : Covers 1092 1096 := join 1093 (by decide +kernel) block_1092_1092 block_1094_1096
private theorem block_1098_1102 : Covers 1098 1102 :=
  restrictMap _ _ (tableMap 1098 [3,7,5,367,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1092_1102 : Covers 1092 1102 := join 1097 (by decide +kernel) block_1092_1096 block_1098_1102
private theorem block_1104_1108 : Covers 1104 1108 :=
  restrictMap _ _ (tableMap 1104 [3,5,7,41,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1110_1116 : Covers 1110 1116 :=
  restrictMap _ _ (tableMap 1110 [3,11,139,7,557,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1104_1116 : Covers 1104 1116 := join 1109 (by decide +kernel) block_1104_1108 block_1110_1116
private theorem block_1092_1116 : Covers 1092 1116 := join 1103 (by decide +kernel) block_1092_1102 block_1104_1116
private theorem block_1050_1116 : Covers 1050 1116 := join 1091 (by decide +kernel) block_1050_1090 block_1092_1116
private theorem block_972_1116 : Covers 972 1116 := join 1049 (by decide +kernel) block_972_1048 block_1050_1116
private theorem block_812_1116 : Covers 812 1116 := join 971 (by decide +kernel) block_812_970 block_972_1116
private theorem block_500_1116 : Covers 500 1116 := join 811 (by decide +kernel) block_500_810 block_812_1116
private theorem block_4_1116 : Covers 4 1116 := join 499 (by decide +kernel) block_4_498 block_500_1116
private theorem block_1118_1122 : Covers 1118 1122 :=
  restrictMap _ _ (tableMap 1118 [13,3,5,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1124_1128 : Covers 1124 1128 :=
  restrictMap _ _ (tableMap 1124 [281,3,563,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1118_1128 : Covers 1118 1128 := join 1123 (by decide +kernel) block_1118_1122 block_1124_1128
private theorem block_1130_1150 : Covers 1130 1150 :=
  restrictMap _ _ (tableMap 1130 [113,13,283,103,7,227,71,379,569,17,5,163,571,127,11,229,3,31,41,383,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1118_1150 : Covers 1118 1150 := join 1129 (by decide +kernel) block_1118_1128 block_1130_1150
private theorem block_1152_1152 : Covers 1152 1152 :=
  restrictMap _ _ (tableMap 1152 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1154_1162 : Covers 1154 1162 :=
  restrictMap _ _ (tableMap 1154 [577,7,17,13,3,19,5,43,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1152_1162 : Covers 1152 1162 := join 1153 (by decide +kernel) block_1152_1152 block_1154_1162
private theorem block_1164_1170 : Covers 1164 1170 :=
  restrictMap _ _ (tableMap 1164 [3,5,11,389,73,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1152_1170 : Covers 1152 1170 := join 1163 (by decide +kernel) block_1152_1162 block_1164_1170
private theorem block_1118_1170 : Covers 1118 1170 := join 1151 (by decide +kernel) block_1118_1150 block_1152_1170
private theorem block_1172_1180 : Covers 1172 1180 :=
  restrictMap _ _ (tableMap 1172 [293,17,587,5,3,11,19,131,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1182_1186 : Covers 1182 1186 :=
  restrictMap _ _ (tableMap 1182 [3,7,37,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1172_1186 : Covers 1172 1186 := join 1181 (by decide +kernel) block_1172_1180 block_1182_1186
private theorem block_1188_1192 : Covers 1188 1192 :=
  restrictMap _ _ (tableMap 1188 [3,29,5,397,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1172_1192 : Covers 1172 1192 := join 1187 (by decide +kernel) block_1172_1186 block_1188_1192
private theorem block_1194_1200 : Covers 1194 1200 :=
  restrictMap _ _ (tableMap 1194 [3,5,13,7,599,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1202_1212 : Covers 1202 1212 :=
  restrictMap _ _ (tableMap 1202 [601,401,7,241,3,17,151,13,5,173,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1194_1212 : Covers 1194 1212 := join 1201 (by decide +kernel) block_1194_1200 block_1202_1212
private theorem block_1214_1216 : Covers 1214 1216 :=
  restrictMap _ _ (tableMap 1214 [607,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1194_1216 : Covers 1194 1216 := join 1213 (by decide +kernel) block_1194_1212 block_1214_1216
private theorem block_1172_1216 : Covers 1172 1216 := join 1193 (by decide +kernel) block_1172_1192 block_1194_1216
private theorem block_1118_1216 : Covers 1118 1216 := join 1171 (by decide +kernel) block_1118_1170 block_1172_1216
private theorem block_1218_1222 : Covers 1218 1222 :=
  restrictMap _ _ (tableMap 1218 [3,23,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1224_1228 : Covers 1224 1228 :=
  restrictMap _ _ (tableMap 1224 [3,5,613,409,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1218_1228 : Covers 1218 1228 := join 1223 (by decide +kernel) block_1218_1222 block_1224_1228
private theorem block_1230_1230 : Covers 1230 1230 :=
  restrictMap _ _ (tableMap 1230 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1218_1230 : Covers 1218 1230 := join 1229 (by decide +kernel) block_1218_1228 block_1230_1230
private theorem block_1232_1236 : Covers 1232 1236 :=
  restrictMap _ _ (tableMap 1232 [7,3,617,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1238_1248 : Covers 1238 1248 :=
  restrictMap _ _ (tableMap 1238 [619,3,31,17,23,11,311,5,7,29,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1232_1248 : Covers 1232 1248 := join 1237 (by decide +kernel) block_1232_1236 block_1238_1248
private theorem block_1250_1258 : Covers 1250 1258 :=
  restrictMap _ _ (tableMap 1250 [5,139,313,7,3,251,157,419,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1232_1258 : Covers 1232 1258 := join 1249 (by decide +kernel) block_1232_1248 block_1250_1258
private theorem block_1218_1258 : Covers 1218 1258 := join 1231 (by decide +kernel) block_1218_1230 block_1232_1258
private theorem block_1260_1276 : Covers 1260 1276 :=
  restrictMap _ _ (tableMap 1260 [7,97,631,421,79,11,211,181,317,47,127,31,3,19,13,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1278_1278 : Covers 1278 1278 :=
  restrictMap _ _ (tableMap 1278 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1260_1278 : Covers 1260 1278 := join 1277 (by decide +kernel) block_1260_1276 block_1278_1278
private theorem block_1280_1282 : Covers 1280 1282 :=
  restrictMap _ _ (tableMap 1280 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1260_1282 : Covers 1260 1282 := join 1279 (by decide +kernel) block_1260_1278 block_1280_1282
private theorem block_1284_1288 : Covers 1284 1288 :=
  restrictMap _ _ (tableMap 1284 [3,5,643,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1290_1290 : Covers 1290 1290 :=
  restrictMap _ _ (tableMap 1290 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1284_1290 : Covers 1284 1290 := join 1289 (by decide +kernel) block_1284_1288 block_1290_1290
private theorem block_1292_1296 : Covers 1292 1296 :=
  restrictMap _ _ (tableMap 1292 [17,3,647,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1284_1296 : Covers 1284 1296 := join 1291 (by decide +kernel) block_1284_1290 block_1292_1296
private theorem block_1260_1296 : Covers 1260 1296 := join 1283 (by decide +kernel) block_1260_1282 block_1284_1296
private theorem block_1218_1296 : Covers 1218 1296 := join 1259 (by decide +kernel) block_1218_1258 block_1260_1296
private theorem block_1118_1296 : Covers 1118 1296 := join 1217 (by decide +kernel) block_1118_1216 block_1218_1296
private theorem block_1298_1300 : Covers 1298 1300 :=
  restrictMap _ _ (tableMap 1298 [11,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1302_1302 : Covers 1302 1302 :=
  restrictMap _ _ (tableMap 1302 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1298_1302 : Covers 1298 1302 := join 1301 (by decide +kernel) block_1298_1300 block_1302_1302
private theorem block_1304_1306 : Covers 1304 1306 :=
  restrictMap _ _ (tableMap 1304 [163,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1298_1306 : Covers 1298 1306 := join 1303 (by decide +kernel) block_1298_1302 block_1304_1306
private theorem block_1308_1318 : Covers 1308 1318 :=
  restrictMap _ _ (tableMap 1308 [109,11,5,19,41,13,3,263,7,439,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1320_1320 : Covers 1320 1320 :=
  restrictMap _ _ (tableMap 1320 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1308_1320 : Covers 1308 1320 := join 1319 (by decide +kernel) block_1308_1318 block_1320_1320
private theorem block_1322_1326 : Covers 1322 1326 :=
  restrictMap _ _ (tableMap 1322 [661,3,331,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1308_1326 : Covers 1308 1326 := join 1321 (by decide +kernel) block_1308_1320 block_1322_1326
private theorem block_1298_1326 : Covers 1298 1326 := join 1307 (by decide +kernel) block_1298_1306 block_1308_1326
private theorem block_1328_1360 : Covers 1328 1360 :=
  restrictMap _ _ (tableMap 1328 [83,443,19,11,37,31,23,89,167,191,223,103,67,149,61,17,7,269,673,449,337,71,5,193,13,41,677,271,3,59,97,151,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1362_1366 : Covers 1362 1366 :=
  restrictMap _ _ (tableMap 1362 [3,29,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1328_1366 : Covers 1328 1366 := join 1361 (by decide +kernel) block_1328_1360 block_1362_1366
private theorem block_1368_1372 : Covers 1368 1372 :=
  restrictMap _ _ (tableMap 1368 [3,37,5,457,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1328_1372 : Covers 1328 1372 := join 1367 (by decide +kernel) block_1328_1366 block_1368_1372
private theorem block_1374_1380 : Covers 1374 1380 :=
  restrictMap _ _ (tableMap 1374 [3,5,43,17,13,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1382_1398 : Covers 1382 1398 :=
  restrictMap _ _ (tableMap 1382 [691,461,173,277,7,19,347,463,139,13,3,199,17,5,349,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1374_1398 : Covers 1374 1398 := join 1381 (by decide +kernel) block_1374_1380 block_1382_1398
private theorem block_1400_1408 : Covers 1400 1408 :=
  restrictMap _ _ (tableMap 1400 [5,467,701,23,3,281,19,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1374_1408 : Covers 1374 1408 := join 1399 (by decide +kernel) block_1374_1398 block_1400_1408
private theorem block_1328_1408 : Covers 1328 1408 := join 1373 (by decide +kernel) block_1328_1372 block_1374_1408
private theorem block_1298_1408 : Covers 1298 1408 := join 1327 (by decide +kernel) block_1298_1326 block_1328_1408
private theorem block_1410_1422 : Covers 1410 1422 :=
  restrictMap _ _ (tableMap 1410 [3,17,353,157,7,283,59,13,709,11,5,29,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1424_1426 : Covers 1424 1426 :=
  restrictMap _ _ (tableMap 1424 [89,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1410_1426 : Covers 1410 1426 := join 1423 (by decide +kernel) block_1410_1422 block_1424_1426
private theorem block_1428_1428 : Covers 1428 1428 :=
  restrictMap _ _ (tableMap 1428 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1410_1428 : Covers 1410 1428 := join 1427 (by decide +kernel) block_1410_1426 block_1428_1428
private theorem block_1430_1432 : Covers 1430 1432 :=
  restrictMap _ _ (tableMap 1430 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1434_1438 : Covers 1434 1438 :=
  restrictMap _ _ (tableMap 1434 [3,5,359,479,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1430_1438 : Covers 1430 1438 := join 1433 (by decide +kernel) block_1430_1432 block_1434_1438
private theorem block_1440_1446 : Covers 1440 1446 :=
  restrictMap _ _ (tableMap 1440 [3,11,7,13,19,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1430_1446 : Covers 1430 1446 := join 1439 (by decide +kernel) block_1430_1438 block_1440_1446
private theorem block_1410_1446 : Covers 1410 1446 := join 1429 (by decide +kernel) block_1410_1428 block_1430_1446
private theorem block_1448_1450 : Covers 1448 1450 :=
  restrictMap _ _ (tableMap 1448 [181,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1452_1452 : Covers 1452 1452 :=
  restrictMap _ _ (tableMap 1452 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1448_1452 : Covers 1448 1452 := join 1451 (by decide +kernel) block_1448_1450 block_1452_1452
private theorem block_1454_1458 : Covers 1454 1458 :=
  restrictMap _ _ (tableMap 1454 [727,3,7,31,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1448_1458 : Covers 1448 1458 := join 1453 (by decide +kernel) block_1448_1452 block_1454_1458
private theorem block_1460_1470 : Covers 1460 1470 :=
  restrictMap _ _ (tableMap 1460 [5,487,17,7,3,293,733,163,367,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1472_1480 : Covers 1472 1480 :=
  restrictMap _ _ (tableMap 1472 [23,491,11,5,3,7,739,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1460_1480 : Covers 1460 1480 := join 1471 (by decide +kernel) block_1460_1470 block_1472_1480
private theorem block_1448_1480 : Covers 1448 1480 := join 1459 (by decide +kernel) block_1448_1458 block_1460_1480
private theorem block_1410_1480 : Covers 1410 1480 := join 1447 (by decide +kernel) block_1410_1446 block_1448_1480
private theorem block_1298_1480 : Covers 1298 1480 := join 1409 (by decide +kernel) block_1298_1408 block_1410_1480
private theorem block_1118_1480 : Covers 1118 1480 := join 1297 (by decide +kernel) block_1118_1296 block_1298_1480
private theorem block_1482_1482 : Covers 1482 1482 :=
  restrictMap _ _ (tableMap 1482 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1484_1486 : Covers 1484 1486 :=
  restrictMap _ _ (tableMap 1484 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1482_1486 : Covers 1482 1486 := join 1483 (by decide +kernel) block_1482_1482 block_1484_1486
private theorem block_1488_1488 : Covers 1488 1488 :=
  restrictMap _ _ (tableMap 1488 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1482_1488 : Covers 1482 1488 := join 1487 (by decide +kernel) block_1482_1486 block_1488_1488
private theorem block_1490_1492 : Covers 1490 1492 :=
  restrictMap _ _ (tableMap 1490 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1494_1498 : Covers 1494 1498 :=
  restrictMap _ _ (tableMap 1494 [3,5,11,499,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1490_1498 : Covers 1490 1498 := join 1493 (by decide +kernel) block_1490_1492 block_1494_1498
private theorem block_1500_1510 : Covers 1500 1510 :=
  restrictMap _ _ (tableMap 1500 [5,19,751,167,47,7,3,11,13,503,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1490_1510 : Covers 1490 1510 := join 1499 (by decide +kernel) block_1490_1498 block_1500_1510
private theorem block_1482_1510 : Covers 1482 1510 := join 1489 (by decide +kernel) block_1482_1488 block_1490_1510
private theorem block_1512_1522 : Covers 1512 1522 :=
  restrictMap _ _ (tableMap 1512 [7,17,757,101,379,37,3,31,5,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1524_1530 : Covers 1524 1530 :=
  restrictMap _ _ (tableMap 1524 [3,5,7,509,191,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1512_1530 : Covers 1512 1530 := join 1523 (by decide +kernel) block_1512_1522 block_1524_1530
private theorem block_1532_1542 : Covers 1532 1542 :=
  restrictMap _ _ (tableMap 1532 [383,7,13,307,3,29,769,19,5,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1512_1542 : Covers 1512 1542 := join 1531 (by decide +kernel) block_1512_1530 block_1532_1542
private theorem block_1544_1548 : Covers 1544 1548 :=
  restrictMap _ _ (tableMap 1544 [193,3,773,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1550_1552 : Covers 1550 1552 :=
  restrictMap _ _ (tableMap 1550 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1544_1552 : Covers 1544 1552 := join 1549 (by decide +kernel) block_1544_1548 block_1550_1552
private theorem block_1554_1558 : Covers 1554 1558 :=
  restrictMap _ _ (tableMap 1554 [3,5,389,173,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1544_1558 : Covers 1544 1558 := join 1553 (by decide +kernel) block_1544_1552 block_1554_1558
private theorem block_1512_1558 : Covers 1512 1558 := join 1543 (by decide +kernel) block_1512_1542 block_1544_1558
private theorem block_1482_1558 : Covers 1482 1558 := join 1511 (by decide +kernel) block_1482_1510 block_1512_1558
private theorem block_1560_1566 : Covers 1560 1566 :=
  restrictMap _ _ (tableMap 1560 [3,7,11,521,17,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1568_1570 : Covers 1568 1570 :=
  restrictMap _ _ (tableMap 1568 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1560_1570 : Covers 1560 1570 := join 1567 (by decide +kernel) block_1560_1566 block_1568_1570
private theorem block_1572_1578 : Covers 1572 1578 :=
  restrictMap _ _ (tableMap 1572 [3,11,787,5,197,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1560_1578 : Covers 1560 1578 := join 1571 (by decide +kernel) block_1560_1570 block_1572_1578
private theorem block_1580_1582 : Covers 1580 1582 :=
  restrictMap _ _ (tableMap 1580 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1584_1596 : Covers 1584 1596 :=
  restrictMap _ _ (tableMap 1584 [11,317,13,23,397,7,3,37,199,59,797,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1580_1596 : Covers 1580 1596 := join 1583 (by decide +kernel) block_1580_1582 block_1584_1596
private theorem block_1598_1600 : Covers 1598 1600 :=
  restrictMap _ _ (tableMap 1598 [17,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1580_1600 : Covers 1580 1600 := join 1597 (by decide +kernel) block_1580_1596 block_1598_1600
private theorem block_1560_1600 : Covers 1560 1600 := join 1579 (by decide +kernel) block_1560_1578 block_1580_1600
private theorem block_1602_1606 : Covers 1602 1606 :=
  restrictMap _ _ (tableMap 1602 [3,7,401,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1608_1608 : Covers 1608 1608 :=
  restrictMap _ _ (tableMap 1608 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1602_1608 : Covers 1602 1608 := join 1607 (by decide +kernel) block_1602_1606 block_1608_1608
private theorem block_1610_1612 : Covers 1610 1612 :=
  restrictMap _ _ (tableMap 1610 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1602_1612 : Covers 1602 1612 := join 1609 (by decide +kernel) block_1602_1608 block_1610_1612
private theorem block_1614_1618 : Covers 1614 1618 :=
  restrictMap _ _ (tableMap 1614 [3,5,101,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1620_1620 : Covers 1620 1620 :=
  restrictMap _ _ (tableMap 1620 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1614_1620 : Covers 1614 1620 := join 1619 (by decide +kernel) block_1614_1618 block_1620_1620
private theorem block_1602_1620 : Covers 1602 1620 := join 1613 (by decide +kernel) block_1602_1612 block_1614_1620
private theorem block_1560_1620 : Covers 1560 1620 := join 1601 (by decide +kernel) block_1560_1600 block_1602_1620
private theorem block_1482_1620 : Covers 1482 1620 := join 1559 (by decide +kernel) block_1482_1558 block_1560_1620
private theorem block_1622_1626 : Covers 1622 1626 :=
  restrictMap _ _ (tableMap 1622 [811,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1628_1636 : Covers 1628 1636 :=
  restrictMap _ _ (tableMap 1628 [11,181,163,7,3,23,19,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1622_1636 : Covers 1622 1636 := join 1627 (by decide +kernel) block_1622_1626 block_1628_1636
private theorem block_1638_1656 : Covers 1638 1656 :=
  restrictMap _ _ (tableMap 1638 [13,11,41,547,821,31,137,5,823,61,103,17,3,127,7,19,827,331,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1622_1656 : Covers 1622 1656 := join 1637 (by decide +kernel) block_1622_1636 block_1638_1656
private theorem block_1658_1662 : Covers 1658 1662 :=
  restrictMap _ _ (tableMap 1658 [829,3,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1664_1666 : Covers 1664 1666 :=
  restrictMap _ _ (tableMap 1664 [13,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1658_1666 : Covers 1658 1666 := join 1663 (by decide +kernel) block_1658_1662 block_1664_1666
private theorem block_1668_1668 : Covers 1668 1668 :=
  restrictMap _ _ (tableMap 1668 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1658_1668 : Covers 1658 1668 := join 1667 (by decide +kernel) block_1658_1666 block_1668_1668
private theorem block_1622_1668 : Covers 1622 1668 := join 1657 (by decide +kernel) block_1622_1656 block_1658_1668
private theorem block_1670_1692 : Covers 1670 1692 :=
  restrictMap _ _ (tableMap 1670 [167,557,11,239,31,67,419,43,839,23,5,41,29,3,421,337,281,7,211,563,13,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1694_1696 : Covers 1694 1696 :=
  restrictMap _ _ (tableMap 1694 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1670_1696 : Covers 1670 1696 := join 1693 (by decide +kernel) block_1670_1692 block_1694_1696
private theorem block_1698_1698 : Covers 1698 1698 :=
  restrictMap _ _ (tableMap 1698 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1670_1698 : Covers 1670 1698 := join 1697 (by decide +kernel) block_1670_1696 block_1698_1698
private theorem block_1700_1708 : Covers 1700 1708 :=
  restrictMap _ _ (tableMap 1700 [5,7,23,13,3,11,853,569,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1710_1720 : Covers 1710 1720 :=
  restrictMap _ _ (tableMap 1710 [5,29,107,571,857,7,3,17,859,191,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1700_1720 : Covers 1700 1720 := join 1709 (by decide +kernel) block_1700_1708 block_1710_1720
private theorem block_1722_1722 : Covers 1722 1722 :=
  restrictMap _ _ (tableMap 1722 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1700_1722 : Covers 1700 1722 := join 1721 (by decide +kernel) block_1700_1720 block_1722_1722
private theorem block_1670_1722 : Covers 1670 1722 := join 1699 (by decide +kernel) block_1670_1698 block_1700_1722
private theorem block_1622_1722 : Covers 1622 1722 := join 1669 (by decide +kernel) block_1622_1668 block_1670_1722
private theorem block_1724_1732 : Covers 1724 1732 :=
  restrictMap _ _ (tableMap 1724 [431,23,863,11,3,7,5,577,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1734_1740 : Covers 1734 1740 :=
  restrictMap _ _ (tableMap 1734 [3,5,7,193,11,37,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1724_1740 : Covers 1724 1740 := join 1733 (by decide +kernel) block_1724_1732 block_1734_1740
private theorem block_1742_1746 : Covers 1742 1746 :=
  restrictMap _ _ (tableMap 1742 [13,3,109,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1724_1746 : Covers 1724 1746 := join 1741 (by decide +kernel) block_1724_1740 block_1742_1746
private theorem block_1748_1752 : Covers 1748 1752 :=
  restrictMap _ _ (tableMap 1748 [19,3,5,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1754_1758 : Covers 1754 1758 :=
  restrictMap _ _ (tableMap 1754 [877,3,439,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1748_1758 : Covers 1748 1758 := join 1753 (by decide +kernel) block_1748_1752 block_1754_1758
private theorem block_1760_1776 : Covers 1760 1776 :=
  restrictMap _ _ (tableMap 1760 [5,587,881,41,7,353,883,19,13,29,3,11,443,197,887,71,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1748_1776 : Covers 1748 1776 := join 1759 (by decide +kernel) block_1748_1758 block_1760_1776
private theorem block_1724_1776 : Covers 1724 1776 := join 1747 (by decide +kernel) block_1724_1746 block_1748_1776
private theorem block_1778_1782 : Covers 1778 1782 :=
  restrictMap _ _ (tableMap 1778 [7,3,5,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1784_1786 : Covers 1784 1786 :=
  restrictMap _ _ (tableMap 1784 [223,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1778_1786 : Covers 1778 1786 := join 1783 (by decide +kernel) block_1778_1782 block_1784_1786
private theorem block_1788_1788 : Covers 1788 1788 :=
  restrictMap _ _ (tableMap 1788 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1778_1788 : Covers 1778 1788 := join 1787 (by decide +kernel) block_1778_1786 block_1788_1788
private theorem block_1790_1800 : Covers 1790 1800 :=
  restrictMap _ _ (tableMap 1790 [5,199,7,11,3,359,449,599,29,257,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1802_1810 : Covers 1802 1810 :=
  restrictMap _ _ (tableMap 1802 [17,601,11,5,3,13,113,67,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1790_1810 : Covers 1790 1810 := join 1801 (by decide +kernel) block_1790_1800 block_1802_1810
private theorem block_1778_1810 : Covers 1778 1810 := join 1789 (by decide +kernel) block_1778_1788 block_1790_1810
private theorem block_1724_1810 : Covers 1724 1810 := join 1777 (by decide +kernel) block_1724_1776 block_1778_1810
private theorem block_1622_1810 : Covers 1622 1810 := join 1723 (by decide +kernel) block_1622_1722 block_1724_1810
private theorem block_1482_1810 : Covers 1482 1810 := join 1621 (by decide +kernel) block_1482_1620 block_1622_1810
private theorem block_1118_1810 : Covers 1118 1810 := join 1481 (by decide +kernel) block_1118_1480 block_1482_1810
private theorem block_1812_1822 : Covers 1812 1822 :=
  restrictMap _ _ (tableMap 1812 [151,7,907,11,227,23,3,17,5,607,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1824_1830 : Covers 1824 1830 :=
  restrictMap _ _ (tableMap 1824 [3,5,11,7,457,31,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1812_1830 : Covers 1812 1830 := join 1823 (by decide +kernel) block_1812_1822 block_1824_1830
private theorem block_1832_1846 : Covers 1832 1846 :=
  restrictMap _ _ (tableMap 1832 [229,13,7,367,17,11,919,613,23,263,3,19,461,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1812_1846 : Covers 1812 1846 := join 1831 (by decide +kernel) block_1812_1830 block_1832_1846
private theorem block_1848_1860 : Covers 1848 1860 :=
  restrictMap _ _ (tableMap 1848 [3,43,5,617,463,17,103,7,29,619,929,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1862_1866 : Covers 1862 1866 :=
  restrictMap _ _ (tableMap 1862 [7,3,233,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1848_1866 : Covers 1848 1866 := join 1861 (by decide +kernel) block_1848_1860 block_1862_1866
private theorem block_1868_1870 : Covers 1868 1870 :=
  restrictMap _ _ (tableMap 1868 [467,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1848_1870 : Covers 1848 1870 := join 1867 (by decide +kernel) block_1848_1866 block_1868_1870
private theorem block_1812_1870 : Covers 1812 1870 := join 1847 (by decide +kernel) block_1812_1846 block_1848_1870
private theorem block_1872_1872 : Covers 1872 1872 :=
  restrictMap _ _ (tableMap 1872 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1874_1876 : Covers 1874 1876 :=
  restrictMap _ _ (tableMap 1874 [937,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1872_1876 : Covers 1872 1876 := join 1873 (by decide +kernel) block_1872_1872 block_1874_1876
private theorem block_1878_1878 : Covers 1878 1878 :=
  restrictMap _ _ (tableMap 1878 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1872_1878 : Covers 1872 1878 := join 1877 (by decide +kernel) block_1872_1876 block_1878_1878
private theorem block_1880_1888 : Covers 1880 1888 :=
  restrictMap _ _ (tableMap 1880 [5,11,941,7,3,13,23,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1890_1900 : Covers 1890 1900 :=
  restrictMap _ _ (tableMap 1890 [5,31,11,631,947,379,3,7,13,211,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1880_1900 : Covers 1880 1900 := join 1889 (by decide +kernel) block_1880_1888 block_1890_1900
private theorem block_1902_1906 : Covers 1902 1906 :=
  restrictMap _ _ (tableMap 1902 [3,11,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1880_1906 : Covers 1880 1906 := join 1901 (by decide +kernel) block_1880_1900 block_1902_1906
private theorem block_1872_1906 : Covers 1872 1906 := join 1879 (by decide +kernel) block_1872_1878 block_1880_1906
private theorem block_1812_1906 : Covers 1812 1906 := join 1871 (by decide +kernel) block_1812_1870 block_1872_1906
private theorem block_1908_1912 : Covers 1908 1912 :=
  restrictMap _ _ (tableMap 1908 [3,23,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1914_1930 : Covers 1914 1930 :=
  restrictMap _ _ (tableMap 1914 [11,383,479,71,137,19,5,17,31,641,13,7,3,41,241,643,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1908_1930 : Covers 1908 1930 := join 1913 (by decide +kernel) block_1908_1912 block_1914_1930
private theorem block_1932_1932 : Covers 1932 1932 :=
  restrictMap _ _ (tableMap 1932 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1908_1932 : Covers 1908 1932 := join 1931 (by decide +kernel) block_1908_1930 block_1932_1932
private theorem block_1934_1948 : Covers 1934 1948 :=
  restrictMap _ _ (tableMap 1934 [967,43,11,13,17,277,5,647,971,29,3,389,7,59,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1950_1950 : Covers 1950 1950 :=
  restrictMap _ _ (tableMap 1950 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1934_1950 : Covers 1934 1950 := join 1949 (by decide +kernel) block_1934_1948 block_1950_1950
private theorem block_1952_1972 : Covers 1952 1972 :=
  restrictMap _ _ (tableMap 1952 [61,31,977,17,163,19,11,653,7,37,109,13,491,131,983,281,3,179,5,73,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1934_1972 : Covers 1934 1972 := join 1951 (by decide +kernel) block_1934_1950 block_1952_1972
private theorem block_1908_1972 : Covers 1908 1972 := join 1933 (by decide +kernel) block_1908_1932 block_1934_1972
private theorem block_1974_1978 : Covers 1974 1978 :=
  restrictMap _ _ (tableMap 1974 [3,5,13,659,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1980_1986 : Covers 1980 1986 :=
  restrictMap _ _ (tableMap 1980 [3,7,991,661,31,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1974_1986 : Covers 1974 1986 := join 1979 (by decide +kernel) block_1974_1978 block_1980_1986
private theorem block_1988_1992 : Covers 1988 1992 :=
  restrictMap _ _ (tableMap 1988 [7,3,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1974_1992 : Covers 1974 1992 := join 1987 (by decide +kernel) block_1974_1986 block_1988_1992
private theorem block_1994_1996 : Covers 1994 1996 :=
  restrictMap _ _ (tableMap 1994 [997,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1998_1998 : Covers 1998 1998 :=
  restrictMap _ _ (tableMap 1998 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1994_1998 : Covers 1994 1998 := join 1997 (by decide +kernel) block_1994_1996 block_1998_1998
private theorem block_1974_1998 : Covers 1974 1998 := join 1993 (by decide +kernel) block_1974_1992 block_1994_1998
private theorem block_1908_1998 : Covers 1908 1998 := join 1973 (by decide +kernel) block_1908_1972 block_1974_1998
private theorem block_1812_1998 : Covers 1812 1998 := join 1907 (by decide +kernel) block_1812_1906 block_1908_1998
private theorem block_2000_2002 : Covers 2000 2002 :=
  restrictMap _ _ (tableMap 2000 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2004_2010 : Covers 2004 2010 :=
  restrictMap _ _ (tableMap 2004 [3,5,17,223,251,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2000_2010 : Covers 2000 2010 := join 2003 (by decide +kernel) block_2000_2002 block_2004_2010
private theorem block_2012_2016 : Covers 2012 2016 :=
  restrictMap _ _ (tableMap 2012 [503,3,19,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2000_2016 : Covers 2000 2016 := join 2011 (by decide +kernel) block_2000_2010 block_2012_2016
private theorem block_2018_2026 : Covers 2018 2026 :=
  restrictMap _ _ (tableMap 2018 [1009,673,101,43,3,7,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2028_2028 : Covers 2028 2028 :=
  restrictMap _ _ (tableMap 2028 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2018_2028 : Covers 2018 2028 := join 2027 (by decide +kernel) block_2018_2026 block_2028_2028
private theorem block_2030_2038 : Covers 2030 2038 :=
  restrictMap _ _ (tableMap 2030 [5,677,127,19,3,11,509,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2018_2038 : Covers 2018 2038 := join 2029 (by decide +kernel) block_2018_2028 block_2030_2038
private theorem block_2000_2038 : Covers 2000 2038 := join 2017 (by decide +kernel) block_2000_2016 block_2018_2038
private theorem block_2040_2052 : Covers 2040 2052 :=
  restrictMap _ _ (tableMap 2040 [5,13,1021,227,73,409,11,23,2,683,41,7,3]) (by decide +kernel) (by decide +kernel)
private theorem block_2054_2062 : Covers 2054 2062 :=
  restrictMap _ _ (tableMap 2054 [13,137,257,11,3,29,5,229,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2040_2062 : Covers 2040 2062 := join 2053 (by decide +kernel) block_2040_2052 block_2054_2062
private theorem block_2064_2068 : Covers 2064 2068 :=
  restrictMap _ _ (tableMap 2064 [3,5,1033,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2040_2068 : Covers 2040 2068 := join 2063 (by decide +kernel) block_2040_2062 block_2064_2068
private theorem block_2070_2080 : Covers 2070 2080 :=
  restrictMap _ _ (tableMap 2070 [5,19,37,691,17,83,3,31,1039,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2082_2082 : Covers 2082 2082 :=
  restrictMap _ _ (tableMap 2082 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2070_2082 : Covers 2070 2082 := join 2081 (by decide +kernel) block_2070_2080 block_2082_2082
private theorem block_2084_2086 : Covers 2084 2086 :=
  restrictMap _ _ (tableMap 2084 [521,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2070_2086 : Covers 2070 2086 := join 2083 (by decide +kernel) block_2070_2082 block_2084_2086
private theorem block_2040_2086 : Covers 2040 2086 := join 2069 (by decide +kernel) block_2040_2068 block_2070_2086
private theorem block_2000_2086 : Covers 2000 2086 := join 2039 (by decide +kernel) block_2000_2038 block_2040_2086
private theorem block_2088_2088 : Covers 2088 2088 :=
  restrictMap _ _ (tableMap 2088 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2090_2098 : Covers 2090 2098 :=
  restrictMap _ _ (tableMap 2090 [5,17,523,7,3,419,131,233,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2088_2098 : Covers 2088 2098 := join 2089 (by decide +kernel) block_2088_2088 block_2090_2098
private theorem block_2100_2110 : Covers 2100 2110 :=
  restrictMap _ _ (tableMap 2100 [5,11,1051,701,263,421,3,7,17,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2088_2110 : Covers 2088 2110 := join 2099 (by decide +kernel) block_2088_2098 block_2100_2110
private theorem block_2112_2112 : Covers 2112 2112 :=
  restrictMap _ _ (tableMap 2112 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2114_2128 : Covers 2114 2128 :=
  restrictMap _ _ (tableMap 2114 [151,47,23,29,353,13,5,7,1061,11,3,17,1063,709,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2112_2128 : Covers 2112 2128 := join 2113 (by decide +kernel) block_2112_2112 block_2114_2128
private theorem block_2130_2130 : Covers 2130 2130 :=
  restrictMap _ _ (tableMap 2130 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2112_2130 : Covers 2112 2130 := join 2129 (by decide +kernel) block_2112_2128 block_2130_2130
private theorem block_2088_2130 : Covers 2088 2130 := join 2111 (by decide +kernel) block_2088_2110 block_2112_2130
private theorem block_2132_2136 : Covers 2132 2136 :=
  restrictMap _ _ (tableMap 2132 [13,3,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2138_2140 : Covers 2138 2140 :=
  restrictMap _ _ (tableMap 2138 [1069,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2132_2140 : Covers 2132 2140 := join 2137 (by decide +kernel) block_2132_2136 block_2138_2140
private theorem block_2142_2142 : Covers 2142 2142 :=
  restrictMap _ _ (tableMap 2142 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2132_2142 : Covers 2132 2142 := join 2141 (by decide +kernel) block_2132_2140 block_2142_2142
private theorem block_2144_2152 : Covers 2144 2152 :=
  restrictMap _ _ (tableMap 2144 [67,11,29,19,3,7,5,239,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2154_2160 : Covers 2154 2160 :=
  restrictMap _ _ (tableMap 2154 [3,5,7,719,13,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2144_2160 : Covers 2144 2160 := join 2153 (by decide +kernel) block_2144_2152 block_2154_2160
private theorem block_2132_2160 : Covers 2132 2160 := join 2143 (by decide +kernel) block_2132_2142 block_2144_2160
private theorem block_2088_2160 : Covers 2088 2160 := join 2131 (by decide +kernel) block_2088_2130 block_2132_2160
private theorem block_2000_2160 : Covers 2000 2160 := join 2087 (by decide +kernel) block_2000_2086 block_2088_2160
private theorem block_1812_2160 : Covers 1812 2160 := join 1999 (by decide +kernel) block_1812_1998 block_2000_2160
private theorem block_2162_2178 : Covers 2162 2178 :=
  restrictMap _ _ (tableMap 2162 [23,103,541,433,19,11,271,241,5,13,181,41,1087,3,17,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2180_2202 : Covers 2180 2202 :=
  restrictMap _ _ (tableMap 2180 [109,727,1091,37,7,19,1093,3,547,11,73,313,137,17,1097,439,61,13,157,733,5,31,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2162_2202 : Covers 2162 2202 := join 2179 (by decide +kernel) block_2162_2178 block_2180_2202
private theorem block_2204_2206 : Covers 2204 2206 :=
  restrictMap _ _ (tableMap 2204 [19,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2162_2206 : Covers 2162 2206 := join 2203 (by decide +kernel) block_2162_2202 block_2204_2206
private theorem block_2208_2212 : Covers 2208 2212 :=
  restrictMap _ _ (tableMap 2208 [3,47,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2214_2220 : Covers 2214 2220 :=
  restrictMap _ _ (tableMap 2214 [3,5,277,739,1109,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2208_2220 : Covers 2208 2220 := join 2213 (by decide +kernel) block_2208_2212 block_2214_2220
private theorem block_2222_2236 : Covers 2222 2236 :=
  restrictMap _ _ (tableMap 2222 [101,13,139,89,7,17,557,743,223,23,3,11,1117,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2208_2236 : Covers 2208 2236 := join 2221 (by decide +kernel) block_2208_2220 block_2222_2236
private theorem block_2162_2236 : Covers 2162 2236 := join 2207 (by decide +kernel) block_2162_2206 block_2208_2236
private theorem block_2238_2238 : Covers 2238 2238 :=
  restrictMap _ _ (tableMap 2238 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2240_2242 : Covers 2240 2242 :=
  restrictMap _ _ (tableMap 2240 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2238_2242 : Covers 2238 2242 := join 2239 (by decide +kernel) block_2238_2238 block_2240_2242
private theorem block_2244_2250 : Covers 2244 2250 :=
  restrictMap _ _ (tableMap 2244 [3,5,1123,7,281,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2238_2250 : Covers 2238 2250 := join 2243 (by decide +kernel) block_2238_2242 block_2244_2250
private theorem block_2252_2266 : Covers 2252 2266 :=
  restrictMap _ _ (tableMap 2252 [563,751,7,11,47,37,1129,251,113,17,3,31,283,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2268_2268 : Covers 2268 2268 :=
  restrictMap _ _ (tableMap 2268 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2252_2268 : Covers 2252 2268 := join 2267 (by decide +kernel) block_2252_2266 block_2268_2268
private theorem block_2270_2272 : Covers 2270 2272 :=
  restrictMap _ _ (tableMap 2270 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2252_2272 : Covers 2252 2272 := join 2269 (by decide +kernel) block_2252_2268 block_2270_2272
private theorem block_2238_2272 : Covers 2238 2272 := join 2251 (by decide +kernel) block_2238_2250 block_2252_2272
private theorem block_2162_2272 : Covers 2162 2272 := join 2237 (by decide +kernel) block_2162_2236 block_2238_2272
private theorem block_2274_2280 : Covers 2274 2280 :=
  restrictMap _ _ (tableMap 2274 [3,5,569,11,17,43,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2282_2286 : Covers 2282 2286 :=
  restrictMap _ _ (tableMap 2282 [7,3,571,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2274_2286 : Covers 2274 2286 := join 2281 (by decide +kernel) block_2274_2280 block_2282_2286
private theorem block_2288_2292 : Covers 2288 2292 :=
  restrictMap _ _ (tableMap 2288 [11,3,5,29,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2274_2292 : Covers 2274 2292 := join 2287 (by decide +kernel) block_2274_2286 block_2288_2292
private theorem block_2294_2296 : Covers 2294 2296 :=
  restrictMap _ _ (tableMap 2294 [31,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2298_2308 : Covers 2298 2308 :=
  restrictMap _ _ (tableMap 2298 [383,11,5,13,1151,7,3,461,1153,769,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2294_2308 : Covers 2294 2308 := join 2297 (by decide +kernel) block_2294_2296 block_2298_2308
private theorem block_2310_2310 : Covers 2310 2310 :=
  restrictMap _ _ (tableMap 2310 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2294_2310 : Covers 2294 2310 := join 2309 (by decide +kernel) block_2294_2308 block_2310_2310
private theorem block_2274_2310 : Covers 2274 2310 := join 2293 (by decide +kernel) block_2274_2292 block_2294_2310
private theorem block_2312_2332 : Covers 2312 2332 :=
  restrictMap _ _ (tableMap 2312 [17,257,13,463,193,331,19,773,29,11,43,23,83,31,1163,179,3,137,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2334_2338 : Covers 2334 2338 :=
  restrictMap _ _ (tableMap 2334 [3,5,73,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2312_2338 : Covers 2312 2338 := join 2333 (by decide +kernel) block_2312_2332 block_2334_2338
private theorem block_2340_2340 : Covers 2340 2340 :=
  restrictMap _ _ (tableMap 2340 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2312_2340 : Covers 2312 2340 := join 2339 (by decide +kernel) block_2312_2338 block_2340_2340
private theorem block_2342_2346 : Covers 2342 2346 :=
  restrictMap _ _ (tableMap 2342 [1171,3,293,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2348_2350 : Covers 2348 2350 :=
  restrictMap _ _ (tableMap 2348 [587,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2342_2350 : Covers 2342 2350 := join 2347 (by decide +kernel) block_2342_2346 block_2348_2350
private theorem block_2312_2350 : Covers 2312 2350 := join 2341 (by decide +kernel) block_2312_2340 block_2342_2350
private theorem block_2274_2350 : Covers 2274 2350 := join 2311 (by decide +kernel) block_2274_2310 block_2312_2350
private theorem block_2162_2350 : Covers 2162 2350 := join 2273 (by decide +kernel) block_2162_2272 block_2274_2350
private theorem block_2352_2356 : Covers 2352 2356 :=
  restrictMap _ _ (tableMap 2352 [3,13,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2358_2370 : Covers 2358 2370 :=
  restrictMap _ _ (tableMap 2358 [131,337,5,787,1181,17,3,11,7,263,37,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2352_2370 : Covers 2352 2370 := join 2357 (by decide +kernel) block_2352_2356 block_2358_2370
private theorem block_2372_2376 : Covers 2372 2376 :=
  restrictMap _ _ (tableMap 2372 [593,3,1187,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2352_2376 : Covers 2352 2376 := join 2371 (by decide +kernel) block_2352_2370 block_2372_2376
private theorem block_2378_2380 : Covers 2378 2380 :=
  restrictMap _ _ (tableMap 2378 [29,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2382_2382 : Covers 2382 2382 :=
  restrictMap _ _ (tableMap 2382 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2378_2382 : Covers 2378 2382 := join 2381 (by decide +kernel) block_2378_2380 block_2382_2382
private theorem block_2384_2388 : Covers 2384 2388 :=
  restrictMap _ _ (tableMap 2384 [149,3,1193,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2378_2388 : Covers 2378 2388 := join 2383 (by decide +kernel) block_2378_2382 block_2384_2388
private theorem block_2352_2388 : Covers 2352 2388 := join 2377 (by decide +kernel) block_2352_2376 block_2378_2388
private theorem block_2390_2392 : Covers 2390 2392 :=
  restrictMap _ _ (tableMap 2390 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2394_2398 : Covers 2394 2398 :=
  restrictMap _ _ (tableMap 2394 [3,5,599,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2390_2398 : Covers 2390 2398 := join 2393 (by decide +kernel) block_2390_2392 block_2394_2398
private theorem block_2400_2410 : Covers 2400 2410 :=
  restrictMap _ _ (tableMap 2400 [5,7,1201,89,601,13,3,29,43,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2390_2410 : Covers 2390 2410 := join 2399 (by decide +kernel) block_2390_2398 block_2400_2410
private theorem block_2412_2416 : Covers 2412 2416 :=
  restrictMap _ _ (tableMap 2412 [3,19,17,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2418_2422 : Covers 2418 2422 :=
  restrictMap _ _ (tableMap 2418 [3,41,5,269,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2412_2422 : Covers 2412 2422 := join 2417 (by decide +kernel) block_2412_2416 block_2418_2422
private theorem block_2424_2436 : Covers 2424 2436 :=
  restrictMap _ _ (tableMap 2424 [101,97,1213,809,607,7,3,11,19,811,1217,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2412_2436 : Covers 2412 2436 := join 2423 (by decide +kernel) block_2412_2422 block_2424_2436
private theorem block_2390_2436 : Covers 2390 2436 := join 2411 (by decide +kernel) block_2390_2410 block_2412_2436
private theorem block_2352_2436 : Covers 2352 2436 := join 2389 (by decide +kernel) block_2352_2388 block_2390_2436
private theorem block_2438_2440 : Covers 2438 2440 :=
  restrictMap _ _ (tableMap 2438 [23,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2442_2446 : Covers 2442 2446 :=
  restrictMap _ _ (tableMap 2442 [3,7,13,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2438_2446 : Covers 2438 2446 := join 2441 (by decide +kernel) block_2438_2440 block_2442_2446
private theorem block_2448_2458 : Covers 2448 2458 :=
  restrictMap _ _ (tableMap 2448 [17,31,5,19,613,11,3,491,307,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2438_2458 : Covers 2438 2458 := join 2447 (by decide +kernel) block_2438_2446 block_2448_2458
private theorem block_2460_2466 : Covers 2460 2466 :=
  restrictMap _ _ (tableMap 2460 [3,23,1231,821,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2468_2472 : Covers 2468 2472 :=
  restrictMap _ _ (tableMap 2468 [617,3,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2460_2472 : Covers 2460 2472 := join 2467 (by decide +kernel) block_2460_2466 block_2468_2472
private theorem block_2474_2476 : Covers 2474 2476 :=
  restrictMap _ _ (tableMap 2474 [1237,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2460_2476 : Covers 2460 2476 := join 2473 (by decide +kernel) block_2460_2472 block_2474_2476
private theorem block_2438_2476 : Covers 2438 2476 := join 2459 (by decide +kernel) block_2438_2458 block_2460_2476
private theorem block_2478_2502 : Covers 2478 2502 :=
  restrictMap _ _ (tableMap 2478 [59,37,31,827,17,191,23,7,11,829,311,19,83,47,89,277,29,499,13,227,1249,3,5,41,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2504_2520 : Covers 2504 2520 :=
  restrictMap _ _ (tableMap 2504 [313,167,7,23,3,13,5,31,157,359,419,503,17,839,1259,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2478_2520 : Covers 2478 2520 := join 2503 (by decide +kernel) block_2478_2502 block_2504_2520
private theorem block_2522_2530 : Covers 2522 2530 :=
  restrictMap _ _ (tableMap 2522 [13,29,631,5,3,7,79,281,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2478_2530 : Covers 2478 2530 := join 2521 (by decide +kernel) block_2478_2520 block_2522_2530
private theorem block_2532_2538 : Covers 2532 2538 :=
  restrictMap _ _ (tableMap 2532 [3,17,7,5,317,43,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2540_2540 : Covers 2540 2540 :=
  restrictMap _ _ (tableMap 2540 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2532_2540 : Covers 2532 2540 := join 2539 (by decide +kernel) block_2532_2538 block_2540_2540
private theorem block_2478_2540 : Covers 2478 2540 := join 2531 (by decide +kernel) block_2478_2530 block_2532_2540
private theorem block_2438_2540 : Covers 2438 2540 := join 2477 (by decide +kernel) block_2438_2476 block_2478_2540
private theorem block_2352_2540 : Covers 2352 2540 := join 2437 (by decide +kernel) block_2352_2436 block_2438_2540
private theorem block_2162_2540 : Covers 2162 2540 := join 2351 (by decide +kernel) block_2162_2350 block_2352_2540
private theorem block_1812_2540 : Covers 1812 2540 := join 2161 (by decide +kernel) block_1812_2160 block_2162_2540
private theorem block_1118_2540 : Covers 1118 2540 := join 1811 (by decide +kernel) block_1118_1810 block_1812_2540
private theorem block_4_2540 : Covers 4 2540 := join 1117 (by decide +kernel) block_4_1116 block_1118_2540
private def ppow (p : ℕ) : ℕ := p ^ ((2520 : ℕ).factorization p + 1)

private theorem ppow_large (p : ℕ) (hp : p.Prime) : 11 ≤ ppow p := by
  by_cases h : 11 ≤ p
  · apply h.trans
    unfold ppow
    exact Nat.le_self_pow (by omega) _
  · have hu : p ≤ 10 := by omega
    interval_cases p <;> first | exact absurd hp (by decide +kernel) | decide +kernel

private theorem large_witness {m : ℕ} (hm : 2520 < m) :
    ∃ p : ℕ, p.Prime ∧ ppow p ∣ m := by
  have hm0 : m ≠ 0 := by omega
  have nd : ¬m ∣ 2520 := fun hd => (not_le.mpr hm) (Nat.le_of_dvd (by decide) hd)
  have bad : ¬ ∀ p, m.factorization p ≤ (2520 : ℕ).factorization p := fun h =>
    nd ((Nat.factorization_le_iff_dvd hm0 (by decide)).mp h)
  push_neg at bad
  obtain ⟨p,hp⟩ := bad
  have prime : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime m h] at hp
    omega
  exact ⟨p, prime, (prime.pow_dvd_iff_le_factorization hm0).mpr (by omega)⟩

private theorem small_from_cover (cover : Covers 4 2540) : B21GrimmElementarySmallKBound 11 := by
  intro n k hk hkr comp
  have hkle : k ≤ 11 := by exact_mod_cast hkr
  by_cases hn : n ≤ 2520
  · have cfirst := comp ⟨0,hk⟩
    simp only [Nat.add_zero] at cfirst
    have hlo : 4 ≤ n+1 := by
      by_contra! hl
      have h : n+1=2 ∨ n+1=3 := by omega
      rcases h with h|h
      · rw [h] at cfirst; exact cfirst.2 Nat.prime_two
      · rw [h] at cfirst; exact cfirst.2 Nat.prime_three
    have hc : ∀ m ∈ Finset.Icc (n+1) (n+k), ¬m.Prime := by
      intro m hm
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
      have he : n + (m-(n+1)) + 1 = m := by omega
      exact he ▸ (comp ⟨m-(n+1),by omega⟩).2
    obtain ⟨f,inj,v⟩ := cover (n+1) (n+k) hlo (by omega) (by omega) hc
    have mem (i : Fin k) : n+i.val+1 ∈ Set.Icc (n+1) (n+k) := ⟨by omega,by have := i.isLt; omega⟩
    refine ⟨fun i => f (n+i.val+1), ?_, fun i => v _ (mem i)⟩
    intro i j h
    have e := inj (mem i) (mem j) h
    apply Fin.ext
    omega
  · have ex (i : Fin k) := large_witness (m:=n+i.val+1) (by omega)
    choose f prime dv using ex
    refine ⟨f, ?_, fun i => ⟨prime i, dvd_trans (dvd_pow_self _ (by omega : (2520:ℕ).factorization (f i)+1 ≠ 0)) (dv i)⟩⟩
    intro i j he
    have dl := dv i
    have dr := dv j
    rw [← he] at dr
    have bound := ppow_large (f i) (prime i)
    have il := i.isLt
    have jl := j.isLt
    have side {r s : ℕ} (lt : r < s) (rs : ppow (f i) ∣ n+r+1) (ss : ppow (f i) ∣ n+s+1) : 11 ≤ s-r := by
      have dd := Nat.dvd_sub ss rs
      have diff : n+s+1-(n+r+1)=s-r := by omega
      rw [diff] at dd
      exact bound.trans (Nat.le_of_dvd (by omega) dd)
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · have := side h dl dr
      omega
    · exact h
    · have := side h dr dl
      omega

theorem target_bound : B21GrimmElementarySmallKBound 11 := small_from_cover block_4_2540


end SharpBounds
#print axioms SharpBounds.target_bound
