import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Verified Grimm prefix `[4, C]`: every block of consecutive composites `[a, b] ⊆ [4, C]` admits distinct prime divisors. -/
def target_pred (C : ℝ) : Prop :=
  4 ≤ C ∧ ∀ a b : ℕ, 4 ≤ a → a ≤ b → (b : ℝ) ≤ C →
    (∀ m ∈ Finset.Icc a b, ¬ Nat.Prime m) →
    ∃ f : ℕ → ℕ, (∀ m ∈ Finset.Icc a b, Nat.Prime (f m) ∧ f m ∣ m) ∧
      Set.InjOn f (Finset.Icc a b : Set ℕ)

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
private theorem block_4_16 : Covers 4 16 := join 11 (by decide +kernel) block_4_10 block_12_16
private theorem block_18_18 : Covers 18 18 :=
  restrictMap _ _ (tableMap 18 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_20_22 : Covers 20 22 :=
  restrictMap _ _ (tableMap 20 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_18_22 : Covers 18 22 := join 19 (by decide +kernel) block_18_18 block_20_22
private theorem block_24_28 : Covers 24 28 :=
  restrictMap _ _ (tableMap 24 [2,5,13,3,7]) (by decide +kernel) (by decide +kernel)
private theorem block_30_30 : Covers 30 30 :=
  restrictMap _ _ (tableMap 30 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_24_30 : Covers 24 30 := join 29 (by decide +kernel) block_24_28 block_30_30
private theorem block_18_30 : Covers 18 30 := join 23 (by decide +kernel) block_18_22 block_24_30
private theorem block_4_30 : Covers 4 30 := join 17 (by decide +kernel) block_4_16 block_18_30
private theorem block_32_36 : Covers 32 36 :=
  restrictMap _ _ (tableMap 32 [2,11,17,5,3]) (by decide +kernel) (by decide +kernel)
private theorem block_38_40 : Covers 38 40 :=
  restrictMap _ _ (tableMap 38 [19,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_32_40 : Covers 32 40 := join 37 (by decide +kernel) block_32_36 block_38_40
private theorem block_42_42 : Covers 42 42 :=
  restrictMap _ _ (tableMap 42 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_32_42 : Covers 32 42 := join 41 (by decide +kernel) block_32_40 block_42_42
private theorem block_44_46 : Covers 44 46 :=
  restrictMap _ _ (tableMap 44 [11,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_48_52 : Covers 48 52 :=
  restrictMap _ _ (tableMap 48 [3,7,5,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_44_52 : Covers 44 52 := join 47 (by decide +kernel) block_44_46 block_48_52
private theorem block_32_52 : Covers 32 52 := join 43 (by decide +kernel) block_32_42 block_44_52
private theorem block_54_58 : Covers 54 58 :=
  restrictMap _ _ (tableMap 54 [3,5,7,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_60_60 : Covers 60 60 :=
  restrictMap _ _ (tableMap 60 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_54_60 : Covers 54 60 := join 59 (by decide +kernel) block_54_58 block_60_60
private theorem block_62_66 : Covers 62 66 :=
  restrictMap _ _ (tableMap 62 [31,7,2,5,3]) (by decide +kernel) (by decide +kernel)
private theorem block_68_70 : Covers 68 70 :=
  restrictMap _ _ (tableMap 68 [17,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_62_70 : Covers 62 70 := join 67 (by decide +kernel) block_62_66 block_68_70
private theorem block_54_70 : Covers 54 70 := join 61 (by decide +kernel) block_54_60 block_62_70
private theorem block_32_70 : Covers 32 70 := join 53 (by decide +kernel) block_32_52 block_54_70
private theorem block_4_70 : Covers 4 70 := join 31 (by decide +kernel) block_4_30 block_32_70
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
private theorem block_72_96 : Covers 72 96 := join 83 (by decide +kernel) block_72_82 block_84_96
private theorem block_98_100 : Covers 98 100 :=
  restrictMap _ _ (tableMap 98 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_102_102 : Covers 102 102 :=
  restrictMap _ _ (tableMap 102 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_98_102 : Covers 98 102 := join 101 (by decide +kernel) block_98_100 block_102_102
private theorem block_104_106 : Covers 104 106 :=
  restrictMap _ _ (tableMap 104 [13,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_108_108 : Covers 108 108 :=
  restrictMap _ _ (tableMap 108 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_104_108 : Covers 104 108 := join 107 (by decide +kernel) block_104_106 block_108_108
private theorem block_98_108 : Covers 98 108 := join 103 (by decide +kernel) block_98_102 block_104_108
private theorem block_72_108 : Covers 72 108 := join 97 (by decide +kernel) block_72_96 block_98_108
private theorem block_110_112 : Covers 110 112 :=
  restrictMap _ _ (tableMap 110 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_114_126 : Covers 114 126 :=
  restrictMap _ _ assign (by decide +kernel) (by decide +kernel)
private theorem block_110_126 : Covers 110 126 := join 113 (by decide +kernel) block_110_112 block_114_126
private theorem block_128_130 : Covers 128 130 :=
  restrictMap _ _ (tableMap 128 [2,3,5]) (by decide +kernel) (by decide +kernel)
private theorem block_110_130 : Covers 110 130 := join 127 (by decide +kernel) block_110_126 block_128_130
private theorem block_132_136 : Covers 132 136 :=
  restrictMap _ _ (tableMap 132 [3,7,67,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_138_138 : Covers 138 138 :=
  restrictMap _ _ (tableMap 138 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_132_138 : Covers 132 138 := join 137 (by decide +kernel) block_132_136 block_138_138
private theorem block_110_138 : Covers 110 138 := join 131 (by decide +kernel) block_110_130 block_132_138
private theorem block_140_148 : Covers 140 148 :=
  restrictMap _ _ (tableMap 140 [5,47,71,11,3,29,73,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_150_150 : Covers 150 150 :=
  restrictMap _ _ (tableMap 150 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_140_150 : Covers 140 150 := join 149 (by decide +kernel) block_140_148 block_150_150
private theorem block_152_156 : Covers 152 156 :=
  restrictMap _ _ (tableMap 152 [19,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_158_162 : Covers 158 162 :=
  restrictMap _ _ (tableMap 158 [79,3,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_152_162 : Covers 152 162 := join 157 (by decide +kernel) block_152_156 block_158_162
private theorem block_140_162 : Covers 140 162 := join 151 (by decide +kernel) block_140_150 block_152_162
private theorem block_110_162 : Covers 110 162 := join 139 (by decide +kernel) block_110_138 block_140_162
private theorem block_72_162 : Covers 72 162 := join 109 (by decide +kernel) block_72_108 block_110_162
private theorem block_4_162 : Covers 4 162 := join 71 (by decide +kernel) block_4_70 block_72_162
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
private theorem block_164_190 : Covers 164 190 := join 179 (by decide +kernel) block_164_178 block_180_190
private theorem block_192_192 : Covers 192 192 :=
  restrictMap _ _ (tableMap 192 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_194_196 : Covers 194 196 :=
  restrictMap _ _ (tableMap 194 [97,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_192_196 : Covers 192 196 := join 193 (by decide +kernel) block_192_192 block_194_196
private theorem block_198_198 : Covers 198 198 :=
  restrictMap _ _ (tableMap 198 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_200_210 : Covers 200 210 :=
  restrictMap _ _ (tableMap 200 [5,67,101,7,3,41,103,23,13,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_198_210 : Covers 198 210 := join 199 (by decide +kernel) block_198_198 block_200_210
private theorem block_192_210 : Covers 192 210 := join 197 (by decide +kernel) block_192_196 block_198_210
private theorem block_164_210 : Covers 164 210 := join 191 (by decide +kernel) block_164_190 block_192_210
private theorem block_212_222 : Covers 212 222 :=
  restrictMap _ _ (tableMap 212 [53,71,107,43,3,7,109,73,5,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_224_226 : Covers 224 226 :=
  restrictMap _ _ (tableMap 224 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_212_226 : Covers 212 226 := join 223 (by decide +kernel) block_212_222 block_224_226
private theorem block_228_228 : Covers 228 228 :=
  restrictMap _ _ (tableMap 228 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_212_228 : Covers 212 228 := join 227 (by decide +kernel) block_212_226 block_228_228
private theorem block_230_232 : Covers 230 232 :=
  restrictMap _ _ (tableMap 230 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_234_238 : Covers 234 238 :=
  restrictMap _ _ (tableMap 234 [3,5,59,79,2]) (by decide +kernel) (by decide +kernel)
private theorem block_230_238 : Covers 230 238 := join 233 (by decide +kernel) block_230_232 block_234_238
private theorem block_212_238 : Covers 212 238 := join 229 (by decide +kernel) block_212_228 block_230_238
private theorem block_240_240 : Covers 240 240 :=
  restrictMap _ _ (tableMap 240 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_242_250 : Covers 242 250 :=
  restrictMap _ _ (tableMap 242 [11,3,61,5,41,13,31,83,2]) (by decide +kernel) (by decide +kernel)
private theorem block_240_250 : Covers 240 250 := join 241 (by decide +kernel) block_240_240 block_242_250
private theorem block_252_256 : Covers 252 256 :=
  restrictMap _ _ (tableMap 252 [3,11,127,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_258_262 : Covers 258 262 :=
  restrictMap _ _ (tableMap 258 [3,7,5,29,2]) (by decide +kernel) (by decide +kernel)
private theorem block_252_262 : Covers 252 262 := join 257 (by decide +kernel) block_252_256 block_258_262
private theorem block_240_262 : Covers 240 262 := join 251 (by decide +kernel) block_240_250 block_252_262
private theorem block_212_262 : Covers 212 262 := join 239 (by decide +kernel) block_212_238 block_240_262
private theorem block_164_262 : Covers 164 262 := join 211 (by decide +kernel) block_164_210 block_212_262
private theorem block_264_268 : Covers 264 268 :=
  restrictMap _ _ (tableMap 264 [3,5,7,89,2]) (by decide +kernel) (by decide +kernel)
private theorem block_270_270 : Covers 270 270 :=
  restrictMap _ _ (tableMap 270 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_264_270 : Covers 264 270 := join 269 (by decide +kernel) block_264_268 block_270_270
private theorem block_272_276 : Covers 272 276 :=
  restrictMap _ _ (tableMap 272 [17,3,137,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_264_276 : Covers 264 276 := join 271 (by decide +kernel) block_264_270 block_272_276
private theorem block_278_280 : Covers 278 280 :=
  restrictMap _ _ (tableMap 278 [139,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_282_282 : Covers 282 282 :=
  restrictMap _ _ (tableMap 282 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_278_282 : Covers 278 282 := join 281 (by decide +kernel) block_278_280 block_282_282
private theorem block_264_282 : Covers 264 282 := join 277 (by decide +kernel) block_264_276 block_278_282
private theorem block_284_292 : Covers 284 292 :=
  restrictMap _ _ (tableMap 284 [71,19,11,7,3,17,5,97,2]) (by decide +kernel) (by decide +kernel)
private theorem block_294_306 : Covers 294 306 :=
  restrictMap _ _ (tableMap 294 [7,59,37,11,149,13,3,43,151,101,19,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_284_306 : Covers 284 306 := join 293 (by decide +kernel) block_284_292 block_294_306
private theorem block_308_310 : Covers 308 310 :=
  restrictMap _ _ (tableMap 308 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_312_312 : Covers 312 312 :=
  restrictMap _ _ (tableMap 312 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_308_312 : Covers 308 312 := join 311 (by decide +kernel) block_308_310 block_312_312
private theorem block_284_312 : Covers 284 312 := join 307 (by decide +kernel) block_284_306 block_308_312
private theorem block_264_312 : Covers 264 312 := join 283 (by decide +kernel) block_264_282 block_284_312
private theorem block_314_316 : Covers 314 316 :=
  restrictMap _ _ (tableMap 314 [157,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_318_330 : Covers 318 330 :=
  restrictMap _ _ (tableMap 318 [53,11,5,107,7,17,3,13,163,109,41,47,2]) (by decide +kernel) (by decide +kernel)
private theorem block_314_330 : Covers 314 330 := join 317 (by decide +kernel) block_314_316 block_318_330
private theorem block_332_336 : Covers 332 336 :=
  restrictMap _ _ (tableMap 332 [83,3,167,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_338_346 : Covers 338 346 :=
  restrictMap _ _ (tableMap 338 [13,113,17,11,3,7,43,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_332_346 : Covers 332 346 := join 337 (by decide +kernel) block_332_336 block_338_346
private theorem block_314_346 : Covers 314 346 := join 331 (by decide +kernel) block_314_330 block_332_346
private theorem block_348_348 : Covers 348 348 :=
  restrictMap _ _ (tableMap 348 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_350_352 : Covers 350 352 :=
  restrictMap _ _ (tableMap 350 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_348_352 : Covers 348 352 := join 349 (by decide +kernel) block_348_348 block_350_352
private theorem block_354_358 : Covers 354 358 :=
  restrictMap _ _ (tableMap 354 [3,5,89,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_360_366 : Covers 360 366 :=
  restrictMap _ _ (tableMap 360 [3,19,181,11,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_354_366 : Covers 354 366 := join 359 (by decide +kernel) block_354_358 block_360_366
private theorem block_348_366 : Covers 348 366 := join 353 (by decide +kernel) block_348_352 block_354_366
private theorem block_314_366 : Covers 314 366 := join 347 (by decide +kernel) block_314_346 block_348_366
private theorem block_264_366 : Covers 264 366 := join 313 (by decide +kernel) block_264_312 block_314_366
private theorem block_164_366 : Covers 164 366 := join 263 (by decide +kernel) block_164_262 block_264_366
private theorem block_4_366 : Covers 4 366 := join 163 (by decide +kernel) block_4_162 block_164_366
private theorem block_368_372 : Covers 368 372 :=
  restrictMap _ _ (tableMap 368 [23,3,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_374_378 : Covers 374 378 :=
  restrictMap _ _ (tableMap 374 [11,3,47,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_368_378 : Covers 368 378 := join 373 (by decide +kernel) block_368_372 block_374_378
private theorem block_380_382 : Covers 380 382 :=
  restrictMap _ _ (tableMap 380 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_368_382 : Covers 368 382 := join 379 (by decide +kernel) block_368_378 block_380_382
private theorem block_384_388 : Covers 384 388 :=
  restrictMap _ _ (tableMap 384 [3,5,193,43,2]) (by decide +kernel) (by decide +kernel)
private theorem block_390_396 : Covers 390 396 :=
  restrictMap _ _ (tableMap 390 [3,17,7,131,197,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_384_396 : Covers 384 396 := join 389 (by decide +kernel) block_384_388 block_390_396
private theorem block_368_396 : Covers 368 396 := join 383 (by decide +kernel) block_368_382 block_384_396
private theorem block_398_400 : Covers 398 400 :=
  restrictMap _ _ (tableMap 398 [199,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_402_408 : Covers 402 408 :=
  restrictMap _ _ (tableMap 402 [3,13,101,5,7,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_398_408 : Covers 398 408 := join 401 (by decide +kernel) block_398_400 block_402_408
private theorem block_410_418 : Covers 410 418 :=
  restrictMap _ _ (tableMap 410 [5,137,103,7,3,83,13,139,2]) (by decide +kernel) (by decide +kernel)
private theorem block_420_420 : Covers 420 420 :=
  restrictMap _ _ (tableMap 420 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_410_420 : Covers 410 420 := join 419 (by decide +kernel) block_410_418 block_420_420
private theorem block_398_420 : Covers 398 420 := join 409 (by decide +kernel) block_398_408 block_410_420
private theorem block_368_420 : Covers 368 420 := join 397 (by decide +kernel) block_368_396 block_398_420
private theorem block_422_430 : Covers 422 430 :=
  restrictMap _ _ (tableMap 422 [211,47,53,5,3,7,107,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_432_432 : Covers 432 432 :=
  restrictMap _ _ (tableMap 432 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_422_432 : Covers 422 432 := join 431 (by decide +kernel) block_422_430 block_432_432
private theorem block_434_438 : Covers 434 438 :=
  restrictMap _ _ (tableMap 434 [7,3,109,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_422_438 : Covers 422 438 := join 433 (by decide +kernel) block_422_432 block_434_438
private theorem block_440_442 : Covers 440 442 :=
  restrictMap _ _ (tableMap 440 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_444_448 : Covers 444 448 :=
  restrictMap _ _ (tableMap 444 [3,5,223,149,2]) (by decide +kernel) (by decide +kernel)
private theorem block_440_448 : Covers 440 448 := join 443 (by decide +kernel) block_440_442 block_444_448
private theorem block_422_448 : Covers 422 448 := join 439 (by decide +kernel) block_422_438 block_440_448
private theorem block_450_456 : Covers 450 456 :=
  restrictMap _ _ (tableMap 450 [3,11,113,151,227,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_458_460 : Covers 458 460 :=
  restrictMap _ _ (tableMap 458 [229,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_450_460 : Covers 450 460 := join 457 (by decide +kernel) block_450_456 block_458_460
private theorem block_462_462 : Covers 462 462 :=
  restrictMap _ _ (tableMap 462 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_464_466 : Covers 464 466 :=
  restrictMap _ _ (tableMap 464 [29,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_462_466 : Covers 462 466 := join 463 (by decide +kernel) block_462_462 block_464_466
private theorem block_450_466 : Covers 450 466 := join 461 (by decide +kernel) block_450_460 block_462_466
private theorem block_422_466 : Covers 422 466 := join 449 (by decide +kernel) block_422_448 block_450_466
private theorem block_368_466 : Covers 368 466 := join 421 (by decide +kernel) block_368_420 block_422_466
private theorem block_468_478 : Covers 468 478 :=
  restrictMap _ _ (tableMap 468 [13,67,5,157,59,11,3,19,7,53,2]) (by decide +kernel) (by decide +kernel)
private theorem block_480_486 : Covers 480 486 :=
  restrictMap _ _ (tableMap 480 [3,13,241,7,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_468_486 : Covers 468 486 := join 479 (by decide +kernel) block_468_478 block_480_486
private theorem block_488_490 : Covers 488 490 :=
  restrictMap _ _ (tableMap 488 [61,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_468_490 : Covers 468 490 := join 487 (by decide +kernel) block_468_486 block_488_490
private theorem block_492_498 : Covers 492 498 :=
  restrictMap _ _ (tableMap 492 [3,17,13,5,31,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_500_502 : Covers 500 502 :=
  restrictMap _ _ (tableMap 500 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_492_502 : Covers 492 502 := join 499 (by decide +kernel) block_492_498 block_500_502
private theorem block_468_502 : Covers 468 502 := join 491 (by decide +kernel) block_468_490 block_492_502
private theorem block_504_508 : Covers 504 508 :=
  restrictMap _ _ (tableMap 504 [3,5,11,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_510_520 : Covers 510 520 :=
  restrictMap _ _ (tableMap 510 [3,73,2,19,257,103,43,11,7,173,5]) (by decide +kernel) (by decide +kernel)
private theorem block_504_520 : Covers 504 520 := join 509 (by decide +kernel) block_504_508 block_510_520
private theorem block_522_522 : Covers 522 522 :=
  restrictMap _ _ (tableMap 522 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_524_540 : Covers 524 540 :=
  restrictMap _ _ (tableMap 524 [131,5,263,17,11,23,53,59,19,13,3,107,67,179,269,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_522_540 : Covers 522 540 := join 523 (by decide +kernel) block_522_522 block_524_540
private theorem block_504_540 : Covers 504 540 := join 521 (by decide +kernel) block_504_520 block_522_540
private theorem block_468_540 : Covers 468 540 := join 503 (by decide +kernel) block_468_502 block_504_540
private theorem block_542_546 : Covers 542 546 :=
  restrictMap _ _ (tableMap 542 [271,3,17,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_548_556 : Covers 548 556 :=
  restrictMap _ _ (tableMap 548 [137,61,11,19,3,7,277,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_542_556 : Covers 542 556 := join 547 (by decide +kernel) block_542_546 block_548_556
private theorem block_558_562 : Covers 558 562 :=
  restrictMap _ _ (tableMap 558 [3,13,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_564_568 : Covers 564 568 :=
  restrictMap _ _ (tableMap 564 [3,5,283,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_558_568 : Covers 558 568 := join 563 (by decide +kernel) block_558_562 block_564_568
private theorem block_542_568 : Covers 542 568 := join 557 (by decide +kernel) block_542_556 block_558_568
private theorem block_570_570 : Covers 570 570 :=
  restrictMap _ _ (tableMap 570 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_572_576 : Covers 572 576 :=
  restrictMap _ _ (tableMap 572 [11,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_570_576 : Covers 570 576 := join 571 (by decide +kernel) block_570_570 block_572_576
private theorem block_578_586 : Covers 578 586 :=
  restrictMap _ _ (tableMap 578 [17,193,29,7,3,11,73,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_588_592 : Covers 588 592 :=
  restrictMap _ _ (tableMap 588 [3,19,5,197,2]) (by decide +kernel) (by decide +kernel)
private theorem block_578_592 : Covers 578 592 := join 587 (by decide +kernel) block_578_586 block_588_592
private theorem block_570_592 : Covers 570 592 := join 577 (by decide +kernel) block_570_576 block_578_592
private theorem block_542_592 : Covers 542 592 := join 569 (by decide +kernel) block_542_568 block_570_592
private theorem block_468_592 : Covers 468 592 := join 541 (by decide +kernel) block_468_540 block_542_592
private theorem block_368_592 : Covers 368 592 := join 467 (by decide +kernel) block_368_466 block_468_592
private theorem block_594_598 : Covers 594 598 :=
  restrictMap _ _ (tableMap 594 [3,5,149,199,2]) (by decide +kernel) (by decide +kernel)
private theorem block_600_600 : Covers 600 600 :=
  restrictMap _ _ (tableMap 600 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_594_600 : Covers 594 600 := join 599 (by decide +kernel) block_594_598 block_600_600
private theorem block_602_606 : Covers 602 606 :=
  restrictMap _ _ (tableMap 602 [7,3,151,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_594_606 : Covers 594 606 := join 601 (by decide +kernel) block_594_600 block_602_606
private theorem block_608_612 : Covers 608 612 :=
  restrictMap _ _ (tableMap 608 [19,3,5,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_614_616 : Covers 614 616 :=
  restrictMap _ _ (tableMap 614 [307,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_608_616 : Covers 608 616 := join 613 (by decide +kernel) block_608_612 block_614_616
private theorem block_594_616 : Covers 594 616 := join 607 (by decide +kernel) block_594_606 block_608_616
private theorem block_618_618 : Covers 618 618 :=
  restrictMap _ _ (tableMap 618 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_620_630 : Covers 620 630 :=
  restrictMap _ _ (tableMap 620 [31,23,311,7,3,5,313,11,157,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_618_630 : Covers 618 630 := join 619 (by decide +kernel) block_618_618 block_620_630
private theorem block_632_640 : Covers 632 640 :=
  restrictMap _ _ (tableMap 632 [79,211,317,5,3,7,11,71,2]) (by decide +kernel) (by decide +kernel)
private theorem block_642_642 : Covers 642 642 :=
  restrictMap _ _ (tableMap 642 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_632_642 : Covers 632 642 := join 641 (by decide +kernel) block_632_640 block_642_642
private theorem block_618_642 : Covers 618 642 := join 631 (by decide +kernel) block_618_630 block_632_642
private theorem block_594_642 : Covers 594 642 := join 617 (by decide +kernel) block_594_616 block_618_642
private theorem block_644_646 : Covers 644 646 :=
  restrictMap _ _ (tableMap 644 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_648_652 : Covers 648 652 :=
  restrictMap _ _ (tableMap 648 [3,11,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_644_652 : Covers 644 652 := join 647 (by decide +kernel) block_644_646 block_648_652
private theorem block_654_658 : Covers 654 658 :=
  restrictMap _ _ (tableMap 654 [3,5,41,73,2]) (by decide +kernel) (by decide +kernel)
private theorem block_644_658 : Covers 644 658 := join 653 (by decide +kernel) block_644_652 block_654_658
private theorem block_660_660 : Covers 660 660 :=
  restrictMap _ _ (tableMap 660 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_662_672 : Covers 662 672 :=
  restrictMap _ _ (tableMap 662 [331,13,83,7,3,23,167,223,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_660_672 : Covers 660 672 := join 661 (by decide +kernel) block_660_660 block_662_672
private theorem block_644_672 : Covers 644 672 := join 659 (by decide +kernel) block_644_658 block_660_672
private theorem block_674_676 : Covers 674 676 :=
  restrictMap _ _ (tableMap 674 [337,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_678_682 : Covers 678 682 :=
  restrictMap _ _ (tableMap 678 [3,7,5,227,2]) (by decide +kernel) (by decide +kernel)
private theorem block_674_682 : Covers 674 682 := join 677 (by decide +kernel) block_674_676 block_678_682
private theorem block_684_690 : Covers 684 690 :=
  restrictMap _ _ (tableMap 684 [3,5,7,229,43,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_692_700 : Covers 692 700 :=
  restrictMap _ _ (tableMap 692 [173,7,347,5,3,17,349,233,2]) (by decide +kernel) (by decide +kernel)
private theorem block_684_700 : Covers 684 700 := join 691 (by decide +kernel) block_684_690 block_692_700
private theorem block_674_700 : Covers 674 700 := join 683 (by decide +kernel) block_674_682 block_684_700
private theorem block_644_700 : Covers 644 700 := join 673 (by decide +kernel) block_644_672 block_674_700
private theorem block_594_700 : Covers 594 700 := join 643 (by decide +kernel) block_594_642 block_644_700
private theorem block_702_708 : Covers 702 708 :=
  restrictMap _ _ (tableMap 702 [3,19,11,5,353,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_710_718 : Covers 710 718 :=
  restrictMap _ _ (tableMap 710 [5,79,89,23,3,11,179,239,2]) (by decide +kernel) (by decide +kernel)
private theorem block_702_718 : Covers 702 718 := join 709 (by decide +kernel) block_702_708 block_710_718
private theorem block_720_726 : Covers 720 726 :=
  restrictMap _ _ (tableMap 720 [3,7,19,241,181,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_702_726 : Covers 702 726 := join 719 (by decide +kernel) block_702_718 block_720_726
private theorem block_728_732 : Covers 728 732 :=
  restrictMap _ _ (tableMap 728 [7,3,5,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_734_738 : Covers 734 738 :=
  restrictMap _ _ (tableMap 734 [367,3,23,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_728_738 : Covers 728 738 := join 733 (by decide +kernel) block_728_732 block_734_738
private theorem block_702_738 : Covers 702 738 := join 727 (by decide +kernel) block_702_726 block_728_738
private theorem block_740_742 : Covers 740 742 :=
  restrictMap _ _ (tableMap 740 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_744_750 : Covers 744 750 :=
  restrictMap _ _ (tableMap 744 [3,5,373,83,11,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_740_750 : Covers 740 750 := join 743 (by decide +kernel) block_740_742 block_744_750
private theorem block_752_756 : Covers 752 756 :=
  restrictMap _ _ (tableMap 752 [47,3,13,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_758_760 : Covers 758 760 :=
  restrictMap _ _ (tableMap 758 [379,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_752_760 : Covers 752 760 := join 757 (by decide +kernel) block_752_756 block_758_760
private theorem block_740_760 : Covers 740 760 := join 751 (by decide +kernel) block_740_750 block_752_760
private theorem block_702_760 : Covers 702 760 := join 739 (by decide +kernel) block_702_738 block_740_760
private theorem block_762_768 : Covers 762 768 :=
  restrictMap _ _ (tableMap 762 [3,7,191,5,383,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_770_772 : Covers 770 772 :=
  restrictMap _ _ (tableMap 770 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_762_772 : Covers 762 772 := join 769 (by decide +kernel) block_762_768 block_770_772
private theorem block_774_786 : Covers 774 786 :=
  restrictMap _ _ (tableMap 774 [43,31,97,3,389,19,5,11,17,29,7,157,2]) (by decide +kernel) (by decide +kernel)
private theorem block_788_796 : Covers 788 796 :=
  restrictMap _ _ (tableMap 788 [197,263,79,7,3,13,397,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_774_796 : Covers 774 796 := join 787 (by decide +kernel) block_774_786 block_788_796
private theorem block_762_796 : Covers 762 796 := join 773 (by decide +kernel) block_762_772 block_774_796
private theorem block_798_808 : Covers 798 808 :=
  restrictMap _ _ (tableMap 798 [3,17,5,89,401,11,67,7,13,269,2]) (by decide +kernel) (by decide +kernel)
private theorem block_810_810 : Covers 810 810 :=
  restrictMap _ _ (tableMap 810 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_798_810 : Covers 798 810 := join 809 (by decide +kernel) block_798_808 block_810_810
private theorem block_812_820 : Covers 812 820 :=
  restrictMap _ _ (tableMap 812 [29,271,11,5,3,19,409,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_822_822 : Covers 822 822 :=
  restrictMap _ _ (tableMap 822 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_812_822 : Covers 812 822 := join 821 (by decide +kernel) block_812_820 block_822_822
private theorem block_798_822 : Covers 798 822 := join 811 (by decide +kernel) block_798_810 block_812_822
private theorem block_762_822 : Covers 762 822 := join 797 (by decide +kernel) block_762_796 block_798_822
private theorem block_702_822 : Covers 702 822 := join 761 (by decide +kernel) block_702_760 block_762_822
private theorem block_594_822 : Covers 594 822 := join 701 (by decide +kernel) block_594_700 block_702_822
private theorem block_368_822 : Covers 368 822 := join 593 (by decide +kernel) block_368_592 block_594_822
private theorem block_4_822 : Covers 4 822 := join 367 (by decide +kernel) block_4_366 block_368_822
private theorem block_824_826 : Covers 824 826 :=
  restrictMap _ _ (tableMap 824 [103,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_828_828 : Covers 828 828 :=
  restrictMap _ _ (tableMap 828 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_824_828 : Covers 824 828 := join 827 (by decide +kernel) block_824_826 block_828_828
private theorem block_830_838 : Covers 830 838 :=
  restrictMap _ _ (tableMap 830 [5,277,13,7,3,167,11,31,2]) (by decide +kernel) (by decide +kernel)
private theorem block_824_838 : Covers 824 838 := join 829 (by decide +kernel) block_824_828 block_830_838
private theorem block_840_852 : Covers 840 852 :=
  restrictMap _ _ (tableMap 840 [3,29,421,281,211,13,47,7,53,283,5,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_854_856 : Covers 854 856 :=
  restrictMap _ _ (tableMap 854 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_840_856 : Covers 840 856 := join 853 (by decide +kernel) block_840_852 block_854_856
private theorem block_824_856 : Covers 824 856 := join 839 (by decide +kernel) block_824_838 block_840_856
private theorem block_858_858 : Covers 858 858 :=
  restrictMap _ _ (tableMap 858 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_860_862 : Covers 860 862 :=
  restrictMap _ _ (tableMap 860 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_858_862 : Covers 858 862 := join 859 (by decide +kernel) block_858_858 block_860_862
private theorem block_864_876 : Covers 864 876 :=
  restrictMap _ _ (tableMap 864 [3,173,433,17,31,11,5,13,109,97,19,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_878_880 : Covers 878 880 :=
  restrictMap _ _ (tableMap 878 [439,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_864_880 : Covers 864 880 := join 877 (by decide +kernel) block_864_876 block_878_880
private theorem block_858_880 : Covers 858 880 := join 863 (by decide +kernel) block_858_862 block_864_880
private theorem block_824_880 : Covers 824 880 := join 857 (by decide +kernel) block_824_856 block_858_880
private theorem block_882_882 : Covers 882 882 :=
  restrictMap _ _ (tableMap 882 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_884_886 : Covers 884 886 :=
  restrictMap _ _ (tableMap 884 [13,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_882_886 : Covers 882 886 := join 883 (by decide +kernel) block_882_882 block_884_886
private theorem block_888_906 : Covers 888 906 :=
  restrictMap _ _ (tableMap 888 [37,127,5,11,223,19,149,179,7,13,449,29,3,17,41,43,113,181,2]) (by decide +kernel) (by decide +kernel)
private theorem block_882_906 : Covers 882 906 := join 887 (by decide +kernel) block_882_886 block_888_906
private theorem block_908_910 : Covers 908 910 :=
  restrictMap _ _ (tableMap 908 [227,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_912_918 : Covers 912 918 :=
  restrictMap _ _ (tableMap 912 [3,11,457,5,229,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_908_918 : Covers 908 918 := join 911 (by decide +kernel) block_908_910 block_912_918
private theorem block_882_918 : Covers 882 918 := join 907 (by decide +kernel) block_882_906 block_908_918
private theorem block_920_928 : Covers 920 928 :=
  restrictMap _ _ (tableMap 920 [5,307,461,13,3,37,463,103,2]) (by decide +kernel) (by decide +kernel)
private theorem block_930_936 : Covers 930 936 :=
  restrictMap _ _ (tableMap 930 [3,7,233,311,467,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_920_936 : Covers 920 936 := join 929 (by decide +kernel) block_920_928 block_930_936
private theorem block_938_940 : Covers 938 940 :=
  restrictMap _ _ (tableMap 938 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_942_946 : Covers 942 946 :=
  restrictMap _ _ (tableMap 942 [3,23,59,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_938_946 : Covers 938 946 := join 941 (by decide +kernel) block_938_940 block_942_946
private theorem block_920_946 : Covers 920 946 := join 937 (by decide +kernel) block_920_936 block_938_946
private theorem block_882_946 : Covers 882 946 := join 919 (by decide +kernel) block_882_918 block_920_946
private theorem block_824_946 : Covers 824 946 := join 881 (by decide +kernel) block_824_880 block_882_946
private theorem block_948_952 : Covers 948 952 :=
  restrictMap _ _ (tableMap 948 [3,13,5,317,2]) (by decide +kernel) (by decide +kernel)
private theorem block_954_966 : Covers 954 966 :=
  restrictMap _ _ (tableMap 954 [53,191,239,11,479,7,3,31,13,107,241,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_948_966 : Covers 948 966 := join 953 (by decide +kernel) block_948_952 block_954_966
private theorem block_968_970 : Covers 968 970 :=
  restrictMap _ _ (tableMap 968 [11,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_948_970 : Covers 948 970 := join 967 (by decide +kernel) block_948_966 block_968_970
private theorem block_972_976 : Covers 972 976 :=
  restrictMap _ _ (tableMap 972 [3,7,487,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_978_982 : Covers 978 982 :=
  restrictMap _ _ (tableMap 978 [3,11,5,109,2]) (by decide +kernel) (by decide +kernel)
private theorem block_972_982 : Covers 972 982 := join 977 (by decide +kernel) block_972_976 block_978_982
private theorem block_948_982 : Covers 948 982 := join 971 (by decide +kernel) block_948_970 block_972_982
private theorem block_984_990 : Covers 984 990 :=
  restrictMap _ _ (tableMap 984 [3,5,17,7,13,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_992_996 : Covers 992 996 :=
  restrictMap _ _ (tableMap 992 [31,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_984_996 : Covers 984 996 := join 991 (by decide +kernel) block_984_990 block_992_996
private theorem block_998_1008 : Covers 998 1008 :=
  restrictMap _ _ (tableMap 998 [499,37,5,7,3,17,251,67,503,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1010_1012 : Covers 1010 1012 :=
  restrictMap _ _ (tableMap 1010 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_998_1012 : Covers 998 1012 := join 1009 (by decide +kernel) block_998_1008 block_1010_1012
private theorem block_984_1012 : Covers 984 1012 := join 997 (by decide +kernel) block_984_996 block_998_1012
private theorem block_948_1012 : Covers 948 1012 := join 983 (by decide +kernel) block_948_982 block_984_1012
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
private theorem block_1014_1038 : Covers 1014 1038 := join 1031 (by decide +kernel) block_1014_1030 block_1032_1038
private theorem block_1040_1048 : Covers 1040 1048 :=
  restrictMap _ _ (tableMap 1040 [5,347,521,7,3,11,523,349,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1050_1050 : Covers 1050 1050 :=
  restrictMap _ _ (tableMap 1050 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1040_1050 : Covers 1040 1050 := join 1049 (by decide +kernel) block_1040_1048 block_1050_1050
private theorem block_1052_1060 : Covers 1052 1060 :=
  restrictMap _ _ (tableMap 1052 [263,13,17,5,3,7,23,353,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1062_1062 : Covers 1062 1062 :=
  restrictMap _ _ (tableMap 1062 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1052_1062 : Covers 1052 1062 := join 1061 (by decide +kernel) block_1052_1060 block_1062_1062
private theorem block_1040_1062 : Covers 1040 1062 := join 1051 (by decide +kernel) block_1040_1050 block_1052_1062
private theorem block_1014_1062 : Covers 1014 1062 := join 1039 (by decide +kernel) block_1014_1038 block_1040_1062
private theorem block_948_1062 : Covers 948 1062 := join 1013 (by decide +kernel) block_948_1012 block_1014_1062
private theorem block_824_1062 : Covers 824 1062 := join 947 (by decide +kernel) block_824_946 block_948_1062
private theorem block_1064_1068 : Covers 1064 1068 :=
  restrictMap _ _ (tableMap 1064 [7,3,13,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1070_1086 : Covers 1070 1086 :=
  restrictMap _ _ (tableMap 1070 [5,17,67,29,179,43,269,359,11,13,3,23,541,19,271,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1064_1086 : Covers 1064 1086 := join 1069 (by decide +kernel) block_1064_1068 block_1070_1086
private theorem block_1088_1090 : Covers 1088 1090 :=
  restrictMap _ _ (tableMap 1088 [17,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1064_1090 : Covers 1064 1090 := join 1087 (by decide +kernel) block_1064_1086 block_1088_1090
private theorem block_1092_1092 : Covers 1092 1092 :=
  restrictMap _ _ (tableMap 1092 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1094_1096 : Covers 1094 1096 :=
  restrictMap _ _ (tableMap 1094 [547,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1092_1096 : Covers 1092 1096 := join 1093 (by decide +kernel) block_1092_1092 block_1094_1096
private theorem block_1064_1096 : Covers 1064 1096 := join 1091 (by decide +kernel) block_1064_1090 block_1092_1096
private theorem block_1098_1102 : Covers 1098 1102 :=
  restrictMap _ _ (tableMap 1098 [3,7,5,367,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1104_1108 : Covers 1104 1108 :=
  restrictMap _ _ (tableMap 1104 [3,5,7,41,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1098_1108 : Covers 1098 1108 := join 1103 (by decide +kernel) block_1098_1102 block_1104_1108
private theorem block_1110_1116 : Covers 1110 1116 :=
  restrictMap _ _ (tableMap 1110 [3,11,139,7,557,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1118_1122 : Covers 1118 1122 :=
  restrictMap _ _ (tableMap 1118 [13,3,5,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1110_1122 : Covers 1110 1122 := join 1117 (by decide +kernel) block_1110_1116 block_1118_1122
private theorem block_1098_1122 : Covers 1098 1122 := join 1109 (by decide +kernel) block_1098_1108 block_1110_1122
private theorem block_1064_1122 : Covers 1064 1122 := join 1097 (by decide +kernel) block_1064_1096 block_1098_1122
private theorem block_1124_1128 : Covers 1124 1128 :=
  restrictMap _ _ (tableMap 1124 [281,3,563,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1130_1150 : Covers 1130 1150 :=
  restrictMap _ _ (tableMap 1130 [113,13,283,103,7,227,71,379,569,17,5,163,571,127,11,229,3,31,41,383,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1124_1150 : Covers 1124 1150 := join 1129 (by decide +kernel) block_1124_1128 block_1130_1150
private theorem block_1152_1152 : Covers 1152 1152 :=
  restrictMap _ _ (tableMap 1152 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1124_1152 : Covers 1124 1152 := join 1151 (by decide +kernel) block_1124_1150 block_1152_1152
private theorem block_1154_1162 : Covers 1154 1162 :=
  restrictMap _ _ (tableMap 1154 [577,7,17,13,3,19,5,43,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1164_1170 : Covers 1164 1170 :=
  restrictMap _ _ (tableMap 1164 [3,5,11,389,73,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1154_1170 : Covers 1154 1170 := join 1163 (by decide +kernel) block_1154_1162 block_1164_1170
private theorem block_1124_1170 : Covers 1124 1170 := join 1153 (by decide +kernel) block_1124_1152 block_1154_1170
private theorem block_1172_1180 : Covers 1172 1180 :=
  restrictMap _ _ (tableMap 1172 [293,17,587,5,3,11,19,131,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1182_1186 : Covers 1182 1186 :=
  restrictMap _ _ (tableMap 1182 [3,7,37,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1172_1186 : Covers 1172 1186 := join 1181 (by decide +kernel) block_1172_1180 block_1182_1186
private theorem block_1188_1192 : Covers 1188 1192 :=
  restrictMap _ _ (tableMap 1188 [3,29,5,397,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1194_1200 : Covers 1194 1200 :=
  restrictMap _ _ (tableMap 1194 [3,5,13,7,599,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1188_1200 : Covers 1188 1200 := join 1193 (by decide +kernel) block_1188_1192 block_1194_1200
private theorem block_1172_1200 : Covers 1172 1200 := join 1187 (by decide +kernel) block_1172_1186 block_1188_1200
private theorem block_1124_1200 : Covers 1124 1200 := join 1171 (by decide +kernel) block_1124_1170 block_1172_1200
private theorem block_1064_1200 : Covers 1064 1200 := join 1123 (by decide +kernel) block_1064_1122 block_1124_1200
private theorem block_1202_1212 : Covers 1202 1212 :=
  restrictMap _ _ (tableMap 1202 [601,401,7,241,3,17,151,13,5,173,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1214_1216 : Covers 1214 1216 :=
  restrictMap _ _ (tableMap 1214 [607,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1202_1216 : Covers 1202 1216 := join 1213 (by decide +kernel) block_1202_1212 block_1214_1216
private theorem block_1218_1222 : Covers 1218 1222 :=
  restrictMap _ _ (tableMap 1218 [3,23,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1202_1222 : Covers 1202 1222 := join 1217 (by decide +kernel) block_1202_1216 block_1218_1222
private theorem block_1224_1228 : Covers 1224 1228 :=
  restrictMap _ _ (tableMap 1224 [3,5,613,409,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1230_1230 : Covers 1230 1230 :=
  restrictMap _ _ (tableMap 1230 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1224_1230 : Covers 1224 1230 := join 1229 (by decide +kernel) block_1224_1228 block_1230_1230
private theorem block_1202_1230 : Covers 1202 1230 := join 1223 (by decide +kernel) block_1202_1222 block_1224_1230
private theorem block_1232_1236 : Covers 1232 1236 :=
  restrictMap _ _ (tableMap 1232 [7,3,617,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1238_1248 : Covers 1238 1248 :=
  restrictMap _ _ (tableMap 1238 [619,3,31,17,23,11,311,5,7,29,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1232_1248 : Covers 1232 1248 := join 1237 (by decide +kernel) block_1232_1236 block_1238_1248
private theorem block_1250_1258 : Covers 1250 1258 :=
  restrictMap _ _ (tableMap 1250 [5,139,313,7,3,251,157,419,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1260_1276 : Covers 1260 1276 :=
  restrictMap _ _ (tableMap 1260 [7,97,631,421,79,11,211,181,317,47,127,31,3,19,13,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1250_1276 : Covers 1250 1276 := join 1259 (by decide +kernel) block_1250_1258 block_1260_1276
private theorem block_1232_1276 : Covers 1232 1276 := join 1249 (by decide +kernel) block_1232_1248 block_1250_1276
private theorem block_1202_1276 : Covers 1202 1276 := join 1231 (by decide +kernel) block_1202_1230 block_1232_1276
private theorem block_1278_1278 : Covers 1278 1278 :=
  restrictMap _ _ (tableMap 1278 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1280_1282 : Covers 1280 1282 :=
  restrictMap _ _ (tableMap 1280 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1278_1282 : Covers 1278 1282 := join 1279 (by decide +kernel) block_1278_1278 block_1280_1282
private theorem block_1284_1288 : Covers 1284 1288 :=
  restrictMap _ _ (tableMap 1284 [3,5,643,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1290_1290 : Covers 1290 1290 :=
  restrictMap _ _ (tableMap 1290 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1284_1290 : Covers 1284 1290 := join 1289 (by decide +kernel) block_1284_1288 block_1290_1290
private theorem block_1278_1290 : Covers 1278 1290 := join 1283 (by decide +kernel) block_1278_1282 block_1284_1290
private theorem block_1292_1296 : Covers 1292 1296 :=
  restrictMap _ _ (tableMap 1292 [17,3,647,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1298_1300 : Covers 1298 1300 :=
  restrictMap _ _ (tableMap 1298 [11,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1292_1300 : Covers 1292 1300 := join 1297 (by decide +kernel) block_1292_1296 block_1298_1300
private theorem block_1302_1302 : Covers 1302 1302 :=
  restrictMap _ _ (tableMap 1302 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1304_1306 : Covers 1304 1306 :=
  restrictMap _ _ (tableMap 1304 [163,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1302_1306 : Covers 1302 1306 := join 1303 (by decide +kernel) block_1302_1302 block_1304_1306
private theorem block_1292_1306 : Covers 1292 1306 := join 1301 (by decide +kernel) block_1292_1300 block_1302_1306
private theorem block_1278_1306 : Covers 1278 1306 := join 1291 (by decide +kernel) block_1278_1290 block_1292_1306
private theorem block_1202_1306 : Covers 1202 1306 := join 1277 (by decide +kernel) block_1202_1276 block_1278_1306
private theorem block_1064_1306 : Covers 1064 1306 := join 1201 (by decide +kernel) block_1064_1200 block_1202_1306
private theorem block_824_1306 : Covers 824 1306 := join 1063 (by decide +kernel) block_824_1062 block_1064_1306
private theorem block_1308_1318 : Covers 1308 1318 :=
  restrictMap _ _ (tableMap 1308 [109,11,5,19,41,13,3,263,7,439,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1320_1320 : Covers 1320 1320 :=
  restrictMap _ _ (tableMap 1320 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1308_1320 : Covers 1308 1320 := join 1319 (by decide +kernel) block_1308_1318 block_1320_1320
private theorem block_1322_1326 : Covers 1322 1326 :=
  restrictMap _ _ (tableMap 1322 [661,3,331,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1308_1326 : Covers 1308 1326 := join 1321 (by decide +kernel) block_1308_1320 block_1322_1326
private theorem block_1328_1360 : Covers 1328 1360 :=
  restrictMap _ _ (tableMap 1328 [83,443,19,11,37,31,23,89,167,191,223,103,67,149,61,17,7,269,673,449,337,71,5,193,13,41,677,271,3,59,97,151,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1362_1366 : Covers 1362 1366 :=
  restrictMap _ _ (tableMap 1362 [3,29,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1328_1366 : Covers 1328 1366 := join 1361 (by decide +kernel) block_1328_1360 block_1362_1366
private theorem block_1308_1366 : Covers 1308 1366 := join 1327 (by decide +kernel) block_1308_1326 block_1328_1366
private theorem block_1368_1372 : Covers 1368 1372 :=
  restrictMap _ _ (tableMap 1368 [3,37,5,457,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1374_1380 : Covers 1374 1380 :=
  restrictMap _ _ (tableMap 1374 [3,5,43,17,13,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1368_1380 : Covers 1368 1380 := join 1373 (by decide +kernel) block_1368_1372 block_1374_1380
private theorem block_1382_1398 : Covers 1382 1398 :=
  restrictMap _ _ (tableMap 1382 [691,461,173,277,7,19,347,463,139,13,3,199,17,5,349,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1400_1408 : Covers 1400 1408 :=
  restrictMap _ _ (tableMap 1400 [5,467,701,23,3,281,19,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1382_1408 : Covers 1382 1408 := join 1399 (by decide +kernel) block_1382_1398 block_1400_1408
private theorem block_1368_1408 : Covers 1368 1408 := join 1381 (by decide +kernel) block_1368_1380 block_1382_1408
private theorem block_1308_1408 : Covers 1308 1408 := join 1367 (by decide +kernel) block_1308_1366 block_1368_1408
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
private theorem block_1410_1438 : Covers 1410 1438 := join 1429 (by decide +kernel) block_1410_1428 block_1430_1438
private theorem block_1440_1446 : Covers 1440 1446 :=
  restrictMap _ _ (tableMap 1440 [3,11,7,13,19,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1448_1450 : Covers 1448 1450 :=
  restrictMap _ _ (tableMap 1448 [181,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1440_1450 : Covers 1440 1450 := join 1447 (by decide +kernel) block_1440_1446 block_1448_1450
private theorem block_1452_1452 : Covers 1452 1452 :=
  restrictMap _ _ (tableMap 1452 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1454_1458 : Covers 1454 1458 :=
  restrictMap _ _ (tableMap 1454 [727,3,7,31,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1452_1458 : Covers 1452 1458 := join 1453 (by decide +kernel) block_1452_1452 block_1454_1458
private theorem block_1440_1458 : Covers 1440 1458 := join 1451 (by decide +kernel) block_1440_1450 block_1452_1458
private theorem block_1410_1458 : Covers 1410 1458 := join 1439 (by decide +kernel) block_1410_1438 block_1440_1458
private theorem block_1308_1458 : Covers 1308 1458 := join 1409 (by decide +kernel) block_1308_1408 block_1410_1458
private theorem block_1460_1470 : Covers 1460 1470 :=
  restrictMap _ _ (tableMap 1460 [5,487,17,7,3,293,733,163,367,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1472_1480 : Covers 1472 1480 :=
  restrictMap _ _ (tableMap 1472 [23,491,11,5,3,7,739,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1460_1480 : Covers 1460 1480 := join 1471 (by decide +kernel) block_1460_1470 block_1472_1480
private theorem block_1482_1482 : Covers 1482 1482 :=
  restrictMap _ _ (tableMap 1482 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1460_1482 : Covers 1460 1482 := join 1481 (by decide +kernel) block_1460_1480 block_1482_1482
private theorem block_1484_1486 : Covers 1484 1486 :=
  restrictMap _ _ (tableMap 1484 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1488_1488 : Covers 1488 1488 :=
  restrictMap _ _ (tableMap 1488 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1484_1488 : Covers 1484 1488 := join 1487 (by decide +kernel) block_1484_1486 block_1488_1488
private theorem block_1460_1488 : Covers 1460 1488 := join 1483 (by decide +kernel) block_1460_1482 block_1484_1488
private theorem block_1490_1492 : Covers 1490 1492 :=
  restrictMap _ _ (tableMap 1490 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1494_1498 : Covers 1494 1498 :=
  restrictMap _ _ (tableMap 1494 [3,5,11,499,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1490_1498 : Covers 1490 1498 := join 1493 (by decide +kernel) block_1490_1492 block_1494_1498
private theorem block_1500_1510 : Covers 1500 1510 :=
  restrictMap _ _ (tableMap 1500 [5,19,751,167,47,7,3,11,13,503,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1512_1522 : Covers 1512 1522 :=
  restrictMap _ _ (tableMap 1512 [7,17,757,101,379,37,3,31,5,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1500_1522 : Covers 1500 1522 := join 1511 (by decide +kernel) block_1500_1510 block_1512_1522
private theorem block_1490_1522 : Covers 1490 1522 := join 1499 (by decide +kernel) block_1490_1498 block_1500_1522
private theorem block_1460_1522 : Covers 1460 1522 := join 1489 (by decide +kernel) block_1460_1488 block_1490_1522
private theorem block_1524_1530 : Covers 1524 1530 :=
  restrictMap _ _ (tableMap 1524 [3,5,7,509,191,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1532_1542 : Covers 1532 1542 :=
  restrictMap _ _ (tableMap 1532 [383,7,13,307,3,29,769,19,5,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1524_1542 : Covers 1524 1542 := join 1531 (by decide +kernel) block_1524_1530 block_1532_1542
private theorem block_1544_1548 : Covers 1544 1548 :=
  restrictMap _ _ (tableMap 1544 [193,3,773,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1550_1552 : Covers 1550 1552 :=
  restrictMap _ _ (tableMap 1550 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1544_1552 : Covers 1544 1552 := join 1549 (by decide +kernel) block_1544_1548 block_1550_1552
private theorem block_1524_1552 : Covers 1524 1552 := join 1543 (by decide +kernel) block_1524_1542 block_1544_1552
private theorem block_1554_1558 : Covers 1554 1558 :=
  restrictMap _ _ (tableMap 1554 [3,5,389,173,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1560_1566 : Covers 1560 1566 :=
  restrictMap _ _ (tableMap 1560 [3,7,11,521,17,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1554_1566 : Covers 1554 1566 := join 1559 (by decide +kernel) block_1554_1558 block_1560_1566
private theorem block_1568_1570 : Covers 1568 1570 :=
  restrictMap _ _ (tableMap 1568 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1572_1578 : Covers 1572 1578 :=
  restrictMap _ _ (tableMap 1572 [3,11,787,5,197,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1568_1578 : Covers 1568 1578 := join 1571 (by decide +kernel) block_1568_1570 block_1572_1578
private theorem block_1554_1578 : Covers 1554 1578 := join 1567 (by decide +kernel) block_1554_1566 block_1568_1578
private theorem block_1524_1578 : Covers 1524 1578 := join 1553 (by decide +kernel) block_1524_1552 block_1554_1578
private theorem block_1460_1578 : Covers 1460 1578 := join 1523 (by decide +kernel) block_1460_1522 block_1524_1578
private theorem block_1308_1578 : Covers 1308 1578 := join 1459 (by decide +kernel) block_1308_1458 block_1460_1578
private theorem block_1580_1582 : Covers 1580 1582 :=
  restrictMap _ _ (tableMap 1580 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1584_1596 : Covers 1584 1596 :=
  restrictMap _ _ (tableMap 1584 [11,317,13,23,397,7,3,37,199,59,797,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1580_1596 : Covers 1580 1596 := join 1583 (by decide +kernel) block_1580_1582 block_1584_1596
private theorem block_1598_1600 : Covers 1598 1600 :=
  restrictMap _ _ (tableMap 1598 [17,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1580_1600 : Covers 1580 1600 := join 1597 (by decide +kernel) block_1580_1596 block_1598_1600
private theorem block_1602_1606 : Covers 1602 1606 :=
  restrictMap _ _ (tableMap 1602 [3,7,401,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1608_1608 : Covers 1608 1608 :=
  restrictMap _ _ (tableMap 1608 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1602_1608 : Covers 1602 1608 := join 1607 (by decide +kernel) block_1602_1606 block_1608_1608
private theorem block_1580_1608 : Covers 1580 1608 := join 1601 (by decide +kernel) block_1580_1600 block_1602_1608
private theorem block_1610_1612 : Covers 1610 1612 :=
  restrictMap _ _ (tableMap 1610 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1614_1618 : Covers 1614 1618 :=
  restrictMap _ _ (tableMap 1614 [3,5,101,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1610_1618 : Covers 1610 1618 := join 1613 (by decide +kernel) block_1610_1612 block_1614_1618
private theorem block_1620_1620 : Covers 1620 1620 :=
  restrictMap _ _ (tableMap 1620 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1622_1626 : Covers 1622 1626 :=
  restrictMap _ _ (tableMap 1622 [811,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1620_1626 : Covers 1620 1626 := join 1621 (by decide +kernel) block_1620_1620 block_1622_1626
private theorem block_1610_1626 : Covers 1610 1626 := join 1619 (by decide +kernel) block_1610_1618 block_1620_1626
private theorem block_1580_1626 : Covers 1580 1626 := join 1609 (by decide +kernel) block_1580_1608 block_1610_1626
private theorem block_1628_1636 : Covers 1628 1636 :=
  restrictMap _ _ (tableMap 1628 [11,181,163,7,3,23,19,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1638_1656 : Covers 1638 1656 :=
  restrictMap _ _ (tableMap 1638 [13,11,41,547,821,31,137,5,823,61,103,17,3,127,7,19,827,331,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1628_1656 : Covers 1628 1656 := join 1637 (by decide +kernel) block_1628_1636 block_1638_1656
private theorem block_1658_1662 : Covers 1658 1662 :=
  restrictMap _ _ (tableMap 1658 [829,3,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1628_1662 : Covers 1628 1662 := join 1657 (by decide +kernel) block_1628_1656 block_1658_1662
private theorem block_1664_1666 : Covers 1664 1666 :=
  restrictMap _ _ (tableMap 1664 [13,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1668_1668 : Covers 1668 1668 :=
  restrictMap _ _ (tableMap 1668 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1664_1668 : Covers 1664 1668 := join 1667 (by decide +kernel) block_1664_1666 block_1668_1668
private theorem block_1628_1668 : Covers 1628 1668 := join 1663 (by decide +kernel) block_1628_1662 block_1664_1668
private theorem block_1670_1692 : Covers 1670 1692 :=
  restrictMap _ _ (tableMap 1670 [167,557,11,239,31,67,419,43,839,23,5,41,29,3,421,337,281,7,211,563,13,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1694_1696 : Covers 1694 1696 :=
  restrictMap _ _ (tableMap 1694 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1670_1696 : Covers 1670 1696 := join 1693 (by decide +kernel) block_1670_1692 block_1694_1696
private theorem block_1698_1698 : Covers 1698 1698 :=
  restrictMap _ _ (tableMap 1698 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1700_1708 : Covers 1700 1708 :=
  restrictMap _ _ (tableMap 1700 [5,7,23,13,3,11,853,569,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1698_1708 : Covers 1698 1708 := join 1699 (by decide +kernel) block_1698_1698 block_1700_1708
private theorem block_1670_1708 : Covers 1670 1708 := join 1697 (by decide +kernel) block_1670_1696 block_1698_1708
private theorem block_1628_1708 : Covers 1628 1708 := join 1669 (by decide +kernel) block_1628_1668 block_1670_1708
private theorem block_1580_1708 : Covers 1580 1708 := join 1627 (by decide +kernel) block_1580_1626 block_1628_1708
private theorem block_1710_1720 : Covers 1710 1720 :=
  restrictMap _ _ (tableMap 1710 [5,29,107,571,857,7,3,17,859,191,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1722_1722 : Covers 1722 1722 :=
  restrictMap _ _ (tableMap 1722 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1710_1722 : Covers 1710 1722 := join 1721 (by decide +kernel) block_1710_1720 block_1722_1722
private theorem block_1724_1732 : Covers 1724 1732 :=
  restrictMap _ _ (tableMap 1724 [431,23,863,11,3,7,5,577,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1710_1732 : Covers 1710 1732 := join 1723 (by decide +kernel) block_1710_1722 block_1724_1732
private theorem block_1734_1740 : Covers 1734 1740 :=
  restrictMap _ _ (tableMap 1734 [3,5,7,193,11,37,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1742_1746 : Covers 1742 1746 :=
  restrictMap _ _ (tableMap 1742 [13,3,109,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1734_1746 : Covers 1734 1746 := join 1741 (by decide +kernel) block_1734_1740 block_1742_1746
private theorem block_1710_1746 : Covers 1710 1746 := join 1733 (by decide +kernel) block_1710_1732 block_1734_1746
private theorem block_1748_1752 : Covers 1748 1752 :=
  restrictMap _ _ (tableMap 1748 [19,3,5,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1754_1758 : Covers 1754 1758 :=
  restrictMap _ _ (tableMap 1754 [877,3,439,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1748_1758 : Covers 1748 1758 := join 1753 (by decide +kernel) block_1748_1752 block_1754_1758
private theorem block_1760_1776 : Covers 1760 1776 :=
  restrictMap _ _ (tableMap 1760 [5,587,881,41,7,353,883,19,13,29,3,11,443,197,887,71,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1778_1782 : Covers 1778 1782 :=
  restrictMap _ _ (tableMap 1778 [7,3,5,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1760_1782 : Covers 1760 1782 := join 1777 (by decide +kernel) block_1760_1776 block_1778_1782
private theorem block_1748_1782 : Covers 1748 1782 := join 1759 (by decide +kernel) block_1748_1758 block_1760_1782
private theorem block_1710_1782 : Covers 1710 1782 := join 1747 (by decide +kernel) block_1710_1746 block_1748_1782
private theorem block_1784_1786 : Covers 1784 1786 :=
  restrictMap _ _ (tableMap 1784 [223,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1788_1788 : Covers 1788 1788 :=
  restrictMap _ _ (tableMap 1788 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1784_1788 : Covers 1784 1788 := join 1787 (by decide +kernel) block_1784_1786 block_1788_1788
private theorem block_1790_1800 : Covers 1790 1800 :=
  restrictMap _ _ (tableMap 1790 [5,199,7,11,3,359,449,599,29,257,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1802_1810 : Covers 1802 1810 :=
  restrictMap _ _ (tableMap 1802 [17,601,11,5,3,13,113,67,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1790_1810 : Covers 1790 1810 := join 1801 (by decide +kernel) block_1790_1800 block_1802_1810
private theorem block_1784_1810 : Covers 1784 1810 := join 1789 (by decide +kernel) block_1784_1788 block_1790_1810
private theorem block_1812_1822 : Covers 1812 1822 :=
  restrictMap _ _ (tableMap 1812 [151,7,907,11,227,23,3,17,5,607,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1824_1830 : Covers 1824 1830 :=
  restrictMap _ _ (tableMap 1824 [3,5,11,7,457,31,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1812_1830 : Covers 1812 1830 := join 1823 (by decide +kernel) block_1812_1822 block_1824_1830
private theorem block_1832_1846 : Covers 1832 1846 :=
  restrictMap _ _ (tableMap 1832 [229,13,7,367,17,11,919,613,23,263,3,19,461,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1848_1860 : Covers 1848 1860 :=
  restrictMap _ _ (tableMap 1848 [3,43,5,617,463,17,103,7,29,619,929,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1832_1860 : Covers 1832 1860 := join 1847 (by decide +kernel) block_1832_1846 block_1848_1860
private theorem block_1812_1860 : Covers 1812 1860 := join 1831 (by decide +kernel) block_1812_1830 block_1832_1860
private theorem block_1784_1860 : Covers 1784 1860 := join 1811 (by decide +kernel) block_1784_1810 block_1812_1860
private theorem block_1710_1860 : Covers 1710 1860 := join 1783 (by decide +kernel) block_1710_1782 block_1784_1860
private theorem block_1580_1860 : Covers 1580 1860 := join 1709 (by decide +kernel) block_1580_1708 block_1710_1860
private theorem block_1308_1860 : Covers 1308 1860 := join 1579 (by decide +kernel) block_1308_1578 block_1580_1860
private theorem block_824_1860 : Covers 824 1860 := join 1307 (by decide +kernel) block_824_1306 block_1308_1860
private theorem block_4_1860 : Covers 4 1860 := join 823 (by decide +kernel) block_4_822 block_824_1860
private theorem block_1862_1866 : Covers 1862 1866 :=
  restrictMap _ _ (tableMap 1862 [7,3,233,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1868_1870 : Covers 1868 1870 :=
  restrictMap _ _ (tableMap 1868 [467,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1862_1870 : Covers 1862 1870 := join 1867 (by decide +kernel) block_1862_1866 block_1868_1870
private theorem block_1872_1872 : Covers 1872 1872 :=
  restrictMap _ _ (tableMap 1872 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1862_1872 : Covers 1862 1872 := join 1871 (by decide +kernel) block_1862_1870 block_1872_1872
private theorem block_1874_1876 : Covers 1874 1876 :=
  restrictMap _ _ (tableMap 1874 [937,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1878_1878 : Covers 1878 1878 :=
  restrictMap _ _ (tableMap 1878 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1874_1878 : Covers 1874 1878 := join 1877 (by decide +kernel) block_1874_1876 block_1878_1878
private theorem block_1862_1878 : Covers 1862 1878 := join 1873 (by decide +kernel) block_1862_1872 block_1874_1878
private theorem block_1880_1888 : Covers 1880 1888 :=
  restrictMap _ _ (tableMap 1880 [5,11,941,7,3,13,23,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1890_1900 : Covers 1890 1900 :=
  restrictMap _ _ (tableMap 1890 [5,31,11,631,947,379,3,7,13,211,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1880_1900 : Covers 1880 1900 := join 1889 (by decide +kernel) block_1880_1888 block_1890_1900
private theorem block_1902_1906 : Covers 1902 1906 :=
  restrictMap _ _ (tableMap 1902 [3,11,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1908_1912 : Covers 1908 1912 :=
  restrictMap _ _ (tableMap 1908 [3,23,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1902_1912 : Covers 1902 1912 := join 1907 (by decide +kernel) block_1902_1906 block_1908_1912
private theorem block_1880_1912 : Covers 1880 1912 := join 1901 (by decide +kernel) block_1880_1900 block_1902_1912
private theorem block_1862_1912 : Covers 1862 1912 := join 1879 (by decide +kernel) block_1862_1878 block_1880_1912
private theorem block_1914_1930 : Covers 1914 1930 :=
  restrictMap _ _ (tableMap 1914 [11,383,479,71,137,19,5,17,31,641,13,7,3,41,241,643,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1932_1932 : Covers 1932 1932 :=
  restrictMap _ _ (tableMap 1932 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1914_1932 : Covers 1914 1932 := join 1931 (by decide +kernel) block_1914_1930 block_1932_1932
private theorem block_1934_1948 : Covers 1934 1948 :=
  restrictMap _ _ (tableMap 1934 [967,43,11,13,17,277,5,647,971,29,3,389,7,59,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1914_1948 : Covers 1914 1948 := join 1933 (by decide +kernel) block_1914_1932 block_1934_1948
private theorem block_1950_1950 : Covers 1950 1950 :=
  restrictMap _ _ (tableMap 1950 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_1952_1972 : Covers 1952 1972 :=
  restrictMap _ _ (tableMap 1952 [61,31,977,17,163,19,11,653,7,37,109,13,491,131,983,281,3,179,5,73,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1950_1972 : Covers 1950 1972 := join 1951 (by decide +kernel) block_1950_1950 block_1952_1972
private theorem block_1914_1972 : Covers 1914 1972 := join 1949 (by decide +kernel) block_1914_1948 block_1950_1972
private theorem block_1974_1978 : Covers 1974 1978 :=
  restrictMap _ _ (tableMap 1974 [3,5,13,659,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1980_1986 : Covers 1980 1986 :=
  restrictMap _ _ (tableMap 1980 [3,7,991,661,31,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1974_1986 : Covers 1974 1986 := join 1979 (by decide +kernel) block_1974_1978 block_1980_1986
private theorem block_1988_1992 : Covers 1988 1992 :=
  restrictMap _ _ (tableMap 1988 [7,3,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1994_1996 : Covers 1994 1996 :=
  restrictMap _ _ (tableMap 1994 [997,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1988_1996 : Covers 1988 1996 := join 1993 (by decide +kernel) block_1988_1992 block_1994_1996
private theorem block_1974_1996 : Covers 1974 1996 := join 1987 (by decide +kernel) block_1974_1986 block_1988_1996
private theorem block_1914_1996 : Covers 1914 1996 := join 1973 (by decide +kernel) block_1914_1972 block_1974_1996
private theorem block_1862_1996 : Covers 1862 1996 := join 1913 (by decide +kernel) block_1862_1912 block_1914_1996
private theorem block_1998_1998 : Covers 1998 1998 :=
  restrictMap _ _ (tableMap 1998 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2000_2002 : Covers 2000 2002 :=
  restrictMap _ _ (tableMap 2000 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1998_2002 : Covers 1998 2002 := join 1999 (by decide +kernel) block_1998_1998 block_2000_2002
private theorem block_2004_2010 : Covers 2004 2010 :=
  restrictMap _ _ (tableMap 2004 [3,5,17,223,251,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_1998_2010 : Covers 1998 2010 := join 2003 (by decide +kernel) block_1998_2002 block_2004_2010
private theorem block_2012_2016 : Covers 2012 2016 :=
  restrictMap _ _ (tableMap 2012 [503,3,19,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2018_2026 : Covers 2018 2026 :=
  restrictMap _ _ (tableMap 2018 [1009,673,101,43,3,7,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2012_2026 : Covers 2012 2026 := join 2017 (by decide +kernel) block_2012_2016 block_2018_2026
private theorem block_1998_2026 : Covers 1998 2026 := join 2011 (by decide +kernel) block_1998_2010 block_2012_2026
private theorem block_2028_2028 : Covers 2028 2028 :=
  restrictMap _ _ (tableMap 2028 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2030_2038 : Covers 2030 2038 :=
  restrictMap _ _ (tableMap 2030 [5,677,127,19,3,11,509,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2028_2038 : Covers 2028 2038 := join 2029 (by decide +kernel) block_2028_2028 block_2030_2038
private theorem block_2040_2052 : Covers 2040 2052 :=
  restrictMap _ _ (tableMap 2040 [5,13,1021,227,73,409,11,23,2,683,41,7,3]) (by decide +kernel) (by decide +kernel)
private theorem block_2054_2062 : Covers 2054 2062 :=
  restrictMap _ _ (tableMap 2054 [13,137,257,11,3,29,5,229,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2040_2062 : Covers 2040 2062 := join 2053 (by decide +kernel) block_2040_2052 block_2054_2062
private theorem block_2028_2062 : Covers 2028 2062 := join 2039 (by decide +kernel) block_2028_2038 block_2040_2062
private theorem block_1998_2062 : Covers 1998 2062 := join 2027 (by decide +kernel) block_1998_2026 block_2028_2062
private theorem block_2064_2068 : Covers 2064 2068 :=
  restrictMap _ _ (tableMap 2064 [3,5,1033,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2070_2080 : Covers 2070 2080 :=
  restrictMap _ _ (tableMap 2070 [5,19,37,691,17,83,3,31,1039,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2064_2080 : Covers 2064 2080 := join 2069 (by decide +kernel) block_2064_2068 block_2070_2080
private theorem block_2082_2082 : Covers 2082 2082 :=
  restrictMap _ _ (tableMap 2082 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2064_2082 : Covers 2064 2082 := join 2081 (by decide +kernel) block_2064_2080 block_2082_2082
private theorem block_2084_2086 : Covers 2084 2086 :=
  restrictMap _ _ (tableMap 2084 [521,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2088_2088 : Covers 2088 2088 :=
  restrictMap _ _ (tableMap 2088 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2084_2088 : Covers 2084 2088 := join 2087 (by decide +kernel) block_2084_2086 block_2088_2088
private theorem block_2064_2088 : Covers 2064 2088 := join 2083 (by decide +kernel) block_2064_2082 block_2084_2088
private theorem block_2090_2098 : Covers 2090 2098 :=
  restrictMap _ _ (tableMap 2090 [5,17,523,7,3,419,131,233,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2100_2110 : Covers 2100 2110 :=
  restrictMap _ _ (tableMap 2100 [5,11,1051,701,263,421,3,7,17,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2090_2110 : Covers 2090 2110 := join 2099 (by decide +kernel) block_2090_2098 block_2100_2110
private theorem block_2112_2112 : Covers 2112 2112 :=
  restrictMap _ _ (tableMap 2112 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2114_2128 : Covers 2114 2128 :=
  restrictMap _ _ (tableMap 2114 [151,47,23,29,353,13,5,7,1061,11,3,17,1063,709,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2112_2128 : Covers 2112 2128 := join 2113 (by decide +kernel) block_2112_2112 block_2114_2128
private theorem block_2090_2128 : Covers 2090 2128 := join 2111 (by decide +kernel) block_2090_2110 block_2112_2128
private theorem block_2064_2128 : Covers 2064 2128 := join 2089 (by decide +kernel) block_2064_2088 block_2090_2128
private theorem block_1998_2128 : Covers 1998 2128 := join 2063 (by decide +kernel) block_1998_2062 block_2064_2128
private theorem block_1862_2128 : Covers 1862 2128 := join 1997 (by decide +kernel) block_1862_1996 block_1998_2128
private theorem block_2130_2130 : Covers 2130 2130 :=
  restrictMap _ _ (tableMap 2130 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2132_2136 : Covers 2132 2136 :=
  restrictMap _ _ (tableMap 2132 [13,3,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2130_2136 : Covers 2130 2136 := join 2131 (by decide +kernel) block_2130_2130 block_2132_2136
private theorem block_2138_2140 : Covers 2138 2140 :=
  restrictMap _ _ (tableMap 2138 [1069,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2130_2140 : Covers 2130 2140 := join 2137 (by decide +kernel) block_2130_2136 block_2138_2140
private theorem block_2142_2142 : Covers 2142 2142 :=
  restrictMap _ _ (tableMap 2142 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2144_2152 : Covers 2144 2152 :=
  restrictMap _ _ (tableMap 2144 [67,11,29,19,3,7,5,239,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2142_2152 : Covers 2142 2152 := join 2143 (by decide +kernel) block_2142_2142 block_2144_2152
private theorem block_2130_2152 : Covers 2130 2152 := join 2141 (by decide +kernel) block_2130_2140 block_2142_2152
private theorem block_2154_2160 : Covers 2154 2160 :=
  restrictMap _ _ (tableMap 2154 [3,5,7,719,13,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2162_2178 : Covers 2162 2178 :=
  restrictMap _ _ (tableMap 2162 [23,103,541,433,19,11,271,241,5,13,181,41,1087,3,17,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2154_2178 : Covers 2154 2178 := join 2161 (by decide +kernel) block_2154_2160 block_2162_2178
private theorem block_2180_2202 : Covers 2180 2202 :=
  restrictMap _ _ (tableMap 2180 [109,727,1091,37,7,19,1093,3,547,11,73,313,137,17,1097,439,61,13,157,733,5,31,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2204_2206 : Covers 2204 2206 :=
  restrictMap _ _ (tableMap 2204 [19,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2180_2206 : Covers 2180 2206 := join 2203 (by decide +kernel) block_2180_2202 block_2204_2206
private theorem block_2154_2206 : Covers 2154 2206 := join 2179 (by decide +kernel) block_2154_2178 block_2180_2206
private theorem block_2130_2206 : Covers 2130 2206 := join 2153 (by decide +kernel) block_2130_2152 block_2154_2206
private theorem block_2208_2212 : Covers 2208 2212 :=
  restrictMap _ _ (tableMap 2208 [3,47,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2214_2220 : Covers 2214 2220 :=
  restrictMap _ _ (tableMap 2214 [3,5,277,739,1109,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2208_2220 : Covers 2208 2220 := join 2213 (by decide +kernel) block_2208_2212 block_2214_2220
private theorem block_2222_2236 : Covers 2222 2236 :=
  restrictMap _ _ (tableMap 2222 [101,13,139,89,7,17,557,743,223,23,3,11,1117,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2208_2236 : Covers 2208 2236 := join 2221 (by decide +kernel) block_2208_2220 block_2222_2236
private theorem block_2238_2238 : Covers 2238 2238 :=
  restrictMap _ _ (tableMap 2238 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2240_2242 : Covers 2240 2242 :=
  restrictMap _ _ (tableMap 2240 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2238_2242 : Covers 2238 2242 := join 2239 (by decide +kernel) block_2238_2238 block_2240_2242
private theorem block_2208_2242 : Covers 2208 2242 := join 2237 (by decide +kernel) block_2208_2236 block_2238_2242
private theorem block_2244_2250 : Covers 2244 2250 :=
  restrictMap _ _ (tableMap 2244 [3,5,1123,7,281,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2252_2266 : Covers 2252 2266 :=
  restrictMap _ _ (tableMap 2252 [563,751,7,11,47,37,1129,251,113,17,3,31,283,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2244_2266 : Covers 2244 2266 := join 2251 (by decide +kernel) block_2244_2250 block_2252_2266
private theorem block_2268_2268 : Covers 2268 2268 :=
  restrictMap _ _ (tableMap 2268 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2270_2272 : Covers 2270 2272 :=
  restrictMap _ _ (tableMap 2270 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2268_2272 : Covers 2268 2272 := join 2269 (by decide +kernel) block_2268_2268 block_2270_2272
private theorem block_2244_2272 : Covers 2244 2272 := join 2267 (by decide +kernel) block_2244_2266 block_2268_2272
private theorem block_2208_2272 : Covers 2208 2272 := join 2243 (by decide +kernel) block_2208_2242 block_2244_2272
private theorem block_2130_2272 : Covers 2130 2272 := join 2207 (by decide +kernel) block_2130_2206 block_2208_2272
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
private theorem block_2274_2308 : Covers 2274 2308 := join 2293 (by decide +kernel) block_2274_2292 block_2294_2308
private theorem block_2310_2310 : Covers 2310 2310 :=
  restrictMap _ _ (tableMap 2310 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2312_2332 : Covers 2312 2332 :=
  restrictMap _ _ (tableMap 2312 [17,257,13,463,193,331,19,773,29,11,43,23,83,31,1163,179,3,137,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2310_2332 : Covers 2310 2332 := join 2311 (by decide +kernel) block_2310_2310 block_2312_2332
private theorem block_2334_2338 : Covers 2334 2338 :=
  restrictMap _ _ (tableMap 2334 [3,5,73,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2340_2340 : Covers 2340 2340 :=
  restrictMap _ _ (tableMap 2340 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2334_2340 : Covers 2334 2340 := join 2339 (by decide +kernel) block_2334_2338 block_2340_2340
private theorem block_2310_2340 : Covers 2310 2340 := join 2333 (by decide +kernel) block_2310_2332 block_2334_2340
private theorem block_2274_2340 : Covers 2274 2340 := join 2309 (by decide +kernel) block_2274_2308 block_2310_2340
private theorem block_2342_2346 : Covers 2342 2346 :=
  restrictMap _ _ (tableMap 2342 [1171,3,293,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2348_2350 : Covers 2348 2350 :=
  restrictMap _ _ (tableMap 2348 [587,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2342_2350 : Covers 2342 2350 := join 2347 (by decide +kernel) block_2342_2346 block_2348_2350
private theorem block_2352_2356 : Covers 2352 2356 :=
  restrictMap _ _ (tableMap 2352 [3,13,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2358_2370 : Covers 2358 2370 :=
  restrictMap _ _ (tableMap 2358 [131,337,5,787,1181,17,3,11,7,263,37,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2352_2370 : Covers 2352 2370 := join 2357 (by decide +kernel) block_2352_2356 block_2358_2370
private theorem block_2342_2370 : Covers 2342 2370 := join 2351 (by decide +kernel) block_2342_2350 block_2352_2370
private theorem block_2372_2376 : Covers 2372 2376 :=
  restrictMap _ _ (tableMap 2372 [593,3,1187,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2378_2380 : Covers 2378 2380 :=
  restrictMap _ _ (tableMap 2378 [29,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2372_2380 : Covers 2372 2380 := join 2377 (by decide +kernel) block_2372_2376 block_2378_2380
private theorem block_2382_2382 : Covers 2382 2382 :=
  restrictMap _ _ (tableMap 2382 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2384_2388 : Covers 2384 2388 :=
  restrictMap _ _ (tableMap 2384 [149,3,1193,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2382_2388 : Covers 2382 2388 := join 2383 (by decide +kernel) block_2382_2382 block_2384_2388
private theorem block_2372_2388 : Covers 2372 2388 := join 2381 (by decide +kernel) block_2372_2380 block_2382_2388
private theorem block_2342_2388 : Covers 2342 2388 := join 2371 (by decide +kernel) block_2342_2370 block_2372_2388
private theorem block_2274_2388 : Covers 2274 2388 := join 2341 (by decide +kernel) block_2274_2340 block_2342_2388
private theorem block_2130_2388 : Covers 2130 2388 := join 2273 (by decide +kernel) block_2130_2272 block_2274_2388
private theorem block_1862_2388 : Covers 1862 2388 := join 2129 (by decide +kernel) block_1862_2128 block_2130_2388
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
private theorem block_2390_2422 : Covers 2390 2422 := join 2411 (by decide +kernel) block_2390_2410 block_2412_2422
private theorem block_2424_2436 : Covers 2424 2436 :=
  restrictMap _ _ (tableMap 2424 [101,97,1213,809,607,7,3,11,19,811,1217,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2438_2440 : Covers 2438 2440 :=
  restrictMap _ _ (tableMap 2438 [23,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2424_2440 : Covers 2424 2440 := join 2437 (by decide +kernel) block_2424_2436 block_2438_2440
private theorem block_2442_2446 : Covers 2442 2446 :=
  restrictMap _ _ (tableMap 2442 [3,7,13,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2448_2458 : Covers 2448 2458 :=
  restrictMap _ _ (tableMap 2448 [17,31,5,19,613,11,3,491,307,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2442_2458 : Covers 2442 2458 := join 2447 (by decide +kernel) block_2442_2446 block_2448_2458
private theorem block_2424_2458 : Covers 2424 2458 := join 2441 (by decide +kernel) block_2424_2440 block_2442_2458
private theorem block_2390_2458 : Covers 2390 2458 := join 2423 (by decide +kernel) block_2390_2422 block_2424_2458
private theorem block_2460_2466 : Covers 2460 2466 :=
  restrictMap _ _ (tableMap 2460 [3,23,1231,821,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2468_2472 : Covers 2468 2472 :=
  restrictMap _ _ (tableMap 2468 [617,3,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2460_2472 : Covers 2460 2472 := join 2467 (by decide +kernel) block_2460_2466 block_2468_2472
private theorem block_2474_2476 : Covers 2474 2476 :=
  restrictMap _ _ (tableMap 2474 [1237,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2460_2476 : Covers 2460 2476 := join 2473 (by decide +kernel) block_2460_2472 block_2474_2476
private theorem block_2478_2502 : Covers 2478 2502 :=
  restrictMap _ _ (tableMap 2478 [59,37,31,827,17,191,23,7,11,829,311,19,83,47,89,277,29,499,13,227,1249,3,5,41,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2504_2520 : Covers 2504 2520 :=
  restrictMap _ _ (tableMap 2504 [313,167,7,23,3,13,5,31,157,359,419,503,17,839,1259,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2478_2520 : Covers 2478 2520 := join 2503 (by decide +kernel) block_2478_2502 block_2504_2520
private theorem block_2460_2520 : Covers 2460 2520 := join 2477 (by decide +kernel) block_2460_2476 block_2478_2520
private theorem block_2522_2530 : Covers 2522 2530 :=
  restrictMap _ _ (tableMap 2522 [13,29,631,5,3,7,79,281,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2532_2538 : Covers 2532 2538 :=
  restrictMap _ _ (tableMap 2532 [3,17,7,5,317,43,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2522_2538 : Covers 2522 2538 := join 2531 (by decide +kernel) block_2522_2530 block_2532_2538
private theorem block_2540_2542 : Covers 2540 2542 :=
  restrictMap _ _ (tableMap 2540 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2544_2548 : Covers 2544 2548 :=
  restrictMap _ _ (tableMap 2544 [3,5,19,283,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2540_2548 : Covers 2540 2548 := join 2543 (by decide +kernel) block_2540_2542 block_2544_2548
private theorem block_2522_2548 : Covers 2522 2548 := join 2539 (by decide +kernel) block_2522_2538 block_2540_2548
private theorem block_2460_2548 : Covers 2460 2548 := join 2521 (by decide +kernel) block_2460_2520 block_2522_2548
private theorem block_2390_2548 : Covers 2390 2548 := join 2459 (by decide +kernel) block_2390_2458 block_2460_2548
private theorem block_2550_2550 : Covers 2550 2550 :=
  restrictMap _ _ (tableMap 2550 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2552_2556 : Covers 2552 2556 :=
  restrictMap _ _ (tableMap 2552 [11,3,1277,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2550_2556 : Covers 2550 2556 := join 2551 (by decide +kernel) block_2550_2550 block_2552_2556
private theorem block_2558_2578 : Covers 2558 2578 :=
  restrictMap _ _ (tableMap 2558 [1279,853,5,13,61,11,641,19,1283,17,107,367,257,857,643,31,3,103,7,859,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2550_2578 : Covers 2550 2578 := join 2557 (by decide +kernel) block_2550_2556 block_2558_2578
private theorem block_2580_2590 : Covers 2580 2590 :=
  restrictMap _ _ (tableMap 2580 [5,29,1291,7,17,11,3,13,647,863,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2592_2592 : Covers 2592 2592 :=
  restrictMap _ _ (tableMap 2592 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2580_2592 : Covers 2580 2592 := join 2591 (by decide +kernel) block_2580_2590 block_2592_2592
private theorem block_2550_2592 : Covers 2550 2592 := join 2579 (by decide +kernel) block_2550_2578 block_2580_2592
private theorem block_2594_2608 : Covers 2594 2608 :=
  restrictMap _ _ (tableMap 2594 [1297,173,59,7,433,23,5,17,1301,19,3,521,1303,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2610_2616 : Covers 2610 2616 :=
  restrictMap _ _ (tableMap 2610 [3,7,653,13,1307,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2594_2616 : Covers 2594 2616 := join 2609 (by decide +kernel) block_2594_2608 block_2610_2616
private theorem block_2618_2620 : Covers 2618 2620 :=
  restrictMap _ _ (tableMap 2618 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2622_2632 : Covers 2622 2632 :=
  restrictMap _ _ (tableMap 2622 [19,43,41,7,13,37,3,11,5,877,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2618_2632 : Covers 2618 2632 := join 2621 (by decide +kernel) block_2618_2620 block_2622_2632
private theorem block_2594_2632 : Covers 2594 2632 := join 2617 (by decide +kernel) block_2594_2616 block_2618_2632
private theorem block_2550_2632 : Covers 2550 2632 := join 2593 (by decide +kernel) block_2550_2592 block_2594_2632
private theorem block_2634_2646 : Covers 2634 2646 :=
  restrictMap _ _ (tableMap 2634 [439,17,659,293,1319,7,3,19,1321,881,661,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2648_2656 : Covers 2648 2656 :=
  restrictMap _ _ (tableMap 2648 [331,883,53,11,3,7,1327,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2634_2656 : Covers 2634 2656 := join 2647 (by decide +kernel) block_2634_2646 block_2648_2656
private theorem block_2658_2658 : Covers 2658 2658 :=
  restrictMap _ _ (tableMap 2658 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2660_2662 : Covers 2660 2662 :=
  restrictMap _ _ (tableMap 2660 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2658_2662 : Covers 2658 2662 := join 2659 (by decide +kernel) block_2658_2658 block_2660_2662
private theorem block_2634_2662 : Covers 2634 2662 := join 2657 (by decide +kernel) block_2634_2656 block_2658_2662
private theorem block_2664_2670 : Covers 2664 2670 :=
  restrictMap _ _ (tableMap 2664 [3,5,31,7,23,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2672_2676 : Covers 2672 2676 :=
  restrictMap _ _ (tableMap 2672 [167,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2664_2676 : Covers 2664 2676 := join 2671 (by decide +kernel) block_2664_2670 block_2672_2676
private theorem block_2678_2682 : Covers 2678 2682 :=
  restrictMap _ _ (tableMap 2678 [13,3,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2684_2686 : Covers 2684 2686 :=
  restrictMap _ _ (tableMap 2684 [11,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2678_2686 : Covers 2678 2686 := join 2683 (by decide +kernel) block_2678_2682 block_2684_2686
private theorem block_2664_2686 : Covers 2664 2686 := join 2677 (by decide +kernel) block_2664_2676 block_2678_2686
private theorem block_2634_2686 : Covers 2634 2686 := join 2663 (by decide +kernel) block_2634_2662 block_2664_2686
private theorem block_2550_2686 : Covers 2550 2686 := join 2633 (by decide +kernel) block_2550_2632 block_2634_2686
private theorem block_2390_2686 : Covers 2390 2686 := join 2549 (by decide +kernel) block_2390_2548 block_2550_2686
private theorem block_2688_2688 : Covers 2688 2688 :=
  restrictMap _ _ (tableMap 2688 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2690_2692 : Covers 2690 2692 :=
  restrictMap _ _ (tableMap 2690 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2688_2692 : Covers 2688 2692 := join 2689 (by decide +kernel) block_2688_2688 block_2690_2692
private theorem block_2694_2698 : Covers 2694 2698 :=
  restrictMap _ _ (tableMap 2694 [3,5,337,29,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2688_2698 : Covers 2688 2698 := join 2693 (by decide +kernel) block_2688_2692 block_2694_2698
private theorem block_2700_2706 : Covers 2700 2706 :=
  restrictMap _ _ (tableMap 2700 [3,37,7,17,13,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2708_2710 : Covers 2708 2710 :=
  restrictMap _ _ (tableMap 2708 [677,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2700_2710 : Covers 2700 2710 := join 2707 (by decide +kernel) block_2700_2706 block_2708_2710
private theorem block_2688_2710 : Covers 2688 2710 := join 2699 (by decide +kernel) block_2688_2698 block_2700_2710
private theorem block_2712_2712 : Covers 2712 2712 :=
  restrictMap _ _ (tableMap 2712 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2714_2718 : Covers 2714 2718 :=
  restrictMap _ _ (tableMap 2714 [23,3,7,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2712_2718 : Covers 2712 2718 := join 2713 (by decide +kernel) block_2712_2712 block_2714_2718
private theorem block_2720_2728 : Covers 2720 2728 :=
  restrictMap _ _ (tableMap 2720 [5,907,1361,7,3,109,29,101,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2730_2730 : Covers 2730 2730 :=
  restrictMap _ _ (tableMap 2730 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2720_2730 : Covers 2720 2730 := join 2729 (by decide +kernel) block_2720_2728 block_2730_2730
private theorem block_2712_2730 : Covers 2712 2730 := join 2719 (by decide +kernel) block_2712_2718 block_2720_2730
private theorem block_2688_2730 : Covers 2688 2730 := join 2711 (by decide +kernel) block_2688_2710 block_2712_2730
private theorem block_2732_2740 : Covers 2732 2740 :=
  restrictMap _ _ (tableMap 2732 [683,911,1367,5,3,7,37,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2742_2748 : Covers 2742 2748 :=
  restrictMap _ _ (tableMap 2742 [3,13,7,5,1373,41,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2732_2748 : Covers 2732 2748 := join 2741 (by decide +kernel) block_2732_2740 block_2742_2748
private theorem block_2750_2752 : Covers 2750 2752 :=
  restrictMap _ _ (tableMap 2750 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2732_2752 : Covers 2732 2752 := join 2749 (by decide +kernel) block_2732_2748 block_2750_2752
private theorem block_2754_2766 : Covers 2754 2766 :=
  restrictMap _ _ (tableMap 2754 [17,19,13,919,7,31,3,11,1381,307,691,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2768_2776 : Covers 2768 2776 :=
  restrictMap _ _ (tableMap 2768 [173,13,277,17,3,47,19,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2754_2776 : Covers 2754 2776 := join 2767 (by decide +kernel) block_2754_2766 block_2768_2776
private theorem block_2732_2776 : Covers 2732 2776 := join 2753 (by decide +kernel) block_2732_2752 block_2754_2776
private theorem block_2778_2788 : Covers 2778 2788 :=
  restrictMap _ _ (tableMap 2778 [463,397,5,103,13,11,3,557,7,929,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2790_2790 : Covers 2790 2790 :=
  restrictMap _ _ (tableMap 2790 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2778_2790 : Covers 2778 2790 := join 2789 (by decide +kernel) block_2778_2788 block_2790_2790
private theorem block_2792_2796 : Covers 2792 2796 :=
  restrictMap _ _ (tableMap 2792 [349,3,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2798_2800 : Covers 2798 2800 :=
  restrictMap _ _ (tableMap 2798 [1399,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2792_2800 : Covers 2792 2800 := join 2797 (by decide +kernel) block_2792_2796 block_2798_2800
private theorem block_2778_2800 : Covers 2778 2800 := join 2791 (by decide +kernel) block_2778_2790 block_2792_2800
private theorem block_2732_2800 : Covers 2732 2800 := join 2777 (by decide +kernel) block_2732_2776 block_2778_2800
private theorem block_2688_2800 : Covers 2688 2800 := join 2731 (by decide +kernel) block_2688_2730 block_2732_2800
private theorem block_2802_2802 : Covers 2802 2802 :=
  restrictMap _ _ (tableMap 2802 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2804_2818 : Covers 2804 2818 :=
  restrictMap _ _ (tableMap 2804 [701,5,23,7,13,53,281,937,19,29,3,563,11,313,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2802_2818 : Covers 2802 2818 := join 2803 (by decide +kernel) block_2802_2802 block_2804_2818
private theorem block_2820_2832 : Covers 2820 2832 :=
  restrictMap _ _ (tableMap 2820 [3,13,17,941,353,113,157,11,7,23,5,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2802_2832 : Covers 2802 2832 := join 2819 (by decide +kernel) block_2802_2818 block_2820_2832
private theorem block_2834_2836 : Covers 2834 2836 :=
  restrictMap _ _ (tableMap 2834 [13,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2838_2842 : Covers 2838 2842 :=
  restrictMap _ _ (tableMap 2838 [3,17,5,947,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2834_2842 : Covers 2834 2842 := join 2837 (by decide +kernel) block_2834_2836 block_2838_2842
private theorem block_2802_2842 : Covers 2802 2842 := join 2833 (by decide +kernel) block_2802_2832 block_2834_2842
private theorem block_2844_2850 : Covers 2844 2850 :=
  restrictMap _ _ (tableMap 2844 [3,5,1423,13,89,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2852_2856 : Covers 2852 2856 :=
  restrictMap _ _ (tableMap 2852 [23,3,1427,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2844_2856 : Covers 2844 2856 := join 2851 (by decide +kernel) block_2844_2850 block_2852_2856
private theorem block_2858_2860 : Covers 2858 2860 :=
  restrictMap _ _ (tableMap 2858 [1429,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2862_2878 : Covers 2862 2878 :=
  restrictMap _ _ (tableMap 2862 [53,409,179,191,1433,47,239,19,5,11,359,13,3,23,719,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2858_2878 : Covers 2858 2878 := join 2861 (by decide +kernel) block_2858_2860 block_2862_2878
private theorem block_2844_2878 : Covers 2844 2878 := join 2857 (by decide +kernel) block_2844_2856 block_2858_2878
private theorem block_2802_2878 : Covers 2802 2878 := join 2843 (by decide +kernel) block_2802_2842 block_2844_2878
private theorem block_2880_2886 : Covers 2880 2886 :=
  restrictMap _ _ (tableMap 2880 [3,43,11,31,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2888_2896 : Covers 2888 2896 :=
  restrictMap _ _ (tableMap 2888 [19,107,17,7,3,11,1447,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2880_2896 : Covers 2880 2896 := join 2887 (by decide +kernel) block_2880_2886 block_2888_2896
private theorem block_2898_2902 : Covers 2898 2902 :=
  restrictMap _ _ (tableMap 2898 [3,13,5,967,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2904_2908 : Covers 2904 2908 :=
  restrictMap _ _ (tableMap 2904 [3,5,1453,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2898_2908 : Covers 2898 2908 := join 2903 (by decide +kernel) block_2898_2902 block_2904_2908
private theorem block_2880_2908 : Covers 2880 2908 := join 2897 (by decide +kernel) block_2880_2896 block_2898_2908
private theorem block_2910_2916 : Covers 2910 2916 :=
  restrictMap _ _ (tableMap 2910 [3,41,7,971,31,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2918_2926 : Covers 2918 2926 :=
  restrictMap _ _ (tableMap 2918 [1459,7,73,23,3,37,17,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2910_2926 : Covers 2910 2926 := join 2917 (by decide +kernel) block_2910_2916 block_2918_2926
private theorem block_2928_2938 : Covers 2928 2938 :=
  restrictMap _ _ (tableMap 2928 [61,29,5,977,733,7,3,587,367,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2940_2952 : Covers 2940 2952 :=
  restrictMap _ _ (tableMap 2940 [3,17,1471,109,23,19,491,7,11,983,5,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2928_2952 : Covers 2928 2952 := join 2939 (by decide +kernel) block_2928_2938 block_2940_2952
private theorem block_2910_2952 : Covers 2910 2952 := join 2927 (by decide +kernel) block_2910_2926 block_2928_2952
private theorem block_2880_2952 : Covers 2880 2952 := join 2909 (by decide +kernel) block_2880_2908 block_2910_2952
private theorem block_2802_2952 : Covers 2802 2952 := join 2879 (by decide +kernel) block_2802_2878 block_2880_2952
private theorem block_2688_2952 : Covers 2688 2952 := join 2801 (by decide +kernel) block_2688_2800 block_2802_2952
private theorem block_2390_2952 : Covers 2390 2952 := join 2687 (by decide +kernel) block_2390_2686 block_2688_2952
private theorem block_1862_2952 : Covers 1862 2952 := join 2389 (by decide +kernel) block_1862_2388 block_2390_2952
private theorem block_2954_2956 : Covers 2954 2956 :=
  restrictMap _ _ (tableMap 2954 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2958_2962 : Covers 2958 2962 :=
  restrictMap _ _ (tableMap 2958 [3,11,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2954_2962 : Covers 2954 2962 := join 2957 (by decide +kernel) block_2954_2956 block_2958_2962
private theorem block_2964_2968 : Covers 2964 2968 :=
  restrictMap _ _ (tableMap 2964 [3,5,1483,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2954_2968 : Covers 2954 2968 := join 2963 (by decide +kernel) block_2954_2962 block_2964_2968
private theorem block_2970_2970 : Covers 2970 2970 :=
  restrictMap _ _ (tableMap 2970 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_2972_2998 : Covers 2972 2998 :=
  restrictMap _ _ (tableMap 2972 [743,991,1487,17,31,13,1489,331,149,271,71,19,373,199,1493,29,83,61,5,997,11,41,3,599,7,37,2]) (by decide +kernel) (by decide +kernel)
private theorem block_2970_2998 : Covers 2970 2998 := join 2971 (by decide +kernel) block_2970_2970 block_2972_2998
private theorem block_2954_2998 : Covers 2954 2998 := join 2969 (by decide +kernel) block_2954_2968 block_2970_2998
private theorem block_3000_3000 : Covers 3000 3000 :=
  restrictMap _ _ (tableMap 3000 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3002_3010 : Covers 3002 3010 :=
  restrictMap _ _ (tableMap 3002 [19,7,751,5,3,31,47,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3000_3010 : Covers 3000 3010 := join 3001 (by decide +kernel) block_3000_3000 block_3002_3010
private theorem block_3012_3018 : Covers 3012 3018 :=
  restrictMap _ _ (tableMap 3012 [3,23,11,5,13,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3020_3022 : Covers 3020 3022 :=
  restrictMap _ _ (tableMap 3020 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3012_3022 : Covers 3012 3022 := join 3019 (by decide +kernel) block_3012_3018 block_3020_3022
private theorem block_3000_3022 : Covers 3000 3022 := join 3011 (by decide +kernel) block_3000_3010 block_3012_3022
private theorem block_2954_3022 : Covers 2954 3022 := join 2999 (by decide +kernel) block_2954_2998 block_3000_3022
private theorem block_3024_3036 : Covers 3024 3036 :=
  restrictMap _ _ (tableMap 3024 [7,11,17,1009,757,13,3,433,379,337,37,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3038_3040 : Covers 3038 3040 :=
  restrictMap _ _ (tableMap 3038 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3024_3040 : Covers 3024 3040 := join 3037 (by decide +kernel) block_3024_3036 block_3038_3040
private theorem block_3042_3048 : Covers 3042 3048 :=
  restrictMap _ _ (tableMap 3042 [3,17,761,5,1523,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3024_3048 : Covers 3024 3048 := join 3041 (by decide +kernel) block_3024_3040 block_3042_3048
private theorem block_3050_3060 : Covers 3050 3060 :=
  restrictMap _ _ (tableMap 3050 [5,113,7,43,3,13,191,1019,11,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3062_3066 : Covers 3062 3066 :=
  restrictMap _ _ (tableMap 3062 [1531,3,383,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3050_3066 : Covers 3050 3066 := join 3061 (by decide +kernel) block_3050_3060 block_3062_3066
private theorem block_3024_3066 : Covers 3024 3066 := join 3049 (by decide +kernel) block_3024_3048 block_3050_3066
private theorem block_3068_3078 : Covers 3068 3078 :=
  restrictMap _ _ (tableMap 3068 [13,11,307,37,3,7,29,5,769,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3080_3082 : Covers 3080 3082 :=
  restrictMap _ _ (tableMap 3080 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3068_3082 : Covers 3068 3082 := join 3079 (by decide +kernel) block_3068_3078 block_3080_3082
private theorem block_3084_3088 : Covers 3084 3088 :=
  restrictMap _ _ (tableMap 3084 [3,5,1543,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3090_3108 : Covers 3090 3108 :=
  restrictMap _ _ (tableMap 3090 [103,11,773,1031,7,619,43,19,1549,1033,31,443,3,29,97,5,1553,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3084_3108 : Covers 3084 3108 := join 3089 (by decide +kernel) block_3084_3088 block_3090_3108
private theorem block_3068_3108 : Covers 3068 3108 := join 3083 (by decide +kernel) block_3068_3082 block_3084_3108
private theorem block_3024_3108 : Covers 3024 3108 := join 3067 (by decide +kernel) block_3024_3066 block_3068_3108
private theorem block_2954_3108 : Covers 2954 3108 := join 3023 (by decide +kernel) block_2954_3022 block_3024_3108
private theorem block_3110_3118 : Covers 3110 3118 :=
  restrictMap _ _ (tableMap 3110 [5,17,389,11,3,7,19,1039,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3120_3120 : Covers 3120 3120 :=
  restrictMap _ _ (tableMap 3120 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3110_3120 : Covers 3110 3120 := join 3119 (by decide +kernel) block_3110_3118 block_3120_3120
private theorem block_3122_3136 : Covers 3122 3136 :=
  restrictMap _ _ (tableMap 3122 [223,347,71,5,521,53,17,7,313,31,3,13,1567,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3110_3136 : Covers 3110 3136 := join 3121 (by decide +kernel) block_3110_3120 block_3122_3136
private theorem block_3138_3162 : Covers 3138 3162 :=
  restrictMap _ _ (tableMap 3138 [523,43,157,349,1571,449,131,17,11,1049,787,47,3,23,197,1051,19,631,263,7,1579,13,5,29,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3164_3166 : Covers 3164 3166 :=
  restrictMap _ _ (tableMap 3164 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3138_3166 : Covers 3138 3166 := join 3163 (by decide +kernel) block_3138_3162 block_3164_3166
private theorem block_3110_3166 : Covers 3110 3166 := join 3137 (by decide +kernel) block_3110_3136 block_3138_3166
private theorem block_3168_3168 : Covers 3168 3168 :=
  restrictMap _ _ (tableMap 3168 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3170_3180 : Covers 3170 3180 :=
  restrictMap _ _ (tableMap 3170 [5,3,13,19,23,127,397,353,7,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3168_3180 : Covers 3168 3180 := join 3169 (by decide +kernel) block_3168_3168 block_3170_3180
private theorem block_3182_3186 : Covers 3182 3186 :=
  restrictMap _ _ (tableMap 3182 [37,3,199,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3188_3190 : Covers 3188 3190 :=
  restrictMap _ _ (tableMap 3188 [797,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3182_3190 : Covers 3182 3190 := join 3187 (by decide +kernel) block_3182_3186 block_3188_3190
private theorem block_3168_3190 : Covers 3168 3190 := join 3181 (by decide +kernel) block_3168_3180 block_3182_3190
private theorem block_3110_3190 : Covers 3110 3190 := join 3167 (by decide +kernel) block_3110_3166 block_3168_3190
private theorem block_3192_3202 : Covers 3192 3202 :=
  restrictMap _ _ (tableMap 3192 [7,31,1597,71,17,23,3,457,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3204_3208 : Covers 3204 3208 :=
  restrictMap _ _ (tableMap 3204 [3,5,7,1069,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3192_3208 : Covers 3192 3208 := join 3203 (by decide +kernel) block_3192_3202 block_3204_3208
private theorem block_3210_3216 : Covers 3210 3216 :=
  restrictMap _ _ (tableMap 3210 [3,13,11,7,1607,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3218_3220 : Covers 3218 3220 :=
  restrictMap _ _ (tableMap 3218 [1609,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3210_3220 : Covers 3210 3220 := join 3217 (by decide +kernel) block_3210_3216 block_3218_3220
private theorem block_3192_3220 : Covers 3192 3220 := join 3209 (by decide +kernel) block_3192_3208 block_3210_3220
private theorem block_3222_3228 : Covers 3222 3228 :=
  restrictMap _ _ (tableMap 3222 [3,11,13,5,1613,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3230_3250 : Covers 3230 3250 :=
  restrictMap _ _ (tableMap 3230 [17,359,101,53,11,647,809,13,1619,41,5,463,1621,23,811,59,3,191,7,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3222_3250 : Covers 3222 3250 := join 3229 (by decide +kernel) block_3222_3228 block_3230_3250
private theorem block_3252_3252 : Covers 3252 3252 :=
  restrictMap _ _ (tableMap 3252 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3254_3256 : Covers 3254 3256 :=
  restrictMap _ _ (tableMap 3254 [1627,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3252_3256 : Covers 3252 3256 := join 3253 (by decide +kernel) block_3252_3252 block_3254_3256
private theorem block_3222_3256 : Covers 3222 3256 := join 3251 (by decide +kernel) block_3222_3250 block_3252_3256
private theorem block_3192_3256 : Covers 3192 3256 := join 3221 (by decide +kernel) block_3192_3220 block_3222_3256
private theorem block_3110_3256 : Covers 3110 3256 := join 3191 (by decide +kernel) block_3110_3190 block_3192_3256
private theorem block_2954_3256 : Covers 2954 3256 := join 3109 (by decide +kernel) block_2954_3108 block_3110_3256
private theorem block_3258_3258 : Covers 3258 3258 :=
  restrictMap _ _ (tableMap 3258 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3260_3270 : Covers 3260 3270 :=
  restrictMap _ _ (tableMap 3260 [5,1087,7,13,3,653,23,11,19,467,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3258_3270 : Covers 3258 3270 := join 3259 (by decide +kernel) block_3258_3258 block_3260_3270
private theorem block_3272_3298 : Covers 3272 3298 :=
  restrictMap _ _ (tableMap 3272 [409,1091,1637,131,13,29,149,1093,41,17,547,67,821,73,31,19,137,11,5,1097,823,37,3,659,103,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3258_3298 : Covers 3258 3298 := join 3271 (by decide +kernel) block_3258_3270 block_3272_3298
private theorem block_3300_3300 : Covers 3300 3300 :=
  restrictMap _ _ (tableMap 3300 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3302_3306 : Covers 3302 3306 :=
  restrictMap _ _ (tableMap 3302 [13,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3300_3306 : Covers 3300 3306 := join 3301 (by decide +kernel) block_3300_3300 block_3302_3306
private theorem block_3258_3306 : Covers 3258 3306 := join 3299 (by decide +kernel) block_3258_3298 block_3300_3306
private theorem block_3308_3312 : Covers 3308 3312 :=
  restrictMap _ _ (tableMap 3308 [827,3,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3314_3318 : Covers 3314 3318 :=
  restrictMap _ _ (tableMap 3314 [1657,3,829,31,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3308_3318 : Covers 3308 3318 := join 3313 (by decide +kernel) block_3308_3312 block_3314_3318
private theorem block_3320_3322 : Covers 3320 3322 :=
  restrictMap _ _ (tableMap 3320 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3324_3328 : Covers 3324 3328 :=
  restrictMap _ _ (tableMap 3324 [3,5,1663,1109,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3320_3328 : Covers 3320 3328 := join 3323 (by decide +kernel) block_3320_3322 block_3324_3328
private theorem block_3308_3328 : Covers 3308 3328 := join 3319 (by decide +kernel) block_3308_3318 block_3320_3328
private theorem block_3258_3328 : Covers 3258 3328 := join 3307 (by decide +kernel) block_3258_3306 block_3308_3328
private theorem block_3330_3330 : Covers 3330 3330 :=
  restrictMap _ _ (tableMap 3330 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3332_3342 : Covers 3332 3342 :=
  restrictMap _ _ (tableMap 3332 [17,11,1667,23,3,47,1669,7,5,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3330_3342 : Covers 3330 3342 := join 3331 (by decide +kernel) block_3330_3330 block_3332_3342
private theorem block_3344_3346 : Covers 3344 3346 :=
  restrictMap _ _ (tableMap 3344 [11,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3330_3346 : Covers 3330 3346 := join 3343 (by decide +kernel) block_3330_3342 block_3344_3346
private theorem block_3348_3358 : Covers 3348 3358 :=
  restrictMap _ _ (tableMap 3348 [31,17,5,1117,419,7,3,11,839,373,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3360_3360 : Covers 3360 3360 :=
  restrictMap _ _ (tableMap 3360 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3348_3360 : Covers 3348 3360 := join 3359 (by decide +kernel) block_3348_3358 block_3360_3360
private theorem block_3330_3360 : Covers 3330 3360 := join 3347 (by decide +kernel) block_3330_3346 block_3348_3360
private theorem block_3362_3370 : Covers 3362 3370 :=
  restrictMap _ _ (tableMap 3362 [41,19,29,5,3,7,421,1123,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3372_3372 : Covers 3372 3372 :=
  restrictMap _ _ (tableMap 3372 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3362_3372 : Covers 3362 3372 := join 3371 (by decide +kernel) block_3362_3370 block_3372_3372
private theorem block_3374_3388 : Covers 3374 3388 :=
  restrictMap _ _ (tableMap 3374 [241,5,211,11,3,31,13,7,19,17,47,677,1693,1129,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3390_3390 : Covers 3390 3390 :=
  restrictMap _ _ (tableMap 3390 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3374_3390 : Covers 3374 3390 := join 3389 (by decide +kernel) block_3374_3388 block_3390_3390
private theorem block_3362_3390 : Covers 3362 3390 := join 3373 (by decide +kernel) block_3362_3372 block_3374_3390
private theorem block_3330_3390 : Covers 3330 3390 := join 3361 (by decide +kernel) block_3330_3360 block_3362_3390
private theorem block_3258_3390 : Covers 3258 3390 := join 3329 (by decide +kernel) block_3258_3328 block_3330_3390
private theorem block_3392_3406 : Covers 3392 3406 :=
  restrictMap _ _ (tableMap 3392 [53,13,1697,7,283,43,1699,11,17,19,3,41,23,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3408_3412 : Covers 3408 3412 :=
  restrictMap _ _ (tableMap 3408 [3,7,5,379,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3392_3412 : Covers 3392 3412 := join 3407 (by decide +kernel) block_3392_3406 block_3408_3412
private theorem block_3414_3432 : Covers 3414 3432 :=
  restrictMap _ _ (tableMap 3414 [569,683,61,17,1709,13,3,11,29,7,107,137,571,23,857,127,5,47,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3392_3432 : Covers 3392 3432 := join 3413 (by decide +kernel) block_3392_3412 block_3414_3432
private theorem block_3434_3448 : Covers 3434 3448 :=
  restrictMap _ _ (tableMap 3434 [17,229,859,7,191,19,5,31,1721,11,3,13,1723,383,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3450_3456 : Covers 3450 3456 :=
  restrictMap _ _ (tableMap 3450 [3,7,863,1151,11,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3434_3456 : Covers 3434 3456 := join 3449 (by decide +kernel) block_3434_3448 block_3450_3456
private theorem block_3392_3456 : Covers 3392 3456 := join 3433 (by decide +kernel) block_3392_3432 block_3434_3456
private theorem block_3458_3460 : Covers 3458 3460 :=
  restrictMap _ _ (tableMap 3458 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3462_3462 : Covers 3462 3462 :=
  restrictMap _ _ (tableMap 3462 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3458_3462 : Covers 3458 3462 := join 3461 (by decide +kernel) block_3458_3460 block_3462_3462
private theorem block_3464_3466 : Covers 3464 3466 :=
  restrictMap _ _ (tableMap 3464 [433,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3468_3468 : Covers 3468 3468 :=
  restrictMap _ _ (tableMap 3468 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3464_3468 : Covers 3464 3468 := join 3467 (by decide +kernel) block_3464_3466 block_3468_3468
private theorem block_3458_3468 : Covers 3458 3468 := join 3463 (by decide +kernel) block_3458_3462 block_3464_3468
private theorem block_3392_3468 : Covers 3392 3468 := join 3457 (by decide +kernel) block_3392_3456 block_3458_3468
private theorem block_3470_3490 : Covers 3470 3490 :=
  restrictMap _ _ (tableMap 3470 [5,13,7,23,193,139,11,19,37,71,29,59,1741,43,67,17,3,317,109,1163,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3492_3498 : Covers 3492 3498 :=
  restrictMap _ _ (tableMap 3492 [3,7,1747,5,19,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3470_3498 : Covers 3470 3498 := join 3491 (by decide +kernel) block_3470_3490 block_3492_3498
private theorem block_3500_3510 : Covers 3500 3510 :=
  restrictMap _ _ (tableMap 3500 [5,389,17,31,3,701,1753,7,877,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3512_3516 : Covers 3512 3516 :=
  restrictMap _ _ (tableMap 3512 [439,3,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3500_3516 : Covers 3500 3516 := join 3511 (by decide +kernel) block_3500_3510 block_3512_3516
private theorem block_3470_3516 : Covers 3470 3516 := join 3499 (by decide +kernel) block_3470_3498 block_3500_3516
private theorem block_3518_3526 : Covers 3518 3526 :=
  restrictMap _ _ (tableMap 3518 [1759,17,11,7,3,13,881,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3528_3528 : Covers 3528 3528 :=
  restrictMap _ _ (tableMap 3528 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3518_3528 : Covers 3518 3528 := join 3527 (by decide +kernel) block_3518_3526 block_3528_3528
private theorem block_3530_3532 : Covers 3530 3532 :=
  restrictMap _ _ (tableMap 3530 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3534_3538 : Covers 3534 3538 :=
  restrictMap _ _ (tableMap 3534 [3,5,13,131,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3530_3538 : Covers 3530 3538 := join 3533 (by decide +kernel) block_3530_3532 block_3534_3538
private theorem block_3518_3538 : Covers 3518 3538 := join 3529 (by decide +kernel) block_3518_3528 block_3530_3538
private theorem block_3470_3538 : Covers 3470 3538 := join 3517 (by decide +kernel) block_3470_3516 block_3518_3538
private theorem block_3392_3538 : Covers 3392 3538 := join 3469 (by decide +kernel) block_3392_3468 block_3470_3538
private theorem block_3258_3538 : Covers 3258 3538 := join 3391 (by decide +kernel) block_3258_3390 block_3392_3538
private theorem block_2954_3538 : Covers 2954 3538 := join 3257 (by decide +kernel) block_2954_3256 block_3258_3538
private theorem block_3540_3540 : Covers 3540 3540 :=
  restrictMap _ _ (tableMap 3540 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3542_3546 : Covers 3542 3546 :=
  restrictMap _ _ (tableMap 3542 [7,3,443,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3540_3546 : Covers 3540 3546 := join 3541 (by decide +kernel) block_3540_3540 block_3542_3546
private theorem block_3548_3556 : Covers 3548 3556 :=
  restrictMap _ _ (tableMap 3548 [887,7,71,53,3,11,1777,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3540_3556 : Covers 3540 3556 := join 3547 (by decide +kernel) block_3540_3546 block_3548_3556
private theorem block_3558_3558 : Covers 3558 3558 :=
  restrictMap _ _ (tableMap 3558 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3560_3570 : Covers 3560 3570 :=
  restrictMap _ _ (tableMap 3560 [5,1187,13,7,3,23,1783,29,223,43,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3558_3570 : Covers 3558 3570 := join 3559 (by decide +kernel) block_3558_3558 block_3560_3570
private theorem block_3540_3570 : Covers 3540 3570 := join 3557 (by decide +kernel) block_3540_3556 block_3558_3570
private theorem block_3572_3580 : Covers 3572 3580 :=
  restrictMap _ _ (tableMap 3572 [19,397,1787,5,3,7,1789,1193,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3582_3582 : Covers 3582 3582 :=
  restrictMap _ _ (tableMap 3582 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3572_3582 : Covers 3572 3582 := join 3581 (by decide +kernel) block_3572_3580 block_3582_3582
private theorem block_3584_3592 : Covers 3584 3592 :=
  restrictMap _ _ (tableMap 3584 [7,239,11,17,3,37,5,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3594_3606 : Covers 3594 3606 :=
  restrictMap _ _ (tableMap 3594 [599,719,29,11,7,59,3,13,1801,1201,17,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3584_3606 : Covers 3584 3606 := join 3593 (by decide +kernel) block_3584_3592 block_3594_3606
private theorem block_3572_3606 : Covers 3572 3606 := join 3583 (by decide +kernel) block_3572_3582 block_3584_3606
private theorem block_3540_3606 : Covers 3540 3606 := join 3571 (by decide +kernel) block_3540_3570 block_3572_3606
private theorem block_3608_3612 : Covers 3608 3612 :=
  restrictMap _ _ (tableMap 3608 [11,3,5,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3614_3616 : Covers 3614 3616 :=
  restrictMap _ _ (tableMap 3614 [13,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3608_3616 : Covers 3608 3616 := join 3613 (by decide +kernel) block_3608_3612 block_3614_3616
private theorem block_3618_3622 : Covers 3618 3622 :=
  restrictMap _ _ (tableMap 3618 [3,7,5,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3608_3622 : Covers 3608 3622 := join 3617 (by decide +kernel) block_3608_3616 block_3618_3622
private theorem block_3624_3630 : Covers 3624 3630 :=
  restrictMap _ _ (tableMap 3624 [3,5,7,13,907,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3632_3636 : Covers 3632 3636 :=
  restrictMap _ _ (tableMap 3632 [227,3,23,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3624_3636 : Covers 3624 3636 := join 3631 (by decide +kernel) block_3624_3630 block_3632_3636
private theorem block_3608_3636 : Covers 3608 3636 := join 3623 (by decide +kernel) block_3608_3622 block_3624_3636
private theorem block_3638_3642 : Covers 3638 3642 :=
  restrictMap _ _ (tableMap 3638 [17,3,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3644_3658 : Covers 3644 3658 :=
  restrictMap _ _ (tableMap 3644 [911,5,1823,521,3,41,73,1217,11,13,7,17,457,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3638_3658 : Covers 3638 3658 := join 3643 (by decide +kernel) block_3638_3642 block_3644_3658
private theorem block_3660_3670 : Covers 3660 3670 :=
  restrictMap _ _ (tableMap 3660 [5,523,1831,11,229,733,3,19,7,1223,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3672_3672 : Covers 3672 3672 :=
  restrictMap _ _ (tableMap 3672 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3660_3672 : Covers 3660 3672 := join 3671 (by decide +kernel) block_3660_3670 block_3672_3672
private theorem block_3638_3672 : Covers 3638 3672 := join 3659 (by decide +kernel) block_3638_3658 block_3660_3672
private theorem block_3608_3672 : Covers 3608 3672 := join 3637 (by decide +kernel) block_3608_3636 block_3638_3672
private theorem block_3540_3672 : Covers 3540 3672 := join 3607 (by decide +kernel) block_3540_3606 block_3608_3672
private theorem block_3674_3676 : Covers 3674 3676 :=
  restrictMap _ _ (tableMap 3674 [11,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3678_3690 : Covers 3678 3690 :=
  restrictMap _ _ (tableMap 3678 [613,13,5,409,7,29,3,11,19,1229,461,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3674_3690 : Covers 3674 3690 := join 3677 (by decide +kernel) block_3674_3676 block_3678_3690
private theorem block_3692_3696 : Covers 3692 3696 :=
  restrictMap _ _ (tableMap 3692 [13,3,1847,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3674_3696 : Covers 3674 3696 := join 3691 (by decide +kernel) block_3674_3690 block_3692_3696
private theorem block_3698_3700 : Covers 3698 3700 :=
  restrictMap _ _ (tableMap 3698 [43,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3702_3708 : Covers 3702 3708 :=
  restrictMap _ _ (tableMap 3702 [3,7,463,5,17,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3698_3708 : Covers 3698 3708 := join 3701 (by decide +kernel) block_3698_3700 block_3702_3708
private theorem block_3674_3708 : Covers 3674 3708 := join 3697 (by decide +kernel) block_3674_3696 block_3698_3708
private theorem block_3710_3718 : Covers 3710 3718 :=
  restrictMap _ _ (tableMap 3710 [5,1237,29,47,3,743,929,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3720_3726 : Covers 3720 3726 :=
  restrictMap _ _ (tableMap 3720 [3,61,1861,17,7,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3710_3726 : Covers 3710 3726 := join 3719 (by decide +kernel) block_3710_3718 block_3720_3726
private theorem block_3728_3732 : Covers 3728 3732 :=
  restrictMap _ _ (tableMap 3728 [233,3,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3734_3738 : Covers 3734 3738 :=
  restrictMap _ _ (tableMap 3734 [1867,3,467,37,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3728_3738 : Covers 3728 3738 := join 3733 (by decide +kernel) block_3728_3732 block_3734_3738
private theorem block_3710_3738 : Covers 3710 3738 := join 3727 (by decide +kernel) block_3710_3726 block_3728_3738
private theorem block_3674_3738 : Covers 3674 3738 := join 3709 (by decide +kernel) block_3674_3708 block_3710_3738
private theorem block_3740_3760 : Covers 3740 3760 :=
  restrictMap _ _ (tableMap 3740 [11,29,1871,19,3,107,1873,1249,937,23,5,31,67,139,1877,751,313,13,1879,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3762_3766 : Covers 3762 3766 :=
  restrictMap _ _ (tableMap 3762 [3,53,941,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3740_3766 : Covers 3740 3766 := join 3761 (by decide +kernel) block_3740_3760 block_3762_3766
private theorem block_3768_3768 : Covers 3768 3768 :=
  restrictMap _ _ (tableMap 3768 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3770_3778 : Covers 3770 3778 :=
  restrictMap _ _ (tableMap 3770 [5,419,23,7,3,151,59,1259,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3768_3778 : Covers 3768 3778 := join 3769 (by decide +kernel) block_3768_3768 block_3770_3778
private theorem block_3740_3778 : Covers 3740 3778 := join 3767 (by decide +kernel) block_3740_3766 block_3768_3778
private theorem block_3780_3792 : Covers 3780 3792 :=
  restrictMap _ _ (tableMap 3780 [3,19,31,13,11,757,631,7,947,421,5,17,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3794_3796 : Covers 3794 3796 :=
  restrictMap _ _ (tableMap 3794 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3780_3796 : Covers 3780 3796 := join 3793 (by decide +kernel) block_3780_3792 block_3794_3796
private theorem block_3798_3802 : Covers 3798 3802 :=
  restrictMap _ _ (tableMap 3798 [3,29,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3804_3820 : Covers 3804 3820 :=
  restrictMap _ _ (tableMap 3804 [317,761,11,47,17,13,5,37,953,31,1907,7,3,347,23,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3798_3820 : Covers 3798 3820 := join 3803 (by decide +kernel) block_3798_3802 block_3804_3820
private theorem block_3780_3820 : Covers 3780 3820 := join 3797 (by decide +kernel) block_3780_3796 block_3798_3820
private theorem block_3740_3820 : Covers 3740 3820 := join 3779 (by decide +kernel) block_3740_3778 block_3780_3820
private theorem block_3674_3820 : Covers 3674 3820 := join 3739 (by decide +kernel) block_3674_3738 block_3740_3820
private theorem block_3540_3820 : Covers 3540 3820 := join 3673 (by decide +kernel) block_3540_3672 block_3674_3820
private theorem block_3822_3822 : Covers 3822 3822 :=
  restrictMap _ _ (tableMap 3822 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3824_3832 : Covers 3824 3832 :=
  restrictMap _ _ (tableMap 3824 [239,17,1913,43,3,7,5,1277,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3822_3832 : Covers 3822 3832 := join 3823 (by decide +kernel) block_3822_3822 block_3824_3832
private theorem block_3834_3846 : Covers 3834 3846 :=
  restrictMap _ _ (tableMap 3834 [71,13,137,1279,19,11,3,23,17,7,31,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3822_3846 : Covers 3822 3846 := join 3833 (by decide +kernel) block_3822_3832 block_3834_3846
private theorem block_3848_3850 : Covers 3848 3850 :=
  restrictMap _ _ (tableMap 3848 [13,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3852_3852 : Covers 3852 3852 :=
  restrictMap _ _ (tableMap 3852 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3848_3852 : Covers 3848 3852 := join 3851 (by decide +kernel) block_3848_3850 block_3852_3852
private theorem block_3822_3852 : Covers 3822 3852 := join 3847 (by decide +kernel) block_3822_3846 block_3848_3852
private theorem block_3854_3862 : Covers 3854 3862 :=
  restrictMap _ _ (tableMap 3854 [41,257,241,7,3,17,5,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3864_3876 : Covers 3864 3876 :=
  restrictMap _ _ (tableMap 3864 [7,773,1933,1289,967,53,3,79,11,1291,13,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3854_3876 : Covers 3854 3876 := join 3863 (by decide +kernel) block_3854_3862 block_3864_3876
private theorem block_3878_3880 : Covers 3878 3880 :=
  restrictMap _ _ (tableMap 3878 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3882_3888 : Covers 3882 3888 :=
  restrictMap _ _ (tableMap 3882 [3,11,971,5,29,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3878_3888 : Covers 3878 3888 := join 3881 (by decide +kernel) block_3878_3880 block_3882_3888
private theorem block_3854_3888 : Covers 3854 3888 := join 3877 (by decide +kernel) block_3854_3876 block_3878_3888
private theorem block_3822_3888 : Covers 3822 3888 := join 3853 (by decide +kernel) block_3822_3852 block_3854_3888
private theorem block_3890_3906 : Covers 3890 3906 :=
  restrictMap _ _ (tableMap 3890 [5,1297,7,17,3,19,487,433,1949,557,13,47,1951,1301,61,11,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3908_3910 : Covers 3908 3910 :=
  restrictMap _ _ (tableMap 3908 [977,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3890_3910 : Covers 3890 3910 := join 3907 (by decide +kernel) block_3890_3906 block_3908_3910
private theorem block_3912_3916 : Covers 3912 3916 :=
  restrictMap _ _ (tableMap 3912 [3,7,19,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3890_3916 : Covers 3890 3916 := join 3911 (by decide +kernel) block_3890_3910 block_3912_3916
private theorem block_3918_3918 : Covers 3918 3918 :=
  restrictMap _ _ (tableMap 3918 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3920_3922 : Covers 3920 3922 :=
  restrictMap _ _ (tableMap 3920 [5,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3918_3922 : Covers 3918 3922 := join 3919 (by decide +kernel) block_3918_3918 block_3920_3922
private theorem block_3890_3922 : Covers 3890 3922 := join 3917 (by decide +kernel) block_3890_3916 block_3918_3922
private theorem block_3924_3928 : Covers 3924 3928 :=
  restrictMap _ _ (tableMap 3924 [3,5,13,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3930_3930 : Covers 3930 3930 :=
  restrictMap _ _ (tableMap 3930 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_3924_3930 : Covers 3924 3930 := join 3929 (by decide +kernel) block_3924_3928 block_3930_3930
private theorem block_3932_3942 : Covers 3932 3942 :=
  restrictMap _ _ (tableMap 3932 [983,19,7,787,3,31,11,13,5,563,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3944_3946 : Covers 3944 3946 :=
  restrictMap _ _ (tableMap 3944 [17,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3932_3946 : Covers 3932 3946 := join 3943 (by decide +kernel) block_3932_3942 block_3944_3946
private theorem block_3924_3946 : Covers 3924 3946 := join 3931 (by decide +kernel) block_3924_3930 block_3932_3946
private theorem block_3890_3946 : Covers 3890 3946 := join 3923 (by decide +kernel) block_3890_3922 block_3924_3946
private theorem block_3822_3946 : Covers 3822 3946 := join 3889 (by decide +kernel) block_3822_3888 block_3890_3946
private theorem block_3948_3966 : Covers 3948 3966 :=
  restrictMap _ _ (tableMap 3948 [47,11,79,439,19,59,659,5,23,1319,1979,37,3,17,7,1321,991,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3968_3988 : Covers 3968 3988 :=
  restrictMap _ _ (tableMap 3968 [31,7,397,19,331,29,1987,53,71,41,13,23,5,1327,11,569,3,797,1993,443,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3948_3988 : Covers 3948 3988 := join 3967 (by decide +kernel) block_3948_3966 block_3968_3988
private theorem block_3990_4000 : Covers 3990 4000 :=
  restrictMap _ _ (tableMap 3990 [5,13,499,11,1997,17,3,7,1999,31,2]) (by decide +kernel) (by decide +kernel)
private theorem block_3948_4000 : Covers 3948 4000 := join 3989 (by decide +kernel) block_3948_3988 block_3990_4000
private theorem block_4002_4002 : Covers 4002 4002 :=
  restrictMap _ _ (tableMap 4002 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_4004_4006 : Covers 4004 4006 :=
  restrictMap _ _ (tableMap 4004 [7,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_4002_4006 : Covers 4002 4006 := join 4003 (by decide +kernel) block_4002_4002 block_4004_4006
private theorem block_3948_4006 : Covers 3948 4006 := join 4001 (by decide +kernel) block_3948_4000 block_4002_4006
private theorem block_4008_4012 : Covers 4008 4012 :=
  restrictMap _ _ (tableMap 4008 [3,19,5,7,2]) (by decide +kernel) (by decide +kernel)
private theorem block_4014_4018 : Covers 4014 4018 :=
  restrictMap _ _ (tableMap 4014 [3,5,251,13,2]) (by decide +kernel) (by decide +kernel)
private theorem block_4008_4018 : Covers 4008 4018 := join 4013 (by decide +kernel) block_4008_4012 block_4014_4018
private theorem block_4020_4020 : Covers 4020 4020 :=
  restrictMap _ _ (tableMap 4020 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_4022_4026 : Covers 4022 4026 :=
  restrictMap _ _ (tableMap 4022 [2011,3,503,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_4020_4026 : Covers 4020 4026 := join 4021 (by decide +kernel) block_4020_4020 block_4022_4026
private theorem block_4008_4026 : Covers 4008 4026 := join 4019 (by decide +kernel) block_4008_4018 block_4020_4026
private theorem block_3948_4026 : Covers 3948 4026 := join 4007 (by decide +kernel) block_3948_4006 block_4008_4026
private theorem block_4028_4048 : Covers 4028 4048 :=
  restrictMap _ _ (tableMap 4028 [53,79,5,29,7,37,2017,269,1009,11,673,577,101,449,43,13,3,809,17,19,2]) (by decide +kernel) (by decide +kernel)
private theorem block_4050_4050 : Covers 4050 4050 :=
  restrictMap _ _ (tableMap 4050 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_4028_4050 : Covers 4028 4050 := join 4049 (by decide +kernel) block_4028_4048 block_4050_4050
private theorem block_4052_4056 : Covers 4052 4056 :=
  restrictMap _ _ (tableMap 4052 [1013,3,2027,5,2]) (by decide +kernel) (by decide +kernel)
private theorem block_4058_4072 : Covers 4058 4072 :=
  restrictMap _ _ (tableMap 4058 [2029,11,7,31,677,17,127,271,19,83,3,13,5,23,2]) (by decide +kernel) (by decide +kernel)
private theorem block_4052_4072 : Covers 4052 4072 := join 4057 (by decide +kernel) block_4052_4056 block_4058_4072
private theorem block_4028_4072 : Covers 4028 4072 := join 4051 (by decide +kernel) block_4028_4050 block_4052_4072
private theorem block_4074_4078 : Covers 4074 4078 :=
  restrictMap _ _ (tableMap 4074 [3,5,1019,151,2]) (by decide +kernel) (by decide +kernel)
private theorem block_4080_4090 : Covers 4080 4090 :=
  restrictMap _ _ (tableMap 4080 [5,11,13,1361,1021,19,3,61,7,29,2]) (by decide +kernel) (by decide +kernel)
private theorem block_4074_4090 : Covers 4074 4090 := join 4079 (by decide +kernel) block_4074_4078 block_4080_4090
private theorem block_4092_4092 : Covers 4092 4092 :=
  restrictMap _ _ (tableMap 4092 [2]) (by decide +kernel) (by decide +kernel)
private theorem block_4094_4096 : Covers 4094 4096 :=
  restrictMap _ _ (tableMap 4094 [23,3,2]) (by decide +kernel) (by decide +kernel)
private theorem block_4092_4096 : Covers 4092 4096 := join 4093 (by decide +kernel) block_4092_4092 block_4094_4096
private theorem block_4074_4096 : Covers 4074 4096 := join 4091 (by decide +kernel) block_4074_4090 block_4092_4096
private theorem block_4028_4096 : Covers 4028 4096 := join 4073 (by decide +kernel) block_4028_4072 block_4074_4096
private theorem block_3948_4096 : Covers 3948 4096 := join 4027 (by decide +kernel) block_3948_4026 block_4028_4096
private theorem block_3822_4096 : Covers 3822 4096 := join 3947 (by decide +kernel) block_3822_3946 block_3948_4096
private theorem block_3540_4096 : Covers 3540 4096 := join 3821 (by decide +kernel) block_3540_3820 block_3822_4096
private theorem block_2954_4096 : Covers 2954 4096 := join 3539 (by decide +kernel) block_2954_3538 block_3540_4096
private theorem block_1862_4096 : Covers 1862 4096 := join 2953 (by decide +kernel) block_1862_2952 block_2954_4096
private theorem block_4_4096 : Covers 4 4096 := join 1861 (by decide +kernel) block_4_1860 block_1862_4096

theorem target_bound : target_pred 4096 := by
  refine ⟨by norm_num,?_⟩
  intro a b ha hab hb hc
  obtain ⟨f,inj,v⟩ := block_4_4096 a b ha hab (by exact_mod_cast hb) hc
  exact ⟨f,fun m hm => v m (Finset.mem_Icc.mp hm),fun _ hi _ hj => inj (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hj)⟩
end SharpBounds
#print axioms SharpBounds.target_bound
