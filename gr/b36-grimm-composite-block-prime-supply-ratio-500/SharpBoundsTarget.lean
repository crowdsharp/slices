import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

noncomputable section
open Classical
local instance {α : Type} (P : α → Prop) : DecidablePred P := fun _ => Classical.propDecidable _

namespace SharpBounds

/-- Prime-Supply-to-Length Ratio Across Composite Runs of Length ≥ 5 up to 500: ω(∏_{m=p+1}^{q−1} m) / (q−p−1) ≥ C (`min_{p < q <= 503 consec primes, q - p - 1 >= 5} omega(prod_{m=p+1}^{q-1} m) / (q - p - 1) >= C  (sharp min 1.0 at [24, 28])`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p q : ℕ, 2 ≤ p ∧ p + 6 ≤ q ∧ q ≤ 503 ∧ Nat.Prime p ∧ Nat.Prime q ∧ (∀ m : ℕ, p < m ∧ m < q → ¬ Nat.Prime m) → C * (((q - p - 1 : ℕ) : ℝ)) ≤ ((((Finset.Icc 2 q).filter (fun r => Nat.Prime r ∧ ∃ m ∈ Finset.Icc (p + 1) (q - 1), r ∣ m)).card : ℕ) : ℝ)

end SharpBounds
end
namespace SharpBounds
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

private theorem block_4_4 : Covers 4 4 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-4) 0) (by decide +kernel) (by decide +kernel)
private theorem block_6_6 : Covers 6 6 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-6) 0) (by decide +kernel) (by decide +kernel)
private theorem block_4_6 : Covers 4 6 := join 5 (by decide +kernel) block_4_4 block_6_6
private theorem block_8_10 : Covers 8 10 :=
  restrictMap _ _ (fun m => ([2,3,5] : List ℕ).getD (m-8) 0) (by decide +kernel) (by decide +kernel)
private theorem block_4_10 : Covers 4 10 := join 7 (by decide +kernel) block_4_6 block_8_10
private theorem block_12_12 : Covers 12 12 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-12) 0) (by decide +kernel) (by decide +kernel)
private theorem block_14_16 : Covers 14 16 :=
  restrictMap _ _ (fun m => ([7,3,2] : List ℕ).getD (m-14) 0) (by decide +kernel) (by decide +kernel)
private theorem block_12_16 : Covers 12 16 := join 13 (by decide +kernel) block_12_12 block_14_16
private theorem block_18_18 : Covers 18 18 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-18) 0) (by decide +kernel) (by decide +kernel)
private theorem block_12_18 : Covers 12 18 := join 17 (by decide +kernel) block_12_16 block_18_18
private theorem block_4_18 : Covers 4 18 := join 11 (by decide +kernel) block_4_10 block_12_18
private theorem block_20_22 : Covers 20 22 :=
  restrictMap _ _ (fun m => ([5,3,2] : List ℕ).getD (m-20) 0) (by decide +kernel) (by decide +kernel)
private theorem block_24_28 : Covers 24 28 :=
  restrictMap _ _ (fun m => ([2,5,13,3,7] : List ℕ).getD (m-24) 0) (by decide +kernel) (by decide +kernel)
private theorem block_20_28 : Covers 20 28 := join 23 (by decide +kernel) block_20_22 block_24_28
private theorem block_30_30 : Covers 30 30 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-30) 0) (by decide +kernel) (by decide +kernel)
private theorem block_20_30 : Covers 20 30 := join 29 (by decide +kernel) block_20_28 block_30_30
private theorem block_32_36 : Covers 32 36 :=
  restrictMap _ _ (fun m => ([2,11,17,5,3] : List ℕ).getD (m-32) 0) (by decide +kernel) (by decide +kernel)
private theorem block_38_40 : Covers 38 40 :=
  restrictMap _ _ (fun m => ([19,3,2] : List ℕ).getD (m-38) 0) (by decide +kernel) (by decide +kernel)
private theorem block_32_40 : Covers 32 40 := join 37 (by decide +kernel) block_32_36 block_38_40
private theorem block_42_42 : Covers 42 42 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-42) 0) (by decide +kernel) (by decide +kernel)
private theorem block_32_42 : Covers 32 42 := join 41 (by decide +kernel) block_32_40 block_42_42
private theorem block_20_42 : Covers 20 42 := join 31 (by decide +kernel) block_20_30 block_32_42
private theorem block_4_42 : Covers 4 42 := join 19 (by decide +kernel) block_4_18 block_20_42
private theorem block_44_46 : Covers 44 46 :=
  restrictMap _ _ (fun m => ([11,3,2] : List ℕ).getD (m-44) 0) (by decide +kernel) (by decide +kernel)
private theorem block_48_52 : Covers 48 52 :=
  restrictMap _ _ (fun m => ([3,7,5,17,2] : List ℕ).getD (m-48) 0) (by decide +kernel) (by decide +kernel)
private theorem block_44_52 : Covers 44 52 := join 47 (by decide +kernel) block_44_46 block_48_52
private theorem block_54_58 : Covers 54 58 :=
  restrictMap _ _ (fun m => ([3,5,7,19,2] : List ℕ).getD (m-54) 0) (by decide +kernel) (by decide +kernel)
private theorem block_44_58 : Covers 44 58 := join 53 (by decide +kernel) block_44_52 block_54_58
private theorem block_60_60 : Covers 60 60 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-60) 0) (by decide +kernel) (by decide +kernel)
private theorem block_62_66 : Covers 62 66 :=
  restrictMap _ _ (fun m => ([31,7,2,5,3] : List ℕ).getD (m-62) 0) (by decide +kernel) (by decide +kernel)
private theorem block_60_66 : Covers 60 66 := join 61 (by decide +kernel) block_60_60 block_62_66
private theorem block_68_70 : Covers 68 70 :=
  restrictMap _ _ (fun m => ([17,3,2] : List ℕ).getD (m-68) 0) (by decide +kernel) (by decide +kernel)
private theorem block_60_70 : Covers 60 70 := join 67 (by decide +kernel) block_60_66 block_68_70
private theorem block_44_70 : Covers 44 70 := join 59 (by decide +kernel) block_44_58 block_60_70
private theorem block_72_72 : Covers 72 72 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-72) 0) (by decide +kernel) (by decide +kernel)
private theorem block_74_78 : Covers 74 78 :=
  restrictMap _ _ (fun m => ([37,3,19,7,2] : List ℕ).getD (m-74) 0) (by decide +kernel) (by decide +kernel)
private theorem block_72_78 : Covers 72 78 := join 73 (by decide +kernel) block_72_72 block_74_78
private theorem block_80_82 : Covers 80 82 :=
  restrictMap _ _ (fun m => ([5,3,2] : List ℕ).getD (m-80) 0) (by decide +kernel) (by decide +kernel)
private theorem block_72_82 : Covers 72 82 := join 79 (by decide +kernel) block_72_78 block_80_82
private theorem block_84_88 : Covers 84 88 :=
  restrictMap _ _ (fun m => ([3,5,43,29,2] : List ℕ).getD (m-84) 0) (by decide +kernel) (by decide +kernel)
private theorem block_90_96 : Covers 90 96 :=
  restrictMap _ _ (fun m => ([3,7,23,31,47,5,2] : List ℕ).getD (m-90) 0) (by decide +kernel) (by decide +kernel)
private theorem block_84_96 : Covers 84 96 := join 89 (by decide +kernel) block_84_88 block_90_96
private theorem block_98_100 : Covers 98 100 :=
  restrictMap _ _ (fun m => ([7,3,2] : List ℕ).getD (m-98) 0) (by decide +kernel) (by decide +kernel)
private theorem block_84_100 : Covers 84 100 := join 97 (by decide +kernel) block_84_96 block_98_100
private theorem block_72_100 : Covers 72 100 := join 83 (by decide +kernel) block_72_82 block_84_100
private theorem block_44_100 : Covers 44 100 := join 71 (by decide +kernel) block_44_70 block_72_100
private theorem block_4_100 : Covers 4 100 := join 43 (by decide +kernel) block_4_42 block_44_100
private theorem block_102_102 : Covers 102 102 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-102) 0) (by decide +kernel) (by decide +kernel)
private theorem block_104_106 : Covers 104 106 :=
  restrictMap _ _ (fun m => ([13,3,2] : List ℕ).getD (m-104) 0) (by decide +kernel) (by decide +kernel)
private theorem block_102_106 : Covers 102 106 := join 103 (by decide +kernel) block_102_102 block_104_106
private theorem block_108_108 : Covers 108 108 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-108) 0) (by decide +kernel) (by decide +kernel)
private theorem block_102_108 : Covers 102 108 := join 107 (by decide +kernel) block_102_106 block_108_108
private theorem block_110_112 : Covers 110 112 :=
  restrictMap _ _ (fun m => ([5,3,2] : List ℕ).getD (m-110) 0) (by decide +kernel) (by decide +kernel)
private theorem block_114_126 : Covers 114 126 :=
  restrictMap _ _ assign (by decide +kernel) (by decide +kernel)
private theorem block_110_126 : Covers 110 126 := join 113 (by decide +kernel) block_110_112 block_114_126
private theorem block_128_130 : Covers 128 130 :=
  restrictMap _ _ (fun m => ([2,3,5] : List ℕ).getD (m-128) 0) (by decide +kernel) (by decide +kernel)
private theorem block_110_130 : Covers 110 130 := join 127 (by decide +kernel) block_110_126 block_128_130
private theorem block_102_130 : Covers 102 130 := join 109 (by decide +kernel) block_102_108 block_110_130
private theorem block_132_136 : Covers 132 136 :=
  restrictMap _ _ (fun m => ([3,7,67,5,2] : List ℕ).getD (m-132) 0) (by decide +kernel) (by decide +kernel)
private theorem block_138_138 : Covers 138 138 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-138) 0) (by decide +kernel) (by decide +kernel)
private theorem block_132_138 : Covers 132 138 := join 137 (by decide +kernel) block_132_136 block_138_138
private theorem block_140_148 : Covers 140 148 :=
  restrictMap _ _ (fun m => ([5,47,71,11,3,29,73,7,2] : List ℕ).getD (m-140) 0) (by decide +kernel) (by decide +kernel)
private theorem block_132_148 : Covers 132 148 := join 139 (by decide +kernel) block_132_138 block_140_148
private theorem block_150_150 : Covers 150 150 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-150) 0) (by decide +kernel) (by decide +kernel)
private theorem block_152_156 : Covers 152 156 :=
  restrictMap _ _ (fun m => ([19,3,7,5,2] : List ℕ).getD (m-152) 0) (by decide +kernel) (by decide +kernel)
private theorem block_150_156 : Covers 150 156 := join 151 (by decide +kernel) block_150_150 block_152_156
private theorem block_158_162 : Covers 158 162 :=
  restrictMap _ _ (fun m => ([79,3,5,7,2] : List ℕ).getD (m-158) 0) (by decide +kernel) (by decide +kernel)
private theorem block_150_162 : Covers 150 162 := join 157 (by decide +kernel) block_150_156 block_158_162
private theorem block_132_162 : Covers 132 162 := join 149 (by decide +kernel) block_132_148 block_150_162
private theorem block_102_162 : Covers 102 162 := join 131 (by decide +kernel) block_102_130 block_132_162
private theorem block_164_166 : Covers 164 166 :=
  restrictMap _ _ (fun m => ([41,3,2] : List ℕ).getD (m-164) 0) (by decide +kernel) (by decide +kernel)
private theorem block_168_172 : Covers 168 172 :=
  restrictMap _ _ (fun m => ([3,13,5,19,2] : List ℕ).getD (m-168) 0) (by decide +kernel) (by decide +kernel)
private theorem block_164_172 : Covers 164 172 := join 167 (by decide +kernel) block_164_166 block_168_172
private theorem block_174_178 : Covers 174 178 :=
  restrictMap _ _ (fun m => ([3,5,11,59,2] : List ℕ).getD (m-174) 0) (by decide +kernel) (by decide +kernel)
private theorem block_164_178 : Covers 164 178 := join 173 (by decide +kernel) block_164_172 block_174_178
private theorem block_180_180 : Covers 180 180 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-180) 0) (by decide +kernel) (by decide +kernel)
private theorem block_182_190 : Covers 182 190 :=
  restrictMap _ _ (fun m => ([13,61,23,5,3,11,47,7,2] : List ℕ).getD (m-182) 0) (by decide +kernel) (by decide +kernel)
private theorem block_180_190 : Covers 180 190 := join 181 (by decide +kernel) block_180_180 block_182_190
private theorem block_192_192 : Covers 192 192 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-192) 0) (by decide +kernel) (by decide +kernel)
private theorem block_180_192 : Covers 180 192 := join 191 (by decide +kernel) block_180_190 block_192_192
private theorem block_164_192 : Covers 164 192 := join 179 (by decide +kernel) block_164_178 block_180_192
private theorem block_194_196 : Covers 194 196 :=
  restrictMap _ _ (fun m => ([97,3,2] : List ℕ).getD (m-194) 0) (by decide +kernel) (by decide +kernel)
private theorem block_198_198 : Covers 198 198 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-198) 0) (by decide +kernel) (by decide +kernel)
private theorem block_194_198 : Covers 194 198 := join 197 (by decide +kernel) block_194_196 block_198_198
private theorem block_200_210 : Covers 200 210 :=
  restrictMap _ _ (fun m => ([5,67,101,7,3,41,103,23,13,11,2] : List ℕ).getD (m-200) 0) (by decide +kernel) (by decide +kernel)
private theorem block_194_210 : Covers 194 210 := join 199 (by decide +kernel) block_194_198 block_200_210
private theorem block_212_222 : Covers 212 222 :=
  restrictMap _ _ (fun m => ([53,71,107,43,3,7,109,73,5,13,2] : List ℕ).getD (m-212) 0) (by decide +kernel) (by decide +kernel)
private theorem block_224_226 : Covers 224 226 :=
  restrictMap _ _ (fun m => ([7,3,2] : List ℕ).getD (m-224) 0) (by decide +kernel) (by decide +kernel)
private theorem block_212_226 : Covers 212 226 := join 223 (by decide +kernel) block_212_222 block_224_226
private theorem block_194_226 : Covers 194 226 := join 211 (by decide +kernel) block_194_210 block_212_226
private theorem block_164_226 : Covers 164 226 := join 193 (by decide +kernel) block_164_192 block_194_226
private theorem block_102_226 : Covers 102 226 := join 163 (by decide +kernel) block_102_162 block_164_226
private theorem block_4_226 : Covers 4 226 := join 101 (by decide +kernel) block_4_100 block_102_226
private theorem block_228_228 : Covers 228 228 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-228) 0) (by decide +kernel) (by decide +kernel)
private theorem block_230_232 : Covers 230 232 :=
  restrictMap _ _ (fun m => ([5,3,2] : List ℕ).getD (m-230) 0) (by decide +kernel) (by decide +kernel)
private theorem block_228_232 : Covers 228 232 := join 229 (by decide +kernel) block_228_228 block_230_232
private theorem block_234_238 : Covers 234 238 :=
  restrictMap _ _ (fun m => ([3,5,59,79,2] : List ℕ).getD (m-234) 0) (by decide +kernel) (by decide +kernel)
private theorem block_228_238 : Covers 228 238 := join 233 (by decide +kernel) block_228_232 block_234_238
private theorem block_240_240 : Covers 240 240 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-240) 0) (by decide +kernel) (by decide +kernel)
private theorem block_242_250 : Covers 242 250 :=
  restrictMap _ _ (fun m => ([11,3,61,5,41,13,31,83,2] : List ℕ).getD (m-242) 0) (by decide +kernel) (by decide +kernel)
private theorem block_240_250 : Covers 240 250 := join 241 (by decide +kernel) block_240_240 block_242_250
private theorem block_252_256 : Covers 252 256 :=
  restrictMap _ _ (fun m => ([3,11,127,5,2] : List ℕ).getD (m-252) 0) (by decide +kernel) (by decide +kernel)
private theorem block_240_256 : Covers 240 256 := join 251 (by decide +kernel) block_240_250 block_252_256
private theorem block_228_256 : Covers 228 256 := join 239 (by decide +kernel) block_228_238 block_240_256
private theorem block_258_262 : Covers 258 262 :=
  restrictMap _ _ (fun m => ([3,7,5,29,2] : List ℕ).getD (m-258) 0) (by decide +kernel) (by decide +kernel)
private theorem block_264_268 : Covers 264 268 :=
  restrictMap _ _ (fun m => ([3,5,7,89,2] : List ℕ).getD (m-264) 0) (by decide +kernel) (by decide +kernel)
private theorem block_258_268 : Covers 258 268 := join 263 (by decide +kernel) block_258_262 block_264_268
private theorem block_270_270 : Covers 270 270 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-270) 0) (by decide +kernel) (by decide +kernel)
private theorem block_258_270 : Covers 258 270 := join 269 (by decide +kernel) block_258_268 block_270_270
private theorem block_272_276 : Covers 272 276 :=
  restrictMap _ _ (fun m => ([17,3,137,5,2] : List ℕ).getD (m-272) 0) (by decide +kernel) (by decide +kernel)
private theorem block_278_280 : Covers 278 280 :=
  restrictMap _ _ (fun m => ([139,3,2] : List ℕ).getD (m-278) 0) (by decide +kernel) (by decide +kernel)
private theorem block_272_280 : Covers 272 280 := join 277 (by decide +kernel) block_272_276 block_278_280
private theorem block_282_282 : Covers 282 282 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-282) 0) (by decide +kernel) (by decide +kernel)
private theorem block_272_282 : Covers 272 282 := join 281 (by decide +kernel) block_272_280 block_282_282
private theorem block_258_282 : Covers 258 282 := join 271 (by decide +kernel) block_258_270 block_272_282
private theorem block_228_282 : Covers 228 282 := join 257 (by decide +kernel) block_228_256 block_258_282
private theorem block_284_292 : Covers 284 292 :=
  restrictMap _ _ (fun m => ([71,19,11,7,3,17,5,97,2] : List ℕ).getD (m-284) 0) (by decide +kernel) (by decide +kernel)
private theorem block_294_306 : Covers 294 306 :=
  restrictMap _ _ (fun m => ([7,59,37,11,149,13,3,43,151,101,19,5,2] : List ℕ).getD (m-294) 0) (by decide +kernel) (by decide +kernel)
private theorem block_284_306 : Covers 284 306 := join 293 (by decide +kernel) block_284_292 block_294_306
private theorem block_308_310 : Covers 308 310 :=
  restrictMap _ _ (fun m => ([7,3,2] : List ℕ).getD (m-308) 0) (by decide +kernel) (by decide +kernel)
private theorem block_284_310 : Covers 284 310 := join 307 (by decide +kernel) block_284_306 block_308_310
private theorem block_312_312 : Covers 312 312 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-312) 0) (by decide +kernel) (by decide +kernel)
private theorem block_314_316 : Covers 314 316 :=
  restrictMap _ _ (fun m => ([157,3,2] : List ℕ).getD (m-314) 0) (by decide +kernel) (by decide +kernel)
private theorem block_312_316 : Covers 312 316 := join 313 (by decide +kernel) block_312_312 block_314_316
private theorem block_318_330 : Covers 318 330 :=
  restrictMap _ _ (fun m => ([53,11,5,107,7,17,3,13,163,109,41,47,2] : List ℕ).getD (m-318) 0) (by decide +kernel) (by decide +kernel)
private theorem block_312_330 : Covers 312 330 := join 317 (by decide +kernel) block_312_316 block_318_330
private theorem block_284_330 : Covers 284 330 := join 311 (by decide +kernel) block_284_310 block_312_330
private theorem block_332_336 : Covers 332 336 :=
  restrictMap _ _ (fun m => ([83,3,167,5,2] : List ℕ).getD (m-332) 0) (by decide +kernel) (by decide +kernel)
private theorem block_338_346 : Covers 338 346 :=
  restrictMap _ _ (fun m => ([13,113,17,11,3,7,43,5,2] : List ℕ).getD (m-338) 0) (by decide +kernel) (by decide +kernel)
private theorem block_332_346 : Covers 332 346 := join 337 (by decide +kernel) block_332_336 block_338_346
private theorem block_348_348 : Covers 348 348 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-348) 0) (by decide +kernel) (by decide +kernel)
private theorem block_332_348 : Covers 332 348 := join 347 (by decide +kernel) block_332_346 block_348_348
private theorem block_350_352 : Covers 350 352 :=
  restrictMap _ _ (fun m => ([5,3,2] : List ℕ).getD (m-350) 0) (by decide +kernel) (by decide +kernel)
private theorem block_354_358 : Covers 354 358 :=
  restrictMap _ _ (fun m => ([3,5,89,7,2] : List ℕ).getD (m-354) 0) (by decide +kernel) (by decide +kernel)
private theorem block_350_358 : Covers 350 358 := join 353 (by decide +kernel) block_350_352 block_354_358
private theorem block_360_366 : Covers 360 366 :=
  restrictMap _ _ (fun m => ([3,19,181,11,7,5,2] : List ℕ).getD (m-360) 0) (by decide +kernel) (by decide +kernel)
private theorem block_350_366 : Covers 350 366 := join 359 (by decide +kernel) block_350_358 block_360_366
private theorem block_332_366 : Covers 332 366 := join 349 (by decide +kernel) block_332_348 block_350_366
private theorem block_284_366 : Covers 284 366 := join 331 (by decide +kernel) block_284_330 block_332_366
private theorem block_228_366 : Covers 228 366 := join 283 (by decide +kernel) block_228_282 block_284_366
private theorem block_368_372 : Covers 368 372 :=
  restrictMap _ _ (fun m => ([23,3,5,7,2] : List ℕ).getD (m-368) 0) (by decide +kernel) (by decide +kernel)
private theorem block_374_378 : Covers 374 378 :=
  restrictMap _ _ (fun m => ([11,3,47,13,2] : List ℕ).getD (m-374) 0) (by decide +kernel) (by decide +kernel)
private theorem block_368_378 : Covers 368 378 := join 373 (by decide +kernel) block_368_372 block_374_378
private theorem block_380_382 : Covers 380 382 :=
  restrictMap _ _ (fun m => ([5,3,2] : List ℕ).getD (m-380) 0) (by decide +kernel) (by decide +kernel)
private theorem block_368_382 : Covers 368 382 := join 379 (by decide +kernel) block_368_378 block_380_382
private theorem block_384_388 : Covers 384 388 :=
  restrictMap _ _ (fun m => ([3,5,193,43,2] : List ℕ).getD (m-384) 0) (by decide +kernel) (by decide +kernel)
private theorem block_390_396 : Covers 390 396 :=
  restrictMap _ _ (fun m => ([3,17,7,131,197,5,2] : List ℕ).getD (m-390) 0) (by decide +kernel) (by decide +kernel)
private theorem block_384_396 : Covers 384 396 := join 389 (by decide +kernel) block_384_388 block_390_396
private theorem block_398_400 : Covers 398 400 :=
  restrictMap _ _ (fun m => ([199,3,2] : List ℕ).getD (m-398) 0) (by decide +kernel) (by decide +kernel)
private theorem block_384_400 : Covers 384 400 := join 397 (by decide +kernel) block_384_396 block_398_400
private theorem block_368_400 : Covers 368 400 := join 383 (by decide +kernel) block_368_382 block_384_400
private theorem block_402_408 : Covers 402 408 :=
  restrictMap _ _ (fun m => ([3,13,101,5,7,11,2] : List ℕ).getD (m-402) 0) (by decide +kernel) (by decide +kernel)
private theorem block_410_418 : Covers 410 418 :=
  restrictMap _ _ (fun m => ([5,137,103,7,3,83,13,139,2] : List ℕ).getD (m-410) 0) (by decide +kernel) (by decide +kernel)
private theorem block_402_418 : Covers 402 418 := join 409 (by decide +kernel) block_402_408 block_410_418
private theorem block_420_420 : Covers 420 420 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-420) 0) (by decide +kernel) (by decide +kernel)
private theorem block_402_420 : Covers 402 420 := join 419 (by decide +kernel) block_402_418 block_420_420
private theorem block_422_430 : Covers 422 430 :=
  restrictMap _ _ (fun m => ([211,47,53,5,3,7,107,11,2] : List ℕ).getD (m-422) 0) (by decide +kernel) (by decide +kernel)
private theorem block_432_432 : Covers 432 432 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-432) 0) (by decide +kernel) (by decide +kernel)
private theorem block_422_432 : Covers 422 432 := join 431 (by decide +kernel) block_422_430 block_432_432
private theorem block_434_438 : Covers 434 438 :=
  restrictMap _ _ (fun m => ([7,3,109,19,2] : List ℕ).getD (m-434) 0) (by decide +kernel) (by decide +kernel)
private theorem block_422_438 : Covers 422 438 := join 433 (by decide +kernel) block_422_432 block_434_438
private theorem block_402_438 : Covers 402 438 := join 421 (by decide +kernel) block_402_420 block_422_438
private theorem block_368_438 : Covers 368 438 := join 401 (by decide +kernel) block_368_400 block_402_438
private theorem block_440_442 : Covers 440 442 :=
  restrictMap _ _ (fun m => ([5,3,2] : List ℕ).getD (m-440) 0) (by decide +kernel) (by decide +kernel)
private theorem block_444_448 : Covers 444 448 :=
  restrictMap _ _ (fun m => ([3,5,223,149,2] : List ℕ).getD (m-444) 0) (by decide +kernel) (by decide +kernel)
private theorem block_440_448 : Covers 440 448 := join 443 (by decide +kernel) block_440_442 block_444_448
private theorem block_450_456 : Covers 450 456 :=
  restrictMap _ _ (fun m => ([3,11,113,151,227,5,2] : List ℕ).getD (m-450) 0) (by decide +kernel) (by decide +kernel)
private theorem block_440_456 : Covers 440 456 := join 449 (by decide +kernel) block_440_448 block_450_456
private theorem block_458_460 : Covers 458 460 :=
  restrictMap _ _ (fun m => ([229,3,2] : List ℕ).getD (m-458) 0) (by decide +kernel) (by decide +kernel)
private theorem block_462_462 : Covers 462 462 :=
  restrictMap _ _ (fun m => ([2] : List ℕ).getD (m-462) 0) (by decide +kernel) (by decide +kernel)
private theorem block_458_462 : Covers 458 462 := join 461 (by decide +kernel) block_458_460 block_462_462
private theorem block_464_466 : Covers 464 466 :=
  restrictMap _ _ (fun m => ([29,3,2] : List ℕ).getD (m-464) 0) (by decide +kernel) (by decide +kernel)
private theorem block_458_466 : Covers 458 466 := join 463 (by decide +kernel) block_458_462 block_464_466
private theorem block_440_466 : Covers 440 466 := join 457 (by decide +kernel) block_440_456 block_458_466
private theorem block_468_478 : Covers 468 478 :=
  restrictMap _ _ (fun m => ([13,67,5,157,59,11,3,19,7,53,2] : List ℕ).getD (m-468) 0) (by decide +kernel) (by decide +kernel)
private theorem block_480_486 : Covers 480 486 :=
  restrictMap _ _ (fun m => ([3,13,241,7,11,5,2] : List ℕ).getD (m-480) 0) (by decide +kernel) (by decide +kernel)
private theorem block_468_486 : Covers 468 486 := join 479 (by decide +kernel) block_468_478 block_480_486
private theorem block_488_490 : Covers 488 490 :=
  restrictMap _ _ (fun m => ([61,3,2] : List ℕ).getD (m-488) 0) (by decide +kernel) (by decide +kernel)
private theorem block_468_490 : Covers 468 490 := join 487 (by decide +kernel) block_468_486 block_488_490
private theorem block_492_498 : Covers 492 498 :=
  restrictMap _ _ (fun m => ([3,17,13,5,31,7,2] : List ℕ).getD (m-492) 0) (by decide +kernel) (by decide +kernel)
private theorem block_500_502 : Covers 500 502 :=
  restrictMap _ _ (fun m => ([5,3,2] : List ℕ).getD (m-500) 0) (by decide +kernel) (by decide +kernel)
private theorem block_492_502 : Covers 492 502 := join 499 (by decide +kernel) block_492_498 block_500_502
private theorem block_468_502 : Covers 468 502 := join 491 (by decide +kernel) block_468_490 block_492_502
private theorem block_440_502 : Covers 440 502 := join 467 (by decide +kernel) block_440_466 block_468_502
private theorem block_368_502 : Covers 368 502 := join 439 (by decide +kernel) block_368_438 block_440_502
private theorem block_228_502 : Covers 228 502 := join 367 (by decide +kernel) block_228_366 block_368_502
private theorem block_4_502 : Covers 4 502 := join 227 (by decide +kernel) block_4_226 block_228_502

theorem target_bound : target_pred 1 := by
  classical
  intro p q h
  obtain ⟨hp,hgap,hq,pp,qp,hcon⟩ := h
  have hstart : 4 ≤ p+1 := by
    by_contra! he
    exact (hcon 3 ⟨by omega,by omega⟩) (by decide)
  have comp : ∀ m ∈ Finset.Icc (p+1) (q-1), ¬ Nat.Prime m := by
    intro m hm
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hm
    exact hcon m ⟨by omega,by omega⟩
  obtain ⟨f,inj,valid⟩ := block_4_502 _ _ hstart (by omega) (by omega) comp
  let S := Finset.Icc (p+1) (q-1)
  have sub : S.image f ⊆ (Finset.Icc 2 q).filter (fun r => Nat.Prime r ∧ ∃ m ∈ S, r ∣ m) := by
    intro r hr
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hpr,hd⟩ := valid m ⟨a,b⟩
    have hf := Nat.le_of_dvd (show 0 < m by omega) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le,by omega⟩,hpr,m,hm,hd⟩
  have cnt := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (fun x hx y hy e => inj (Finset.mem_Icc.mp hx) (Finset.mem_Icc.mp hy) e)] at cnt
  have sz : S.card = q-p-1 := by simp only [S,Nat.card_Icc]; omega
  rw [sz] at cnt
  rw [one_mul]
  apply Nat.cast_le.mpr
  refine cnt.trans (Finset.card_le_card ?_)
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  exact hr

end SharpBounds
#print axioms SharpBounds.target_bound
