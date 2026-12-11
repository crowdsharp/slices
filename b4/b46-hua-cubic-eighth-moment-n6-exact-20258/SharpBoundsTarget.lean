import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hua Cubic Eighth-Moment Energy ∫₀¹ |∑_{x=1}^6 e(αx³)|⁸ dα = #{x, y ∈ [1, 6]⁴ : ∑ x_i³ = ∑ y_i³} ≤ C (20,258) (`|{(x1..x4, y1..y4) in [1,6]^8 : x1^3+x2^3+x3^3+x4^3 = y1^3+y2^3+y3^3+y4^3}| <= C  (31104 -> sharp 20258)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 6 ×ˢ (Finset.Icc 1 6 ×ˢ (Finset.Icc 1 6 ×ˢ Finset.Icc 1 6))).sum (fun x => (((Finset.Icc 1 6 ×ˢ (Finset.Icc 1 6 ×ˢ (Finset.Icc 1 6 ×ˢ Finset.Icc 1 6))).filter (fun y => x.1 ^ 3 + x.2.1 ^ 3 + x.2.2.1 ^ 3 + x.2.2.2 ^ 3 = y.1 ^ 3 + y.2.1 ^ 3 + y.2.2.1 ^ 3 + y.2.2.2 ^ 3)).card))) : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private def prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixSum f n + f (n+1)

private theorem sumBox (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = prefixSum f n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, prefixSum]

private def fiber (u3 : ℕ) : ℕ :=
  prefixSum (fun ya => prefixSum (fun yb => prefixSum (fun yc => prefixSum (fun yd => if u3 = ya ^ 3 + yb ^ 3 + yc ^ 3 + yd ^ 3 then 1 else 0) 6) 6) 6) 6

private theorem joinRows (f : ℕ → ℕ) (v1 v2 v3 v4 v5 v6 : ℕ)
    (h1 : f 1 = v1) (h2 : f 2 = v2) (h3 : f 3 = v3) (h4 : f 4 = v4) (h5 : f 5 = v5) (h6 : f 6 = v6) : prefixSum f 6 = v1 + v2 + v3 + v4 + v5 + v6 := by
  simp only [prefixSum, Nat.reduceAdd, Nat.zero_add, h1, h2, h3, h4, h5, h6]
private theorem hits4 : fiber 4 = 1 := by rfl
private theorem hits11 : fiber 11 = 4 := by rfl
private theorem hits18 : fiber 18 = 6 := by rfl
private theorem hits25 : fiber 25 = 4 := by rfl
private theorem hits30 : fiber 30 = 4 := by rfl
private theorem hits32 : fiber 32 = 1 := by rfl
private theorem hits37 : fiber 37 = 12 := by rfl
private theorem hits44 : fiber 44 = 12 := by rfl
private theorem hits51 : fiber 51 = 4 := by rfl
private theorem hits56 : fiber 56 = 6 := by rfl
private theorem hits63 : fiber 63 = 12 := by rfl
private theorem hits67 : fiber 67 = 4 := by rfl
private theorem hits70 : fiber 70 = 6 := by rfl
private theorem hits74 : fiber 74 = 12 := by rfl
private theorem hits81 : fiber 81 = 12 := by rfl
private theorem hits82 : fiber 82 = 4 := by rfl
private theorem hits88 : fiber 88 = 4 := by rfl
private theorem hits89 : fiber 89 = 4 := by rfl
private theorem hits93 : fiber 93 = 12 := by rfl
private theorem hits100 : fiber 100 = 24 := by rfl
private theorem hits107 : fiber 107 = 12 := by rfl
private theorem hits108 : fiber 108 = 1 := by rfl
private theorem hits119 : fiber 119 = 12 := by rfl
private theorem hits126 : fiber 126 = 12 := by rfl
private theorem hits128 : fiber 128 = 4 := by rfl
private theorem hits130 : fiber 130 = 6 := by rfl
private theorem hits135 : fiber 135 = 12 := by rfl
private theorem hits137 : fiber 137 = 12 := by rfl
private theorem hits142 : fiber 142 = 12 := by rfl
private theorem hits144 : fiber 144 = 6 := by rfl
private theorem hits145 : fiber 145 = 4 := by rfl
private theorem hits149 : fiber 149 = 4 := by rfl
private theorem hits154 : fiber 154 = 12 := by rfl
private theorem hits156 : fiber 156 = 12 := by rfl
private theorem hits161 : fiber 161 = 24 := by rfl
private theorem hits163 : fiber 163 = 12 := by rfl
private theorem hits168 : fiber 168 = 12 := by rfl
private theorem hits180 : fiber 180 = 12 := by rfl
private theorem hits182 : fiber 182 = 6 := by rfl
private theorem hits187 : fiber 187 = 12 := by rfl
private theorem hits191 : fiber 191 = 12 := by rfl
private theorem hits193 : fiber 193 = 4 := by rfl
private theorem hits198 : fiber 198 = 24 := by rfl
private theorem hits200 : fiber 200 = 4 := by rfl
private theorem hits205 : fiber 205 = 12 := by rfl
private theorem hits206 : fiber 206 = 4 := by rfl
private theorem hits217 : fiber 217 = 24 := by rfl
private theorem hits219 : fiber 219 = 8 := by rfl
private theorem hits224 : fiber 224 = 24 := by rfl
private theorem hits226 : fiber 226 = 12 := by rfl
private theorem hits233 : fiber 233 = 12 := by rfl
private theorem hits240 : fiber 240 = 4 := by rfl
private theorem hits243 : fiber 243 = 12 := by rfl
private theorem hits245 : fiber 245 = 12 := by rfl
private theorem hits252 : fiber 252 = 30 := by rfl
private theorem hits254 : fiber 254 = 12 := by rfl
private theorem hits256 : fiber 256 = 1 := by rfl
private theorem hits259 : fiber 259 = 24 := by rfl
private theorem hits261 : fiber 261 = 12 := by rfl
private theorem hits266 : fiber 266 = 6 := by rfl
private theorem hits271 : fiber 271 = 12 := by rfl
private theorem hits278 : fiber 278 = 24 := by rfl
private theorem hits280 : fiber 280 = 12 := by rfl
private theorem hits282 : fiber 282 = 12 := by rfl
private theorem hits285 : fiber 285 = 12 := by rfl
private theorem hits289 : fiber 289 = 24 := by rfl
private theorem hits296 : fiber 296 = 12 := by rfl
private theorem hits297 : fiber 297 = 4 := by rfl
private theorem hits304 : fiber 304 = 6 := by rfl
private theorem hits308 : fiber 308 = 24 := by rfl
private theorem hits315 : fiber 315 = 36 := by rfl
private theorem hits317 : fiber 317 = 4 := by rfl
private theorem hits322 : fiber 322 = 12 := by rfl
private theorem hits334 : fiber 334 = 12 := by rfl
private theorem hits341 : fiber 341 = 12 := by rfl
private theorem hits343 : fiber 343 = 12 := by rfl
private theorem hits345 : fiber 345 = 12 := by rfl
private theorem hits350 : fiber 350 = 24 := by rfl
private theorem hits352 : fiber 352 = 12 := by rfl
private theorem hits357 : fiber 357 = 12 := by rfl
private theorem hits369 : fiber 369 = 24 := by rfl
private theorem hits371 : fiber 371 = 12 := by rfl
private theorem hits376 : fiber 376 = 28 := by rfl
private theorem hits378 : fiber 378 = 6 := by rfl
private theorem hits383 : fiber 383 = 4 := by rfl
private theorem hits395 : fiber 395 = 12 := by rfl
private theorem hits402 : fiber 402 = 4 := by rfl
private theorem hits406 : fiber 406 = 24 := by rfl
private theorem hits408 : fiber 408 = 4 := by rfl
private theorem hits413 : fiber 413 = 24 := by rfl
private theorem hits432 : fiber 432 = 24 := by rfl
private theorem hits434 : fiber 434 = 6 := by rfl
private theorem hits439 : fiber 439 = 4 := by rfl
private theorem hits441 : fiber 441 = 12 := by rfl
private theorem hits448 : fiber 448 = 6 := by rfl
private theorem hits460 : fiber 460 = 12 := by rfl
private theorem hits467 : fiber 467 = 24 := by rfl
private theorem hits469 : fiber 469 = 12 := by rfl
private theorem hits474 : fiber 474 = 12 := by rfl
private theorem hits486 : fiber 486 = 6 := by rfl
private theorem hits493 : fiber 493 = 12 := by rfl
private theorem hits497 : fiber 497 = 12 := by rfl
private theorem hits500 : fiber 500 = 1 := by rfl
private theorem hits504 : fiber 504 = 12 := by rfl
private theorem hits523 : fiber 523 = 12 := by rfl
private theorem hits530 : fiber 530 = 12 := by rfl
private theorem hits558 : fiber 558 = 12 := by rfl
private theorem hits560 : fiber 560 = 6 := by rfl
private theorem hits565 : fiber 565 = 12 := by rfl
private theorem hits584 : fiber 584 = 12 := by rfl
private theorem hits591 : fiber 591 = 4 := by rfl
private theorem hits621 : fiber 621 = 12 := by rfl
private theorem hits649 : fiber 649 = 4 := by rfl
private theorem hits656 : fiber 656 = 4 := by rfl
private theorem hits675 : fiber 675 = 4 := by rfl
private theorem hits682 : fiber 682 = 6 := by rfl
private theorem hits712 : fiber 712 = 4 := by rfl
private theorem hits773 : fiber 773 = 4 := by rfl
private theorem hits864 : fiber 864 = 1 := by rfl
attribute [local irreducible] fiber
private theorem row_1_1_1 : prefixSum (fun d => fiber (1 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 25 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 1 4 4 4 4 8 hits4 hits11 hits30 hits67 hits128 hits219
private theorem row_1_1_2 : prefixSum (fun d => fiber (1 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 4 6 12 12 12 12 hits11 hits18 hits37 hits74 hits135 hits226
private theorem row_1_1_3 : prefixSum (fun d => fiber (1 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 4 12 6 12 12 12 hits30 hits37 hits56 hits93 hits154 hits245
private theorem row_1_1_4 : prefixSum (fun d => fiber (1 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 4 12 12 6 12 12 hits67 hits74 hits93 hits130 hits191 hits282
private theorem row_1_1_5 : prefixSum (fun d => fiber (1 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 82 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 4 12 12 12 30 12 hits128 hits135 hits154 hits191 hits252 hits343
private theorem row_1_1_6 : prefixSum (fun d => fiber (1 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 62 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 8 12 12 12 12 6 hits219 hits226 hits245 hits282 hits343 hits434
private theorem row_1_2_1 : prefixSum (fun d => fiber (1 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 4 6 12 12 12 12 hits11 hits18 hits37 hits74 hits135 hits226
private theorem row_1_2_2 : prefixSum (fun d => fiber (1 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 6 4 12 12 12 12 hits18 hits25 hits44 hits81 hits142 hits233
private theorem row_1_2_3 : prefixSum (fun d => fiber (1 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 12 12 12 24 24 30 hits37 hits44 hits63 hits100 hits161 hits252
private theorem row_1_2_4 : prefixSum (fun d => fiber (1 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 12 12 24 12 24 24 hits74 hits81 hits100 hits137 hits198 hits289
private theorem row_1_2_5 : prefixSum (fun d => fiber (1 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 12 12 24 24 24 24 hits135 hits142 hits161 hits198 hits259 hits350
private theorem row_1_2_6 : prefixSum (fun d => fiber (1 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 12 12 30 24 24 12 hits226 hits233 hits252 hits289 hits350 hits441
private theorem row_1_3_1 : prefixSum (fun d => fiber (1 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 4 12 6 12 12 12 hits30 hits37 hits56 hits93 hits154 hits245
private theorem row_1_3_2 : prefixSum (fun d => fiber (1 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 12 12 12 24 24 30 hits37 hits44 hits63 hits100 hits161 hits252
private theorem row_1_3_3 : prefixSum (fun d => fiber (1 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 6 12 4 12 12 12 hits56 hits63 hits82 hits119 hits180 hits271
private theorem row_1_3_4 : prefixSum (fun d => fiber (1 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 12 24 12 12 24 24 hits93 hits100 hits119 hits156 hits217 hits308
private theorem row_1_3_5 : prefixSum (fun d => fiber (1 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 12 24 12 24 24 24 hits154 hits161 hits180 hits217 hits278 hits369
private theorem row_1_3_6 : prefixSum (fun d => fiber (1 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 12 30 12 24 24 12 hits245 hits252 hits271 hits308 hits369 hits460
private theorem row_1_4_1 : prefixSum (fun d => fiber (1 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 4 12 12 6 12 12 hits67 hits74 hits93 hits130 hits191 hits282
private theorem row_1_4_2 : prefixSum (fun d => fiber (1 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 12 12 24 12 24 24 hits74 hits81 hits100 hits137 hits198 hits289
private theorem row_1_4_3 : prefixSum (fun d => fiber (1 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 12 24 12 12 24 24 hits93 hits100 hits119 hits156 hits217 hits308
private theorem row_1_4_4 : prefixSum (fun d => fiber (1 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 6 12 12 4 12 12 hits130 hits137 hits156 hits193 hits254 hits345
private theorem row_1_4_5 : prefixSum (fun d => fiber (1 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 132 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 12 24 24 12 36 24 hits191 hits198 hits217 hits254 hits315 hits406
private theorem row_1_4_6 : prefixSum (fun d => fiber (1 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 12 24 24 12 24 12 hits282 hits289 hits308 hits345 hits406 hits497
private theorem row_1_5_1 : prefixSum (fun d => fiber (1 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 82 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 4 12 12 12 30 12 hits128 hits135 hits154 hits191 hits252 hits343
private theorem row_1_5_2 : prefixSum (fun d => fiber (1 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 12 12 24 24 24 24 hits135 hits142 hits161 hits198 hits259 hits350
private theorem row_1_5_3 : prefixSum (fun d => fiber (1 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 12 24 12 24 24 24 hits154 hits161 hits180 hits217 hits278 hits369
private theorem row_1_5_4 : prefixSum (fun d => fiber (1 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 132 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 12 24 24 12 36 24 hits191 hits198 hits217 hits254 hits315 hits406
private theorem row_1_5_5 : prefixSum (fun d => fiber (1 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 166 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 30 24 24 36 28 24 hits252 hits259 hits278 hits315 hits376 hits467
private theorem row_1_5_6 : prefixSum (fun d => fiber (1 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 12 24 24 24 24 12 hits343 hits350 hits369 hits406 hits467 hits558
private theorem row_1_6_1 : prefixSum (fun d => fiber (1 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 62 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 8 12 12 12 12 6 hits219 hits226 hits245 hits282 hits343 hits434
private theorem row_1_6_2 : prefixSum (fun d => fiber (1 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 12 12 30 24 24 12 hits226 hits233 hits252 hits289 hits350 hits441
private theorem row_1_6_3 : prefixSum (fun d => fiber (1 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 12 30 12 24 24 12 hits245 hits252 hits271 hits308 hits369 hits460
private theorem row_1_6_4 : prefixSum (fun d => fiber (1 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 12 24 24 12 24 12 hits282 hits289 hits308 hits345 hits406 hits497
private theorem row_1_6_5 : prefixSum (fun d => fiber (1 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 12 24 24 24 24 12 hits343 hits350 hits369 hits406 hits467 hits558
private theorem row_1_6_6 : prefixSum (fun d => fiber (1 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (1 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 6 12 12 12 12 4 hits434 hits441 hits460 hits497 hits558 hits649
private theorem row_2_1_1 : prefixSum (fun d => fiber (2 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 4 6 12 12 12 12 hits11 hits18 hits37 hits74 hits135 hits226
private theorem row_2_1_2 : prefixSum (fun d => fiber (2 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 6 4 12 12 12 12 hits18 hits25 hits44 hits81 hits142 hits233
private theorem row_2_1_3 : prefixSum (fun d => fiber (2 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 12 12 12 24 24 30 hits37 hits44 hits63 hits100 hits161 hits252
private theorem row_2_1_4 : prefixSum (fun d => fiber (2 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 12 12 24 12 24 24 hits74 hits81 hits100 hits137 hits198 hits289
private theorem row_2_1_5 : prefixSum (fun d => fiber (2 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 12 12 24 24 24 24 hits135 hits142 hits161 hits198 hits259 hits350
private theorem row_2_1_6 : prefixSum (fun d => fiber (2 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 12 12 30 24 24 12 hits226 hits233 hits252 hits289 hits350 hits441
private theorem row_2_2_1 : prefixSum (fun d => fiber (2 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 6 4 12 12 12 12 hits18 hits25 hits44 hits81 hits142 hits233
private theorem row_2_2_2 : prefixSum (fun d => fiber (2 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 21 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 4 1 4 4 4 4 hits25 hits32 hits51 hits88 hits149 hits240
private theorem row_2_2_3 : prefixSum (fun d => fiber (2 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 12 4 6 12 12 24 hits44 hits51 hits70 hits107 hits168 hits259
private theorem row_2_2_4 : prefixSum (fun d => fiber (2 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 12 4 12 6 12 12 hits81 hits88 hits107 hits144 hits205 hits296
private theorem row_2_2_5 : prefixSum (fun d => fiber (2 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 12 4 12 12 6 12 hits142 hits149 hits168 hits205 hits266 hits357
private theorem row_2_2_6 : prefixSum (fun d => fiber (2 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 12 4 24 12 12 6 hits233 hits240 hits259 hits296 hits357 hits448
private theorem row_2_3_1 : prefixSum (fun d => fiber (2 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 12 12 12 24 24 30 hits37 hits44 hits63 hits100 hits161 hits252
private theorem row_2_3_2 : prefixSum (fun d => fiber (2 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 12 4 6 12 12 24 hits44 hits51 hits70 hits107 hits168 hits259
private theorem row_2_3_3 : prefixSum (fun d => fiber (2 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 12 6 4 12 12 24 hits63 hits70 hits89 hits126 hits187 hits278
private theorem row_2_3_4 : prefixSum (fun d => fiber (2 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 24 12 12 12 24 36 hits100 hits107 hits126 hits163 hits224 hits315
private theorem row_2_3_5 : prefixSum (fun d => fiber (2 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 24 12 12 24 12 28 hits161 hits168 hits187 hits224 hits285 hits376
private theorem row_2_3_6 : prefixSum (fun d => fiber (2 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 166 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 30 24 24 36 28 24 hits252 hits259 hits278 hits315 hits376 hits467
private theorem row_2_4_1 : prefixSum (fun d => fiber (2 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 12 12 24 12 24 24 hits74 hits81 hits100 hits137 hits198 hits289
private theorem row_2_4_2 : prefixSum (fun d => fiber (2 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 12 4 12 6 12 12 hits81 hits88 hits107 hits144 hits205 hits296
private theorem row_2_4_3 : prefixSum (fun d => fiber (2 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 24 12 12 12 24 36 hits100 hits107 hits126 hits163 hits224 hits315
private theorem row_2_4_4 : prefixSum (fun d => fiber (2 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 12 6 12 4 12 12 hits137 hits144 hits163 hits200 hits261 hits352
private theorem row_2_4_5 : prefixSum (fun d => fiber (2 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 24 12 24 12 12 24 hits198 hits205 hits224 hits261 hits322 hits413
private theorem row_2_4_6 : prefixSum (fun d => fiber (2 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 24 12 36 12 24 12 hits289 hits296 hits315 hits352 hits413 hits504
private theorem row_2_5_1 : prefixSum (fun d => fiber (2 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 12 12 24 24 24 24 hits135 hits142 hits161 hits198 hits259 hits350
private theorem row_2_5_2 : prefixSum (fun d => fiber (2 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 12 4 12 12 6 12 hits142 hits149 hits168 hits205 hits266 hits357
private theorem row_2_5_3 : prefixSum (fun d => fiber (2 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 24 12 12 24 12 28 hits161 hits168 hits187 hits224 hits285 hits376
private theorem row_2_5_4 : prefixSum (fun d => fiber (2 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 24 12 24 12 12 24 hits198 hits205 hits224 hits261 hits322 hits413
private theorem row_2_5_5 : prefixSum (fun d => fiber (2 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 24 6 12 12 4 12 hits259 hits266 hits285 hits322 hits383 hits474
private theorem row_2_5_6 : prefixSum (fun d => fiber (2 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 24 12 28 24 12 12 hits350 hits357 hits376 hits413 hits474 hits565
private theorem row_2_6_1 : prefixSum (fun d => fiber (2 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 12 12 30 24 24 12 hits226 hits233 hits252 hits289 hits350 hits441
private theorem row_2_6_2 : prefixSum (fun d => fiber (2 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 12 4 24 12 12 6 hits233 hits240 hits259 hits296 hits357 hits448
private theorem row_2_6_3 : prefixSum (fun d => fiber (2 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 166 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 30 24 24 36 28 24 hits252 hits259 hits278 hits315 hits376 hits467
private theorem row_2_6_4 : prefixSum (fun d => fiber (2 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 24 12 36 12 24 12 hits289 hits296 hits315 hits352 hits413 hits504
private theorem row_2_6_5 : prefixSum (fun d => fiber (2 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 24 12 28 24 12 12 hits350 hits357 hits376 hits413 hits474 hits565
private theorem row_2_6_6 : prefixSum (fun d => fiber (2 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (2 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 12 6 24 12 12 4 hits441 hits448 hits467 hits504 hits565 hits656
private theorem row_3_1_1 : prefixSum (fun d => fiber (3 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 4 12 6 12 12 12 hits30 hits37 hits56 hits93 hits154 hits245
private theorem row_3_1_2 : prefixSum (fun d => fiber (3 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 12 12 12 24 24 30 hits37 hits44 hits63 hits100 hits161 hits252
private theorem row_3_1_3 : prefixSum (fun d => fiber (3 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 6 12 4 12 12 12 hits56 hits63 hits82 hits119 hits180 hits271
private theorem row_3_1_4 : prefixSum (fun d => fiber (3 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 12 24 12 12 24 24 hits93 hits100 hits119 hits156 hits217 hits308
private theorem row_3_1_5 : prefixSum (fun d => fiber (3 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 12 24 12 24 24 24 hits154 hits161 hits180 hits217 hits278 hits369
private theorem row_3_1_6 : prefixSum (fun d => fiber (3 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 12 30 12 24 24 12 hits245 hits252 hits271 hits308 hits369 hits460
private theorem row_3_2_1 : prefixSum (fun d => fiber (3 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 12 12 12 24 24 30 hits37 hits44 hits63 hits100 hits161 hits252
private theorem row_3_2_2 : prefixSum (fun d => fiber (3 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 12 4 6 12 12 24 hits44 hits51 hits70 hits107 hits168 hits259
private theorem row_3_2_3 : prefixSum (fun d => fiber (3 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 12 6 4 12 12 24 hits63 hits70 hits89 hits126 hits187 hits278
private theorem row_3_2_4 : prefixSum (fun d => fiber (3 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 24 12 12 12 24 36 hits100 hits107 hits126 hits163 hits224 hits315
private theorem row_3_2_5 : prefixSum (fun d => fiber (3 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 24 12 12 24 12 28 hits161 hits168 hits187 hits224 hits285 hits376
private theorem row_3_2_6 : prefixSum (fun d => fiber (3 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 166 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 30 24 24 36 28 24 hits252 hits259 hits278 hits315 hits376 hits467
private theorem row_3_3_1 : prefixSum (fun d => fiber (3 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 6 12 4 12 12 12 hits56 hits63 hits82 hits119 hits180 hits271
private theorem row_3_3_2 : prefixSum (fun d => fiber (3 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 12 6 4 12 12 24 hits63 hits70 hits89 hits126 hits187 hits278
private theorem row_3_3_3 : prefixSum (fun d => fiber (3 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 21 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 4 4 1 4 4 4 hits82 hits89 hits108 hits145 hits206 hits297
private theorem row_3_3_4 : prefixSum (fun d => fiber (3 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 12 12 4 6 12 12 hits119 hits126 hits145 hits182 hits243 hits334
private theorem row_3_3_5 : prefixSum (fun d => fiber (3 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 12 12 4 12 6 12 hits180 hits187 hits206 hits243 hits304 hits395
private theorem row_3_3_6 : prefixSum (fun d => fiber (3 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 12 24 4 12 12 6 hits271 hits278 hits297 hits334 hits395 hits486
private theorem row_3_4_1 : prefixSum (fun d => fiber (3 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 12 24 12 12 24 24 hits93 hits100 hits119 hits156 hits217 hits308
private theorem row_3_4_2 : prefixSum (fun d => fiber (3 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 24 12 12 12 24 36 hits100 hits107 hits126 hits163 hits224 hits315
private theorem row_3_4_3 : prefixSum (fun d => fiber (3 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 12 12 4 6 12 12 hits119 hits126 hits145 hits182 hits243 hits334
private theorem row_3_4_4 : prefixSum (fun d => fiber (3 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 62 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 12 12 6 8 12 12 hits156 hits163 hits182 hits219 hits280 hits371
private theorem row_3_4_5 : prefixSum (fun d => fiber (3 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 24 24 12 12 12 24 hits217 hits224 hits243 hits280 hits341 hits432
private theorem row_3_4_6 : prefixSum (fun d => fiber (3 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 24 36 12 12 24 12 hits308 hits315 hits334 hits371 hits432 hits523
private theorem row_3_5_1 : prefixSum (fun d => fiber (3 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 12 24 12 24 24 24 hits154 hits161 hits180 hits217 hits278 hits369
private theorem row_3_5_2 : prefixSum (fun d => fiber (3 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 24 12 12 24 12 28 hits161 hits168 hits187 hits224 hits285 hits376
private theorem row_3_5_3 : prefixSum (fun d => fiber (3 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 12 12 4 12 6 12 hits180 hits187 hits206 hits243 hits304 hits395
private theorem row_3_5_4 : prefixSum (fun d => fiber (3 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 24 24 12 12 12 24 hits217 hits224 hits243 hits280 hits341 hits432
private theorem row_3_5_5 : prefixSum (fun d => fiber (3 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 24 12 6 12 4 12 hits278 hits285 hits304 hits341 hits402 hits493
private theorem row_3_5_6 : prefixSum (fun d => fiber (3 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 24 28 12 24 12 12 hits369 hits376 hits395 hits432 hits493 hits584
private theorem row_3_6_1 : prefixSum (fun d => fiber (3 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 12 30 12 24 24 12 hits245 hits252 hits271 hits308 hits369 hits460
private theorem row_3_6_2 : prefixSum (fun d => fiber (3 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 166 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 30 24 24 36 28 24 hits252 hits259 hits278 hits315 hits376 hits467
private theorem row_3_6_3 : prefixSum (fun d => fiber (3 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 12 24 4 12 12 6 hits271 hits278 hits297 hits334 hits395 hits486
private theorem row_3_6_4 : prefixSum (fun d => fiber (3 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 24 36 12 12 24 12 hits308 hits315 hits334 hits371 hits432 hits523
private theorem row_3_6_5 : prefixSum (fun d => fiber (3 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 24 28 12 24 12 12 hits369 hits376 hits395 hits432 hits493 hits584
private theorem row_3_6_6 : prefixSum (fun d => fiber (3 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (3 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 12 24 6 12 12 4 hits460 hits467 hits486 hits523 hits584 hits675
private theorem row_4_1_1 : prefixSum (fun d => fiber (4 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 4 12 12 6 12 12 hits67 hits74 hits93 hits130 hits191 hits282
private theorem row_4_1_2 : prefixSum (fun d => fiber (4 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 12 12 24 12 24 24 hits74 hits81 hits100 hits137 hits198 hits289
private theorem row_4_1_3 : prefixSum (fun d => fiber (4 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 12 24 12 12 24 24 hits93 hits100 hits119 hits156 hits217 hits308
private theorem row_4_1_4 : prefixSum (fun d => fiber (4 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 6 12 12 4 12 12 hits130 hits137 hits156 hits193 hits254 hits345
private theorem row_4_1_5 : prefixSum (fun d => fiber (4 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 132 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 12 24 24 12 36 24 hits191 hits198 hits217 hits254 hits315 hits406
private theorem row_4_1_6 : prefixSum (fun d => fiber (4 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 12 24 24 12 24 12 hits282 hits289 hits308 hits345 hits406 hits497
private theorem row_4_2_1 : prefixSum (fun d => fiber (4 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 12 12 24 12 24 24 hits74 hits81 hits100 hits137 hits198 hits289
private theorem row_4_2_2 : prefixSum (fun d => fiber (4 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 12 4 12 6 12 12 hits81 hits88 hits107 hits144 hits205 hits296
private theorem row_4_2_3 : prefixSum (fun d => fiber (4 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 24 12 12 12 24 36 hits100 hits107 hits126 hits163 hits224 hits315
private theorem row_4_2_4 : prefixSum (fun d => fiber (4 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 12 6 12 4 12 12 hits137 hits144 hits163 hits200 hits261 hits352
private theorem row_4_2_5 : prefixSum (fun d => fiber (4 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 24 12 24 12 12 24 hits198 hits205 hits224 hits261 hits322 hits413
private theorem row_4_2_6 : prefixSum (fun d => fiber (4 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 24 12 36 12 24 12 hits289 hits296 hits315 hits352 hits413 hits504
private theorem row_4_3_1 : prefixSum (fun d => fiber (4 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 12 24 12 12 24 24 hits93 hits100 hits119 hits156 hits217 hits308
private theorem row_4_3_2 : prefixSum (fun d => fiber (4 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 24 12 12 12 24 36 hits100 hits107 hits126 hits163 hits224 hits315
private theorem row_4_3_3 : prefixSum (fun d => fiber (4 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 12 12 4 6 12 12 hits119 hits126 hits145 hits182 hits243 hits334
private theorem row_4_3_4 : prefixSum (fun d => fiber (4 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 62 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 12 12 6 8 12 12 hits156 hits163 hits182 hits219 hits280 hits371
private theorem row_4_3_5 : prefixSum (fun d => fiber (4 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 24 24 12 12 12 24 hits217 hits224 hits243 hits280 hits341 hits432
private theorem row_4_3_6 : prefixSum (fun d => fiber (4 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 24 36 12 12 24 12 hits308 hits315 hits334 hits371 hits432 hits523
private theorem row_4_4_1 : prefixSum (fun d => fiber (4 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 6 12 12 4 12 12 hits130 hits137 hits156 hits193 hits254 hits345
private theorem row_4_4_2 : prefixSum (fun d => fiber (4 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 12 6 12 4 12 12 hits137 hits144 hits163 hits200 hits261 hits352
private theorem row_4_4_3 : prefixSum (fun d => fiber (4 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 62 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 12 12 6 8 12 12 hits156 hits163 hits182 hits219 hits280 hits371
private theorem row_4_4_4 : prefixSum (fun d => fiber (4 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 25 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 4 4 8 1 4 4 hits193 hits200 hits219 hits256 hits317 hits408
private theorem row_4_4_5 : prefixSum (fun d => fiber (4 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 12 12 12 4 6 12 hits254 hits261 hits280 hits317 hits378 hits469
private theorem row_4_4_6 : prefixSum (fun d => fiber (4 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 12 12 12 4 12 6 hits345 hits352 hits371 hits408 hits469 hits560
private theorem row_4_5_1 : prefixSum (fun d => fiber (4 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 132 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 12 24 24 12 36 24 hits191 hits198 hits217 hits254 hits315 hits406
private theorem row_4_5_2 : prefixSum (fun d => fiber (4 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 24 12 24 12 12 24 hits198 hits205 hits224 hits261 hits322 hits413
private theorem row_4_5_3 : prefixSum (fun d => fiber (4 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 24 24 12 12 12 24 hits217 hits224 hits243 hits280 hits341 hits432
private theorem row_4_5_4 : prefixSum (fun d => fiber (4 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 12 12 12 4 6 12 hits254 hits261 hits280 hits317 hits378 hits469
private theorem row_4_5_5 : prefixSum (fun d => fiber (4 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 82 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 36 12 12 6 4 12 hits315 hits322 hits341 hits378 hits439 hits530
private theorem row_4_5_6 : prefixSum (fun d => fiber (4 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 24 24 24 12 12 12 hits406 hits413 hits432 hits469 hits530 hits621
private theorem row_4_6_1 : prefixSum (fun d => fiber (4 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 12 24 24 12 24 12 hits282 hits289 hits308 hits345 hits406 hits497
private theorem row_4_6_2 : prefixSum (fun d => fiber (4 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 24 12 36 12 24 12 hits289 hits296 hits315 hits352 hits413 hits504
private theorem row_4_6_3 : prefixSum (fun d => fiber (4 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 24 36 12 12 24 12 hits308 hits315 hits334 hits371 hits432 hits523
private theorem row_4_6_4 : prefixSum (fun d => fiber (4 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 12 12 12 4 12 6 hits345 hits352 hits371 hits408 hits469 hits560
private theorem row_4_6_5 : prefixSum (fun d => fiber (4 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 24 24 24 12 12 12 hits406 hits413 hits432 hits469 hits530 hits621
private theorem row_4_6_6 : prefixSum (fun d => fiber (4 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (4 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 12 12 12 6 12 4 hits497 hits504 hits523 hits560 hits621 hits712
private theorem row_5_1_1 : prefixSum (fun d => fiber (5 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 82 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 4 12 12 12 30 12 hits128 hits135 hits154 hits191 hits252 hits343
private theorem row_5_1_2 : prefixSum (fun d => fiber (5 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 12 12 24 24 24 24 hits135 hits142 hits161 hits198 hits259 hits350
private theorem row_5_1_3 : prefixSum (fun d => fiber (5 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 12 24 12 24 24 24 hits154 hits161 hits180 hits217 hits278 hits369
private theorem row_5_1_4 : prefixSum (fun d => fiber (5 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 132 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 12 24 24 12 36 24 hits191 hits198 hits217 hits254 hits315 hits406
private theorem row_5_1_5 : prefixSum (fun d => fiber (5 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 166 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 30 24 24 36 28 24 hits252 hits259 hits278 hits315 hits376 hits467
private theorem row_5_1_6 : prefixSum (fun d => fiber (5 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 12 24 24 24 24 12 hits343 hits350 hits369 hits406 hits467 hits558
private theorem row_5_2_1 : prefixSum (fun d => fiber (5 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 12 12 24 24 24 24 hits135 hits142 hits161 hits198 hits259 hits350
private theorem row_5_2_2 : prefixSum (fun d => fiber (5 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 12 4 12 12 6 12 hits142 hits149 hits168 hits205 hits266 hits357
private theorem row_5_2_3 : prefixSum (fun d => fiber (5 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 24 12 12 24 12 28 hits161 hits168 hits187 hits224 hits285 hits376
private theorem row_5_2_4 : prefixSum (fun d => fiber (5 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 24 12 24 12 12 24 hits198 hits205 hits224 hits261 hits322 hits413
private theorem row_5_2_5 : prefixSum (fun d => fiber (5 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 24 6 12 12 4 12 hits259 hits266 hits285 hits322 hits383 hits474
private theorem row_5_2_6 : prefixSum (fun d => fiber (5 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 24 12 28 24 12 12 hits350 hits357 hits376 hits413 hits474 hits565
private theorem row_5_3_1 : prefixSum (fun d => fiber (5 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 12 24 12 24 24 24 hits154 hits161 hits180 hits217 hits278 hits369
private theorem row_5_3_2 : prefixSum (fun d => fiber (5 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 24 12 12 24 12 28 hits161 hits168 hits187 hits224 hits285 hits376
private theorem row_5_3_3 : prefixSum (fun d => fiber (5 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 12 12 4 12 6 12 hits180 hits187 hits206 hits243 hits304 hits395
private theorem row_5_3_4 : prefixSum (fun d => fiber (5 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 24 24 12 12 12 24 hits217 hits224 hits243 hits280 hits341 hits432
private theorem row_5_3_5 : prefixSum (fun d => fiber (5 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 24 12 6 12 4 12 hits278 hits285 hits304 hits341 hits402 hits493
private theorem row_5_3_6 : prefixSum (fun d => fiber (5 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 24 28 12 24 12 12 hits369 hits376 hits395 hits432 hits493 hits584
private theorem row_5_4_1 : prefixSum (fun d => fiber (5 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 132 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 12 24 24 12 36 24 hits191 hits198 hits217 hits254 hits315 hits406
private theorem row_5_4_2 : prefixSum (fun d => fiber (5 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 24 12 24 12 12 24 hits198 hits205 hits224 hits261 hits322 hits413
private theorem row_5_4_3 : prefixSum (fun d => fiber (5 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 24 24 12 12 12 24 hits217 hits224 hits243 hits280 hits341 hits432
private theorem row_5_4_4 : prefixSum (fun d => fiber (5 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 12 12 12 4 6 12 hits254 hits261 hits280 hits317 hits378 hits469
private theorem row_5_4_5 : prefixSum (fun d => fiber (5 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 82 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 36 12 12 6 4 12 hits315 hits322 hits341 hits378 hits439 hits530
private theorem row_5_4_6 : prefixSum (fun d => fiber (5 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 24 24 24 12 12 12 hits406 hits413 hits432 hits469 hits530 hits621
private theorem row_5_5_1 : prefixSum (fun d => fiber (5 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 166 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 30 24 24 36 28 24 hits252 hits259 hits278 hits315 hits376 hits467
private theorem row_5_5_2 : prefixSum (fun d => fiber (5 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 24 6 12 12 4 12 hits259 hits266 hits285 hits322 hits383 hits474
private theorem row_5_5_3 : prefixSum (fun d => fiber (5 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 24 12 6 12 4 12 hits278 hits285 hits304 hits341 hits402 hits493
private theorem row_5_5_4 : prefixSum (fun d => fiber (5 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 82 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 36 12 12 6 4 12 hits315 hits322 hits341 hits378 hits439 hits530
private theorem row_5_5_5 : prefixSum (fun d => fiber (5 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 45 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 28 4 4 4 1 4 hits376 hits383 hits402 hits439 hits500 hits591
private theorem row_5_5_6 : prefixSum (fun d => fiber (5 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 24 12 12 12 4 6 hits467 hits474 hits493 hits530 hits591 hits682
private theorem row_5_6_1 : prefixSum (fun d => fiber (5 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 12 24 24 24 24 12 hits343 hits350 hits369 hits406 hits467 hits558
private theorem row_5_6_2 : prefixSum (fun d => fiber (5 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 24 12 28 24 12 12 hits350 hits357 hits376 hits413 hits474 hits565
private theorem row_5_6_3 : prefixSum (fun d => fiber (5 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 24 28 12 24 12 12 hits369 hits376 hits395 hits432 hits493 hits584
private theorem row_5_6_4 : prefixSum (fun d => fiber (5 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 24 24 24 12 12 12 hits406 hits413 hits432 hits469 hits530 hits621
private theorem row_5_6_5 : prefixSum (fun d => fiber (5 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 24 12 12 12 4 6 hits467 hits474 hits493 hits530 hits591 hits682
private theorem row_5_6_6 : prefixSum (fun d => fiber (5 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (5 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 12 12 12 12 6 4 hits558 hits565 hits584 hits621 hits682 hits773
private theorem row_6_1_1 : prefixSum (fun d => fiber (6 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 62 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 1 ^ 3 + 1 ^ 3 + d ^ 3)) 8 12 12 12 12 6 hits219 hits226 hits245 hits282 hits343 hits434
private theorem row_6_1_2 : prefixSum (fun d => fiber (6 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 1 ^ 3 + 2 ^ 3 + d ^ 3)) 12 12 30 24 24 12 hits226 hits233 hits252 hits289 hits350 hits441
private theorem row_6_1_3 : prefixSum (fun d => fiber (6 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 1 ^ 3 + 3 ^ 3 + d ^ 3)) 12 30 12 24 24 12 hits245 hits252 hits271 hits308 hits369 hits460
private theorem row_6_1_4 : prefixSum (fun d => fiber (6 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 1 ^ 3 + 4 ^ 3 + d ^ 3)) 12 24 24 12 24 12 hits282 hits289 hits308 hits345 hits406 hits497
private theorem row_6_1_5 : prefixSum (fun d => fiber (6 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 1 ^ 3 + 5 ^ 3 + d ^ 3)) 12 24 24 24 24 12 hits343 hits350 hits369 hits406 hits467 hits558
private theorem row_6_1_6 : prefixSum (fun d => fiber (6 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 1 ^ 3 + 6 ^ 3 + d ^ 3)) 6 12 12 12 12 4 hits434 hits441 hits460 hits497 hits558 hits649
private theorem row_6_2_1 : prefixSum (fun d => fiber (6 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 2 ^ 3 + 1 ^ 3 + d ^ 3)) 12 12 30 24 24 12 hits226 hits233 hits252 hits289 hits350 hits441
private theorem row_6_2_2 : prefixSum (fun d => fiber (6 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 2 ^ 3 + 2 ^ 3 + d ^ 3)) 12 4 24 12 12 6 hits233 hits240 hits259 hits296 hits357 hits448
private theorem row_6_2_3 : prefixSum (fun d => fiber (6 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 166 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 2 ^ 3 + 3 ^ 3 + d ^ 3)) 30 24 24 36 28 24 hits252 hits259 hits278 hits315 hits376 hits467
private theorem row_6_2_4 : prefixSum (fun d => fiber (6 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 2 ^ 3 + 4 ^ 3 + d ^ 3)) 24 12 36 12 24 12 hits289 hits296 hits315 hits352 hits413 hits504
private theorem row_6_2_5 : prefixSum (fun d => fiber (6 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 2 ^ 3 + 5 ^ 3 + d ^ 3)) 24 12 28 24 12 12 hits350 hits357 hits376 hits413 hits474 hits565
private theorem row_6_2_6 : prefixSum (fun d => fiber (6 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 2 ^ 3 + 6 ^ 3 + d ^ 3)) 12 6 24 12 12 4 hits441 hits448 hits467 hits504 hits565 hits656
private theorem row_6_3_1 : prefixSum (fun d => fiber (6 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 114 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 3 ^ 3 + 1 ^ 3 + d ^ 3)) 12 30 12 24 24 12 hits245 hits252 hits271 hits308 hits369 hits460
private theorem row_6_3_2 : prefixSum (fun d => fiber (6 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 166 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 3 ^ 3 + 2 ^ 3 + d ^ 3)) 30 24 24 36 28 24 hits252 hits259 hits278 hits315 hits376 hits467
private theorem row_6_3_3 : prefixSum (fun d => fiber (6 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 3 ^ 3 + 3 ^ 3 + d ^ 3)) 12 24 4 12 12 6 hits271 hits278 hits297 hits334 hits395 hits486
private theorem row_6_3_4 : prefixSum (fun d => fiber (6 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 3 ^ 3 + 4 ^ 3 + d ^ 3)) 24 36 12 12 24 12 hits308 hits315 hits334 hits371 hits432 hits523
private theorem row_6_3_5 : prefixSum (fun d => fiber (6 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 3 ^ 3 + 5 ^ 3 + d ^ 3)) 24 28 12 24 12 12 hits369 hits376 hits395 hits432 hits493 hits584
private theorem row_6_3_6 : prefixSum (fun d => fiber (6 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 3 ^ 3 + 6 ^ 3 + d ^ 3)) 12 24 6 12 12 4 hits460 hits467 hits486 hits523 hits584 hits675
private theorem row_6_4_1 : prefixSum (fun d => fiber (6 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 4 ^ 3 + 1 ^ 3 + d ^ 3)) 12 24 24 12 24 12 hits282 hits289 hits308 hits345 hits406 hits497
private theorem row_6_4_2 : prefixSum (fun d => fiber (6 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 4 ^ 3 + 2 ^ 3 + d ^ 3)) 24 12 36 12 24 12 hits289 hits296 hits315 hits352 hits413 hits504
private theorem row_6_4_3 : prefixSum (fun d => fiber (6 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 4 ^ 3 + 3 ^ 3 + d ^ 3)) 24 36 12 12 24 12 hits308 hits315 hits334 hits371 hits432 hits523
private theorem row_6_4_4 : prefixSum (fun d => fiber (6 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 4 ^ 3 + 4 ^ 3 + d ^ 3)) 12 12 12 4 12 6 hits345 hits352 hits371 hits408 hits469 hits560
private theorem row_6_4_5 : prefixSum (fun d => fiber (6 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 4 ^ 3 + 5 ^ 3 + d ^ 3)) 24 24 24 12 12 12 hits406 hits413 hits432 hits469 hits530 hits621
private theorem row_6_4_6 : prefixSum (fun d => fiber (6 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 4 ^ 3 + 6 ^ 3 + d ^ 3)) 12 12 12 6 12 4 hits497 hits504 hits523 hits560 hits621 hits712
private theorem row_6_5_1 : prefixSum (fun d => fiber (6 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 120 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 5 ^ 3 + 1 ^ 3 + d ^ 3)) 12 24 24 24 24 12 hits343 hits350 hits369 hits406 hits467 hits558
private theorem row_6_5_2 : prefixSum (fun d => fiber (6 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 5 ^ 3 + 2 ^ 3 + d ^ 3)) 24 12 28 24 12 12 hits350 hits357 hits376 hits413 hits474 hits565
private theorem row_6_5_3 : prefixSum (fun d => fiber (6 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 112 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 5 ^ 3 + 3 ^ 3 + d ^ 3)) 24 28 12 24 12 12 hits369 hits376 hits395 hits432 hits493 hits584
private theorem row_6_5_4 : prefixSum (fun d => fiber (6 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 108 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 5 ^ 3 + 4 ^ 3 + d ^ 3)) 24 24 24 12 12 12 hits406 hits413 hits432 hits469 hits530 hits621
private theorem row_6_5_5 : prefixSum (fun d => fiber (6 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 5 ^ 3 + 5 ^ 3 + d ^ 3)) 24 12 12 12 4 6 hits467 hits474 hits493 hits530 hits591 hits682
private theorem row_6_5_6 : prefixSum (fun d => fiber (6 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 5 ^ 3 + 6 ^ 3 + d ^ 3)) 12 12 12 12 6 4 hits558 hits565 hits584 hits621 hits682 hits773
private theorem row_6_6_1 : prefixSum (fun d => fiber (6 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 6 ^ 3 + 1 ^ 3 + d ^ 3)) 6 12 12 12 12 4 hits434 hits441 hits460 hits497 hits558 hits649
private theorem row_6_6_2 : prefixSum (fun d => fiber (6 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 6 ^ 3 + 2 ^ 3 + d ^ 3)) 12 6 24 12 12 4 hits441 hits448 hits467 hits504 hits565 hits656
private theorem row_6_6_3 : prefixSum (fun d => fiber (6 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 6 = 70 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 6 ^ 3 + 3 ^ 3 + d ^ 3)) 12 24 6 12 12 4 hits460 hits467 hits486 hits523 hits584 hits675
private theorem row_6_6_4 : prefixSum (fun d => fiber (6 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 6 ^ 3 + 4 ^ 3 + d ^ 3)) 12 12 12 6 12 4 hits497 hits504 hits523 hits560 hits621 hits712
private theorem row_6_6_5 : prefixSum (fun d => fiber (6 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 6 = 58 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 6 ^ 3 + 5 ^ 3 + d ^ 3)) 12 12 12 12 6 4 hits558 hits565 hits584 hits621 hits682 hits773
private theorem row_6_6_6 : prefixSum (fun d => fiber (6 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 6 = 21 := by
  exact joinRows (fun d => fiber (6 ^ 3 + 6 ^ 3 + 6 ^ 3 + d ^ 3)) 4 4 4 4 4 1 hits649 hits656 hits675 hits712 hits773 hits864
private theorem row_1_1 : prefixSum (fun c => prefixSum (fun d => fiber (1 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 343 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (1 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 25 58 58 58 82 62 row_1_1_1 row_1_1_2 row_1_1_3 row_1_1_4 row_1_1_5 row_1_1_6
private theorem row_1_2 : prefixSum (fun c => prefixSum (fun d => fiber (1 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 572 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (1 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 58 58 114 108 120 114 row_1_2_1 row_1_2_2 row_1_2_3 row_1_2_4 row_1_2_5 row_1_2_6
private theorem row_1_3 : prefixSum (fun c => prefixSum (fun d => fiber (1 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 572 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (1 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 58 114 58 108 120 114 row_1_3_1 row_1_3_2 row_1_3_3 row_1_3_4 row_1_3_5 row_1_3_6
private theorem row_1_4 : prefixSum (fun c => prefixSum (fun d => fiber (1 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 572 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (1 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 58 108 108 58 132 108 row_1_4_1 row_1_4_2 row_1_4_3 row_1_4_4 row_1_4_5 row_1_4_6
private theorem row_1_5 : prefixSum (fun c => prefixSum (fun d => fiber (1 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 740 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (1 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 82 120 120 132 166 120 row_1_5_1 row_1_5_2 row_1_5_3 row_1_5_4 row_1_5_5 row_1_5_6
private theorem row_1_6 : prefixSum (fun c => prefixSum (fun d => fiber (1 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 576 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (1 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 62 114 114 108 120 58 row_1_6_1 row_1_6_2 row_1_6_3 row_1_6_4 row_1_6_5 row_1_6_6
private theorem row_2_1 : prefixSum (fun c => prefixSum (fun d => fiber (2 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 572 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (2 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 58 58 114 108 120 114 row_2_1_1 row_2_1_2 row_2_1_3 row_2_1_4 row_2_1_5 row_2_1_6
private theorem row_2_2 : prefixSum (fun c => prefixSum (fun d => fiber (2 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 335 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (2 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 58 21 70 58 58 70 row_2_2_1 row_2_2_2 row_2_2_3 row_2_2_4 row_2_2_5 row_2_2_6
private theorem row_2_3 : prefixSum (fun c => prefixSum (fun d => fiber (2 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 652 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (2 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 114 70 70 120 112 166 row_2_3_1 row_2_3_2 row_2_3_3 row_2_3_4 row_2_3_5 row_2_3_6
private theorem row_2_4 : prefixSum (fun c => prefixSum (fun d => fiber (2 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 572 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (2 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 108 58 120 58 108 120 row_2_4_1 row_2_4_2 row_2_4_3 row_2_4_4 row_2_4_5 row_2_4_6
private theorem row_2_5 : prefixSum (fun c => prefixSum (fun d => fiber (2 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 580 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (2 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 120 58 112 108 70 112 row_2_5_1 row_2_5_2 row_2_5_3 row_2_5_4 row_2_5_5 row_2_5_6
private theorem row_2_6 : prefixSum (fun c => prefixSum (fun d => fiber (2 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 652 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (2 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 114 70 166 120 112 70 row_2_6_1 row_2_6_2 row_2_6_3 row_2_6_4 row_2_6_5 row_2_6_6
private theorem row_3_1 : prefixSum (fun c => prefixSum (fun d => fiber (3 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 572 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (3 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 58 114 58 108 120 114 row_3_1_1 row_3_1_2 row_3_1_3 row_3_1_4 row_3_1_5 row_3_1_6
private theorem row_3_2 : prefixSum (fun c => prefixSum (fun d => fiber (3 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 652 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (3 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 114 70 70 120 112 166 row_3_2_1 row_3_2_2 row_3_2_3 row_3_2_4 row_3_2_5 row_3_2_6
private theorem row_3_3 : prefixSum (fun c => prefixSum (fun d => fiber (3 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 335 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (3 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 58 70 21 58 58 70 row_3_3_1 row_3_3_2 row_3_3_3 row_3_3_4 row_3_3_5 row_3_3_6
private theorem row_3_4 : prefixSum (fun c => prefixSum (fun d => fiber (3 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 576 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (3 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 108 120 58 62 108 120 row_3_4_1 row_3_4_2 row_3_4_3 row_3_4_4 row_3_4_5 row_3_4_6
private theorem row_3_5 : prefixSum (fun c => prefixSum (fun d => fiber (3 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 580 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (3 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 120 112 58 108 70 112 row_3_5_1 row_3_5_2 row_3_5_3 row_3_5_4 row_3_5_5 row_3_5_6
private theorem row_3_6 : prefixSum (fun c => prefixSum (fun d => fiber (3 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 652 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (3 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 114 166 70 120 112 70 row_3_6_1 row_3_6_2 row_3_6_3 row_3_6_4 row_3_6_5 row_3_6_6
private theorem row_4_1 : prefixSum (fun c => prefixSum (fun d => fiber (4 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 572 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (4 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 58 108 108 58 132 108 row_4_1_1 row_4_1_2 row_4_1_3 row_4_1_4 row_4_1_5 row_4_1_6
private theorem row_4_2 : prefixSum (fun c => prefixSum (fun d => fiber (4 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 572 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (4 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 108 58 120 58 108 120 row_4_2_1 row_4_2_2 row_4_2_3 row_4_2_4 row_4_2_5 row_4_2_6
private theorem row_4_3 : prefixSum (fun c => prefixSum (fun d => fiber (4 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 576 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (4 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 108 120 58 62 108 120 row_4_3_1 row_4_3_2 row_4_3_3 row_4_3_4 row_4_3_5 row_4_3_6
private theorem row_4_4 : prefixSum (fun c => prefixSum (fun d => fiber (4 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 319 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (4 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 58 58 62 25 58 58 row_4_4_1 row_4_4_2 row_4_4_3 row_4_4_4 row_4_4_5 row_4_4_6
private theorem row_4_5 : prefixSum (fun c => prefixSum (fun d => fiber (4 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 596 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (4 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 132 108 108 58 82 108 row_4_5_1 row_4_5_2 row_4_5_3 row_4_5_4 row_4_5_5 row_4_5_6
private theorem row_4_6 : prefixSum (fun c => prefixSum (fun d => fiber (4 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 572 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (4 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 108 120 120 58 108 58 row_4_6_1 row_4_6_2 row_4_6_3 row_4_6_4 row_4_6_5 row_4_6_6
private theorem row_5_1 : prefixSum (fun c => prefixSum (fun d => fiber (5 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 740 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (5 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 82 120 120 132 166 120 row_5_1_1 row_5_1_2 row_5_1_3 row_5_1_4 row_5_1_5 row_5_1_6
private theorem row_5_2 : prefixSum (fun c => prefixSum (fun d => fiber (5 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 580 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (5 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 120 58 112 108 70 112 row_5_2_1 row_5_2_2 row_5_2_3 row_5_2_4 row_5_2_5 row_5_2_6
private theorem row_5_3 : prefixSum (fun c => prefixSum (fun d => fiber (5 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 580 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (5 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 120 112 58 108 70 112 row_5_3_1 row_5_3_2 row_5_3_3 row_5_3_4 row_5_3_5 row_5_3_6
private theorem row_5_4 : prefixSum (fun c => prefixSum (fun d => fiber (5 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 596 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (5 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 132 108 108 58 82 108 row_5_4_1 row_5_4_2 row_5_4_3 row_5_4_4 row_5_4_5 row_5_4_6
private theorem row_5_5 : prefixSum (fun c => prefixSum (fun d => fiber (5 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 503 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (5 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 166 70 70 82 45 70 row_5_5_1 row_5_5_2 row_5_5_3 row_5_5_4 row_5_5_5 row_5_5_6
private theorem row_5_6 : prefixSum (fun c => prefixSum (fun d => fiber (5 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 580 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (5 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 120 112 112 108 70 58 row_5_6_1 row_5_6_2 row_5_6_3 row_5_6_4 row_5_6_5 row_5_6_6
private theorem row_6_1 : prefixSum (fun c => prefixSum (fun d => fiber (6 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 576 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (6 ^ 3 + 1 ^ 3 + c ^ 3 + d ^ 3)) 6) 62 114 114 108 120 58 row_6_1_1 row_6_1_2 row_6_1_3 row_6_1_4 row_6_1_5 row_6_1_6
private theorem row_6_2 : prefixSum (fun c => prefixSum (fun d => fiber (6 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 652 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (6 ^ 3 + 2 ^ 3 + c ^ 3 + d ^ 3)) 6) 114 70 166 120 112 70 row_6_2_1 row_6_2_2 row_6_2_3 row_6_2_4 row_6_2_5 row_6_2_6
private theorem row_6_3 : prefixSum (fun c => prefixSum (fun d => fiber (6 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 652 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (6 ^ 3 + 3 ^ 3 + c ^ 3 + d ^ 3)) 6) 114 166 70 120 112 70 row_6_3_1 row_6_3_2 row_6_3_3 row_6_3_4 row_6_3_5 row_6_3_6
private theorem row_6_4 : prefixSum (fun c => prefixSum (fun d => fiber (6 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 572 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (6 ^ 3 + 4 ^ 3 + c ^ 3 + d ^ 3)) 6) 108 120 120 58 108 58 row_6_4_1 row_6_4_2 row_6_4_3 row_6_4_4 row_6_4_5 row_6_4_6
private theorem row_6_5 : prefixSum (fun c => prefixSum (fun d => fiber (6 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 580 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (6 ^ 3 + 5 ^ 3 + c ^ 3 + d ^ 3)) 6) 120 112 112 108 70 58 row_6_5_1 row_6_5_2 row_6_5_3 row_6_5_4 row_6_5_5 row_6_5_6
private theorem row_6_6 : prefixSum (fun c => prefixSum (fun d => fiber (6 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 6 = 335 := by
  exact joinRows (fun c => prefixSum (fun d => fiber (6 ^ 3 + 6 ^ 3 + c ^ 3 + d ^ 3)) 6) 58 70 70 58 58 21 row_6_6_1 row_6_6_2 row_6_6_3 row_6_6_4 row_6_6_5 row_6_6_6
private theorem row_1 : prefixSum (fun b => prefixSum (fun c => prefixSum (fun d => fiber (1 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 6 = 3375 := by
  exact joinRows (fun b => prefixSum (fun c => prefixSum (fun d => fiber (1 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 343 572 572 572 740 576 row_1_1 row_1_2 row_1_3 row_1_4 row_1_5 row_1_6
private theorem row_2 : prefixSum (fun b => prefixSum (fun c => prefixSum (fun d => fiber (2 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 6 = 3363 := by
  exact joinRows (fun b => prefixSum (fun c => prefixSum (fun d => fiber (2 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 572 335 652 572 580 652 row_2_1 row_2_2 row_2_3 row_2_4 row_2_5 row_2_6
private theorem row_3 : prefixSum (fun b => prefixSum (fun c => prefixSum (fun d => fiber (3 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 6 = 3367 := by
  exact joinRows (fun b => prefixSum (fun c => prefixSum (fun d => fiber (3 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 572 652 335 576 580 652 row_3_1 row_3_2 row_3_3 row_3_4 row_3_5 row_3_6
private theorem row_4 : prefixSum (fun b => prefixSum (fun c => prefixSum (fun d => fiber (4 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 6 = 3207 := by
  exact joinRows (fun b => prefixSum (fun c => prefixSum (fun d => fiber (4 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 572 572 576 319 596 572 row_4_1 row_4_2 row_4_3 row_4_4 row_4_5 row_4_6
private theorem row_5 : prefixSum (fun b => prefixSum (fun c => prefixSum (fun d => fiber (5 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 6 = 3579 := by
  exact joinRows (fun b => prefixSum (fun c => prefixSum (fun d => fiber (5 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 740 580 580 596 503 580 row_5_1 row_5_2 row_5_3 row_5_4 row_5_5 row_5_6
private theorem row_6 : prefixSum (fun b => prefixSum (fun c => prefixSum (fun d => fiber (6 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 6 = 3367 := by
  exact joinRows (fun b => prefixSum (fun c => prefixSum (fun d => fiber (6 ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 576 652 652 572 580 335 row_6_1 row_6_2 row_6_3 row_6_4 row_6_5 row_6_6
private theorem row : prefixSum (fun a => prefixSum (fun b => prefixSum (fun c => prefixSum (fun d => fiber (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 6) 6 = 20258 := by
  exact joinRows (fun a => prefixSum (fun b => prefixSum (fun c => prefixSum (fun d => fiber (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) 6) 6) 6) 3375 3363 3367 3207 3579 3367 row_1 row_2 row_3 row_4 row_5 row_6

theorem target_bound : target_pred (20258) := by
  unfold target_pred
  simp only [Finset.card_filter, Finset.sum_product, sumBox]
  have h := row.le
  unfold fiber at h
  exact_mod_cast h
end SharpBounds

#print axioms SharpBounds.target_bound
