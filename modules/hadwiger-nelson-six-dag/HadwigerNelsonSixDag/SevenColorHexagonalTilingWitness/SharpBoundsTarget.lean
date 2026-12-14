import HadwigerNelsonSixDag.Specs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace HadwigerNelsonSixDag.SevenColorHexagonalTilingWitness

private noncomputable def cx (i j : ℤ) : ℝ := (4/5)*(i:ℝ)+(2/5)*(j:ℝ)
private noncomputable def cy (j : ℤ) : ℝ := (7/10)*(j:ℝ)
private noncomputable def rx (s t : ℝ) : ℝ := (4/5)*s+(2/5)*t
private noncomputable def ry (t : ℝ) : ℝ := (7/10)*t

private noncomputable def radiusSq (x y : ℝ) (i j : ℤ) : ℝ :=
  (x-cx i j)^2+(y-cy j)^2

private theorem low_triangle (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ 1) :
    radiusSq (rx s t) (ry t) 0 0 ≤ 11/50 ∨
      radiusSq (rx s t) (ry t) 1 0 ≤ 11/50 ∨
      radiusSq (rx s t) (ry t) 0 1 ≤ 11/50 := by
  let a : ℝ := 1-s-t
  have ha : 0 ≤ a := by dsimp [a]; linarith
  set d0 := radiusSq (rx s t) (ry t) 0 0
  set d1 := radiusSq (rx s t) (ry t) 1 0
  set d2 := radiusSq (rx s t) (ry t) 0 1
  have hVar : a*d0+s*d1+t*d2 = (16/25)*(a*s)+(13/20)*(a*t+s*t) := by
    dsimp [a,d0,d1,d2,radiusSq,cx,cy,rx,ry]
    push_cast
    ring
  have hPair : a*s+a*t+s*t ≤ 1/3 := by
    dsimp [a]
    nlinarith only [sq_nonneg (1-s-t-s),sq_nonneg (1-s-t-t),sq_nonneg (s-t)]
  have hUpper : a*d0+s*d1+t*d2 ≤ 13/60 := by
    rw [hVar]
    nlinarith only [hPair,mul_nonneg ha hs]
  by_contra! h
  obtain ⟨h0,h1,h2⟩ := h
  have hLower : (11/50 : ℝ) ≤ a*d0+s*d1+t*d2 := calc
    _ = a*(11/50)+s*(11/50)+t*(11/50) := by dsimp [a]; ring
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0.le ha)
      (mul_le_mul_of_nonneg_left h1.le hs)) (mul_le_mul_of_nonneg_left h2.le ht)
  linarith

private theorem shifted_triangle (i j e : ℤ) (he : e=1 ∨ e=-1) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ 1) :
    ∃ m n : ℤ, radiusSq (cx i j + (e:ℝ)*rx s t) (cy j + (e:ℝ)*ry t) m n ≤ 11/50 := by
  have hShift (u v : ℤ) :
      radiusSq (cx i j + (e:ℝ)*rx s t) (cy j + (e:ℝ)*ry t) (i+e*u) (j+e*v) =
        radiusSq (rx s t) (ry t) u v := by
    rcases he with rfl|rfl <;> simp only [radiusSq,cx,cy] <;> push_cast <;> ring
  rcases low_triangle s t hs ht hst with h|h|h
  · exact ⟨i+e*0,j+e*0,(hShift 0 0).trans_le h⟩
  · exact ⟨i+e*1,j+e*0,(hShift 1 0).trans_le h⟩
  · exact ⟨i+e*0,j+e*1,(hShift 0 1).trans_le h⟩

private theorem covered (x y : ℝ) : ∃ i j : ℤ, radiusSq x y i j ≤ 11/50 := by
  let v : ℝ := (10/7)*y
  let u : ℝ := (5/4)*(x-(2/5)*v)
  let i := ⌊u⌋
  let j := ⌊v⌋
  let s := u-(i:ℝ)
  let t := v-(j:ℝ)
  have hs : 0 ≤ s ∧ s < 1 := by
    exact ⟨Int.fract_nonneg u,Int.fract_lt_one u⟩
  have ht : 0 ≤ t ∧ t < 1 := by
    exact ⟨Int.fract_nonneg v,Int.fract_lt_one v⟩
  by_cases h : s+t ≤ 1
  · have hx : cx i j + (↑(1:ℤ):ℝ)*rx s t = x := by dsimp [cx,rx,s,t,u,v]; ring
    have hy : cy j + (↑(1:ℤ):ℝ)*ry t = y := by dsimp [cy,ry,t,v]; ring
    simpa only [hx,hy] using shifted_triangle i j 1 (Or.inl rfl) s t hs.1 ht.1 h
  · have hx : cx (i+1) (j+1) + (↑(-1:ℤ):ℝ)*rx (1-s) (1-t) = x := by
      dsimp [cx,rx,s,t,u,v]; push_cast; ring
    have hy : cy (j+1) + (↑(-1:ℤ):ℝ)*ry (1-t) = y := by
      dsimp [cy,ry,t,v]; push_cast; ring
    simpa only [hx,hy] using shifted_triangle (i+1) (j+1) (-1) (Or.inr rfl)
      (1-s) (1-t) (by linarith [hs.2]) (by linarith [ht.2]) (by linarith)

private noncomputable def hIdx (p : Fin 2 → ℝ) : ℤ := (covered (p 0) (p 1)).choose
private noncomputable def vIdx (p : Fin 2 → ℝ) : ℤ := (covered (p 0) (p 1)).choose_spec.choose

private theorem close_center (p : Fin 2 → ℝ) :
    radiusSq (p 0) (p 1) (hIdx p) (vIdx p) ≤ 11/50 :=
  (covered (p 0) (p 1)).choose_spec.choose_spec

private def residue (i j : ℤ) : Fin 7 :=
  ⟨((i+3*j)%7).toNat,by omega⟩

private theorem separated {i j k l : ℤ} (hc : residue i j = residue k l)
    (ha : i ≠ k ∨ j ≠ l) : (cx i j-cx k l)^2+(cy j-cy l)^2 ≥ 112/25 := by
  let a := i-k
  let b := j-l
  have hm := congrArg Fin.val hc
  change ((i+3*j)%7).toNat=((k+3*l)%7).toNat at hm
  have hMod : (a+3*b)%7=0 := by dsimp [a,b]; omega
  let z := (a+3*b)/7
  have hAz : a=7*z-3*b := by dsimp [z]; omega
  have hDiv : a^2+a*b+b^2=7*(7*z^2-5*z*b+b^2) := by rw [hAz]; ring
  have hPos : 0 < a^2+a*b+b^2 := by
    have hNz : a ≠ 0 ∨ b ≠ 0 := by dsimp [a,b]; omega
    rcases hNz with hz|hz
    · nlinarith only [sq_pos_of_ne_zero hz,sq_nonneg b,sq_nonneg (a+b)]
    · nlinarith only [sq_nonneg a,sq_pos_of_ne_zero hz,sq_nonneg (a+b)]
  have h7 : 7 ≤ a^2+a*b+b^2 := by omega
  have hCast : (7:ℝ) ≤ (a:ℝ)^2+(a:ℝ)*(b:ℝ)+(b:ℝ)^2 := by exact_mod_cast h7
  calc
    (112/25:ℝ) ≤ (16/25)*((a:ℝ)^2+(a:ℝ)*(b:ℝ)+(b:ℝ)^2)+(1/100)*(b:ℝ)^2 := by
      nlinarith only [hCast,sq_nonneg (b:ℝ)]
    _ = _ := by dsimp [a,b,cx,cy]; push_cast; ring

private theorem two_term (x y z : ℝ) :
    (x-y)^2 ≤ 2*((x-z)^2+(y-z)^2) := by nlinarith only [sq_nonneg (x+y-2*z)]

private theorem three_term (x y z w : ℝ) :
    (z-w)^2 ≤ 3*((z-x)^2+(x-y)^2+(y-w)^2) := by
  nlinarith only [sq_nonneg ((z-x)-(x-y)),sq_nonneg ((z-x)-(y-w)),
    sq_nonneg ((x-y)-(y-w))]

theorem seven_color_plane_tiling_ok : HadwigerNelsonSixDag.Specs.SevenColorHexagonalTilingWitnessSpec := by
  refine ⟨fun p => residue (hIdx p) (vIdx p),?_⟩
  intro p q hUnit hc
  have hP := close_center p
  have hQ := close_center q
  unfold radiusSq at hP hQ
  by_cases hi : hIdx p = hIdx q
  · by_cases hj : vIdx p = vIdx q
    · rw [← hi,← hj] at hQ
      have hx := two_term (p 0) (q 0) (cx (hIdx p) (vIdx p))
      have hy := two_term (p 1) (q 1) (cy (vIdx p))
      linarith only [hP,hQ,hx,hy,hUnit]
    · have hSep := separated hc (Or.inr hj)
      have hx := three_term (p 0) (q 0) (cx (hIdx p) (vIdx p)) (cx (hIdx q) (vIdx q))
      have hy := three_term (p 1) (q 1) (cy (vIdx p)) (cy (vIdx q))
      nlinarith only [hP,hQ,hSep,hx,hy,hUnit]
  · have hSep := separated hc (Or.inl hi)
    have hx := three_term (p 0) (q 0) (cx (hIdx p) (vIdx p)) (cx (hIdx q) (vIdx q))
    have hy := three_term (p 1) (q 1) (cy (vIdx p)) (cy (vIdx q))
    nlinarith only [hP,hQ,hSep,hx,hy,hUnit]


end HadwigerNelsonSixDag.SevenColorHexagonalTilingWitness
