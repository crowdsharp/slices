import Goldbach.InPlaceLogDP

/-! A linear list checker for array updates. The shifted source stream uses
zero below the shift; a proved refinement identifies the descending sweep. -/
set_option Elab.async false
namespace Goldbach
namespace InPlaceDP
open LogDP FixedPoint

def rowStep (upper : Bool) (f : Factor) (xs : List ℤ) : List ℤ :=
  List.zipWith (fun x y => x + if upper then ceilDiv (f.num*y) f.den else f.num*y/f.den)
    xs (List.replicate f.shift 0 ++ xs)

def sweepCheck (upper : Bool) (f : Factor) (a out : Buffer) : Bool :=
  out.toList == rowStep upper f a.toList

theorem rowStep_length (upper : Bool) (f : Factor) (xs : List ℤ) :
    (rowStep upper f xs).length = xs.length := by
  simp [rowStep,List.length_zipWith,Nat.min_eq_left (show xs.length ≤ f.shift+xs.length by omega)]

theorem rowStep_read (upper : Bool) (f : Factor) (a : Buffer) {b : ℕ} (hb : b<a.size) :
    (rowStep upper f a.toList)[b]?.getD 0 = roundedStep upper f (read a) b := by
  have hb' : b < a.toList.length := by simpa using hb
  have hrow : b < (rowStep upper f a.toList).length := by simpa [rowStep_length] using hb'
  rw [List.getElem?_eq_getElem hrow]
  simp only [Option.getD_some,rowStep,List.getElem_zipWith]
  rw [List.getElem_append]
  by_cases hk : f.shift ≤ b
  · have hnot : ¬b < (List.replicate f.shift (0 : ℤ)).length := by simpa using (show ¬b<f.shift by omega)
    simp only [hnot,dif_neg,List.length_replicate]
    have hk' : b-f.shift < a.size := (Nat.sub_le b f.shift).trans_lt hb
    cases upper <;> simp [roundedStep,upperStep,lowerStep,read,hk,getElem?_def,hb,hk',show ¬b<f.shift by omega]
  · have hlt : b < (List.replicate f.shift (0 : ℤ)).length := by simp; omega
    simp only [hlt,dif_pos,List.getElem_replicate]
    cases upper <;> simp [roundedStep,upperStep,lowerStep,read,hk,getElem?_def,hb,ceilDiv]

theorem sweep_eq_of_check (upper : Bool) (f : Factor) (a out : Buffer)
    (hc : sweepCheck upper f a out = true) : sweep upper f a = out := by
  have h : out.toList = rowStep upper f a.toList := by simpa [sweepCheck] using hc
  have hs : a.size = out.size := by
    have he := congrArg List.length h
    simpa only [Array.length_toList,rowStep_length] using he.symm
  apply Array.ext
  · simpa only [sweep_size] using hs
  · intro i hi ho
    have hi' : i < a.size := by simpa only [sweep_size] using hi
    have hout : read out i = roundedStep upper f (read a) i := by
      change out[i]?.getD 0 = _
      rw [← Array.getElem?_toList,h]
      exact rowStep_read upper f a hi'
    have he := (sweep_read upper f a hi').trans hout.symm
    simpa [read,getElem?_def,hi,ho] using he

/-- Keep the fold application explicit while composing checked transitions. -/
theorem foldl_cons_of_step {upper : Bool} {f : Factor} {fs : List Factor} {a b c : Buffer}
    (hs : sweep upper f a = b)
    (ht : fs.foldl (fun a f => sweep upper f a) b = c) :
    (f::fs).foldl (fun a f => sweep upper f a) a = c := by
  rw [List.foldl_cons,hs]
  exact ht

theorem foldl_append_of_steps {upper : Bool} {fs gs : List Factor} {a b c : Buffer}
    (hf : fs.foldl (fun a f => sweep upper f a) a = b)
    (hg : gs.foldl (fun a f => sweep upper f a) b = c) :
    (fs++gs).foldl (fun a f => sweep upper f a) a = c := by
  rw [List.foldl_append,hf]
  exact hg

end InPlaceDP
end Goldbach
