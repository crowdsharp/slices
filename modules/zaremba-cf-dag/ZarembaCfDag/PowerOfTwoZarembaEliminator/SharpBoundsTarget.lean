import ZarembaCfDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace ZarembaCfDag.PowerOfTwoZarembaEliminator


private def pair : List ℕ → ℕ × ℕ
  | [] => (1,0)
  | a :: w => (a * (pair w).1 + (pair w).2, (pair w).1)

private def digitMatrix (a : ℕ) : Matrix (Fin 2) (Fin 2) ℕ := !![a,1;1,0]

private def mat (w : List ℕ) : Matrix (Fin 2) (Fin 2) ℕ := (w.map digitMatrix).prod

private lemma mat_nil : mat [] = 1 := rfl
private lemma mat_cons (a : ℕ) (w : List ℕ) : mat (a::w) = digitMatrix a * mat w := by
  simp [mat]
private lemma mat_single (a : ℕ) : mat [a] = digitMatrix a := by rw [mat_cons,mat_nil,mul_one]
private lemma mat_append (u v : List ℕ) : mat (u++v) = mat u * mat v := by
  simp [mat,List.prod_append]
private lemma digit_symmetric (a : ℕ) : Matrix.transpose (digitMatrix a) = digitMatrix a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
private lemma mat_reverse (w : List ℕ) : mat w.reverse = Matrix.transpose (mat w) := by
  induction w with
  | nil => simp [mat]
  | cons a w ih =>
    rw [List.reverse_cons,mat_append,mat_single,mat_cons,Matrix.transpose_mul,ih,digit_symmetric]
private lemma mat_pair (w : List ℕ) : mat w 0 0 = (pair w).1 ∧ mat w 1 0 = (pair w).2 := by
  induction w with
  | nil => simp [mat,pair]
  | cons a w ih =>
    rw [mat_cons]
    constructor <;> simp [Matrix.mul_apply,Fin.sum_univ_two,digitMatrix,pair,ih.1,ih.2]

private lemma center_even (b : ℕ) : mat [b+2,b] = !![(b+1)^2,b+2;b,1] := by
  rw [mat_cons,mat_single]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,digitMatrix]
  all_goals ring

private lemma center_odd (b : ℕ) :
    mat [b+1,1,1,b] = !![2*(b+1)^2,2*b+3;2*b+1,2] := by
  rw [mat_cons,mat_cons,mat_cons,mat_single]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,digitMatrix]
  all_goals ring

private lemma fold_even (w : List ℕ) (b : ℕ) :
    (pair (w ++ [b+2,b] ++ w.reverse)).1 = (pair (w ++ [b+1])).1^2 := by
  rw [← (mat_pair (w ++ [b+2,b] ++ w.reverse)).1, ← (mat_pair (w ++ [b+1])).1,
    mat_append (w ++ [b+2,b]) w.reverse, mat_append w [b+2,b], mat_reverse, center_even,
    mat_append w [b+1], mat_single]
  simp [Matrix.mul_apply,Fin.sum_univ_two,digitMatrix]; ring

private lemma fold_odd (w : List ℕ) (b : ℕ) :
    (pair (w ++ [b+1,1,1,b] ++ w.reverse)).1 = 2 * (pair (w ++ [b+1])).1^2 := by
  rw [← (mat_pair (w ++ [b+1,1,1,b] ++ w.reverse)).1, ← (mat_pair (w ++ [b+1])).1,
    mat_append (w ++ [b+1,1,1,b]) w.reverse, mat_append w [b+1,1,1,b],
    mat_reverse, center_odd, mat_append w [b+1], mat_single]
  simp [Matrix.mul_apply,Fin.sum_univ_two,digitMatrix]; ring

private def rems : List ℕ → ℕ → ℕ
  | w, 0 => (pair w).1
  | [], _+1 => 0
  | _::w, i+1 => rems w i

private lemma rems_one (w : List ℕ) : rems w 1 = (pair w).2 := by cases w <;> simp [rems,pair]

private lemma first_pos (w : List ℕ) (h : ∀ a ∈ w, 1≤a) : 0 < (pair w).1 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha : 0<a := h a List.mem_cons_self
    have hw := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    exact Nat.add_pos_left (Nat.mul_pos ha hw) _

private lemma tail_last (a : ℕ) (w : List ℕ) (h : 2 ≤ (a::w).getLastD 2) :
    2 ≤ w.getLastD 2 := by
  cases w with
  | nil => decide
  | cons b w => simpa only [List.getLastD_cons] using h

private lemma pair_strict (w : List ℕ) (h : ∀ a ∈ w, 1≤a) (hLast : 2 ≤ w.getLastD 2) :
    (pair w).2 < (pair w).1 := by
  cases w with
  | nil => decide
  | cons a w =>
    have ha : 1≤a := h a List.mem_cons_self
    change (pair w).1 < a*(pair w).1+(pair w).2
    cases w with
    | nil =>
      have ha2 : 2≤a := by simpa using hLast
      simpa [pair] using (show 1<a by omega)
    | cons b t =>
      have ht : 0 < (pair t).1 :=
        first_pos _ (fun d hd => h d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)))
      have hle : (pair (b::t)).1 ≤ a*(pair (b::t)).1 := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (pair (b::t)).1 ha
      change (pair (b::t)).1 < a*(pair (b::t)).1+(pair t).1
      omega

private lemma remainder_chain (w : List ℕ) (h : ∀ a ∈ w, 1≤a ∧ a≤5)
    (hLast : 2 ≤ w.getLastD 2) :
    rems w w.length = 1 ∧ rems w (w.length+1) = 0 ∧
      ∀ i : ℕ, i < w.length → 0 < rems w (i+1) ∧
        1 ≤ rems w i / rems w (i+1) ∧ rems w i / rems w (i+1) ≤ 5 ∧
        rems w (i+2) = rems w i % rems w (i+1) := by
  induction w with
  | nil => simp [rems,pair]
  | cons a w ih =>
    have hw (b) (hb : b∈w) := h b (List.mem_cons_of_mem _ hb)
    obtain ⟨hEnd,hZero,hSteps⟩ := ih hw (tail_last a w hLast)
    refine ⟨hEnd,hZero,?_⟩
    intro i hi
    cases i with
    | zero =>
      obtain ⟨ha1,ha5⟩ := h a List.mem_cons_self
      have hp := first_pos w (fun b hb => (hw b hb).1)
      have hlt := pair_strict w (fun b hb => (hw b hb).1) (tail_last a w hLast)
      let p := (pair w).1
      let q := (pair w).2
      have hd : (a*p+q)/p=a := by
        rw [Nat.mul_comm a p,Nat.mul_add_div hp,Nat.div_eq_of_lt hlt,Nat.add_zero]
      have hm : (a*p+q)%p=q := Nat.mul_add_mod_of_lt hlt
      simp only [rems, pair]
      change 0<p ∧ 1≤(a*p+q)/p ∧ (a*p+q)/p≤5 ∧ rems w 1=(a*p+q)%p
      rw [hd,hm,rems_one]
      exact ⟨hp,ha1,ha5,rfl⟩
    | succ i =>
      exact hSteps i (by simpa using hi)

private theorem has_witness (w : List ℕ) (h : ∀ a ∈ w, 1≤a ∧ a≤5)
    (hLast : 2 ≤ w.getLastD 2) (hne : w ≠ []) :
    Specs.HasZarembaFiveWitness (pair w).1 := by
  obtain ⟨he,hz,hSteps⟩ := remainder_chain w h hLast
  refine ⟨(pair w).2,w.length,rems w,?_,pair_strict w (fun a ha => (h a ha).1) hLast,
    by simp only [rems],rems_one w,he,hz,hSteps⟩
  cases w with
  | nil => exact (hne rfl).elim
  | cons a w =>
    exact first_pos w (fun x hx => (h x (List.mem_cons_of_mem _ hx)).1)

private theorem power_word (m : ℕ) (hm : 3≤m) :
    ∃ a b : ℕ, ∃ mid : List ℕ, 2≤a ∧ a≤4 ∧ 2≤b ∧ b≤4 ∧
      (∀ j ∈ a::(mid++[b]), 1≤j ∧ j≤5) ∧ (pair (a::(mid++[b]))).1 = 2^m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hsmall : m≤5
    · interval_cases m
      · exact ⟨2,2,[1],by decide,by decide,by decide,by decide,
          (by intro j hj; simp at hj; omega),by decide⟩
      · exact ⟨2,2,[3],by decide,by decide,by decide,by decide,
          (by intro j hj; simp at hj; omega),by decide⟩
      · exact ⟨4,3,[1,1],by decide,by decide,by decide,by decide,
          (by intro j hj; simp at hj; omega),by decide⟩
    · let k := m/2
      have hk : k<m := by dsimp [k]; omega
      have hk3 : 3≤k := by dsimp [k]; omega
      obtain ⟨a,b,mid,ha,ha',hb,hb',hDigits,hVal⟩ := ih k hk hk3
      let w := a::mid
      let t := b-1
      have ht : t+1=b := by dsimp [t]; omega
      have ht1 : 1≤t := by dsimp [t]; omega
      have ht3 : t≤3 := by dsimp [t]; omega
      let center := if m%2=0 then [t+2,t] else [t+1,1,1,t]
      have hCenter (j : ℕ) (hj : j∈center) : 1≤j ∧ j≤5 := by
        by_cases h : m%2=0 <;> simp [center,h] at hj <;> omega
      have hOld (j : ℕ) (hj : j∈mid) : 1≤j ∧ j≤5 :=
        hDigits j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
      have hRe : a::((mid++center++mid.reverse)++[a]) = w++center++w.reverse := by
        simp [w,List.append_assoc]
      have hKnown : (pair (w++[t+1])).1=2^k := by simpa only [w,ht,List.cons_append] using hVal
      refine ⟨a,a,mid++center++mid.reverse,ha,ha',ha,ha',?_,?_⟩
      · intro j hj
        simp only [List.mem_cons,List.mem_append,List.mem_reverse,List.not_mem_nil,or_false] at hj
        rcases hj with rfl | ((hm | hc) | hm) | rfl
        · omega
        · exact hOld _ hm
        · exact hCenter _ hc
        · exact hOld _ hm
        · omega
      · rw [hRe]
        by_cases h : m%2=0
        · have he : m=2*k := by dsimp [k]; omega
          simp only [center,ite_eq_left h]
          rw [fold_even,hKnown,he,Nat.mul_comm 2 k,pow_mul]
        · have he : m=2*k+1 := by dsimp [k]; omega
          simp only [center,ite_eq_right h]
          rw [fold_odd,hKnown,he,pow_succ 2 (2*k),Nat.mul_comm 2 k,pow_mul,Nat.mul_comm 2]

theorem power_of_two_zaremba_ok : ZarembaCfDag.Specs.PowerOfTwoZarembaEliminatorSpec := by

  intro m hm
  by_cases hsmall : m≤2
  · interval_cases m
    · exact has_witness [2] (by intro a ha; simp at ha; omega) (by decide) (by decide)
    · exact has_witness [4] (by intro a ha; simp at ha; omega) (by decide) (by decide)
  · obtain ⟨a,b,mid,_ha,_ha',hb,_hb',hDigits,hVal⟩ := power_word m (by omega)
    rw [← hVal]
    apply has_witness (a::(mid++[b])) hDigits _ (by simp)
    change 2 ≤ ((a::mid)++[b]).getLastD 2
    simpa only [List.getLastD_concat] using hb


end ZarembaCfDag.PowerOfTwoZarembaEliminator
