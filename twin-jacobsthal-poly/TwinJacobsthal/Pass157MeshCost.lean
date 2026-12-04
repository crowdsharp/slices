import TwinJacobsthal.Pass156InitialCount

namespace TwinJacobsthal.Pass157
open Pass126 Pass127 Pass128 Pass129 Pass139 Pass146 Pass149 Pass152
noncomputable section
set_option maxHeartbeats 4500000

def refinedErrors (err : ℕ → ℕ) (b : ℕ) : ℕ := err (b/4)

def prependWindows (err : ℕ → ℕ) (a b n : ℕ) (next : ℕ × ℕ) : ℕ × ℕ :=
  Nat.recOn (motive := fun _ => ℕ → ℕ × ℕ) n (fun _ => next)
    (fun _ suffix start => weightedCellStep err a start (suffix (start+1))) b

private theorem prependWindows_succ (err : ℕ → ℕ) (a b k : ℕ) (next : ℕ × ℕ) :
    prependWindows err a b (k+1) next =
      weightedCellStep err a b (prependWindows err a (b+1) k next) := rfl

def refinedCellStep (err : ℕ → ℕ) (a b : ℕ) (next : ℕ × ℕ) : ℕ × ℕ :=
  prependWindows (refinedErrors err) (4*a) (4*b) 4 next

def refinedCell (err : ℕ → ℕ) (a : ℕ) (cell : ℕ → ℕ × ℕ) (b : ℕ) : ℕ × ℕ :=
  if b % 4 = 0 then cell (b/4)
  else prependWindows (refinedErrors err) (4*a) b (4*(b/4+1)-b) (cell (b/4+1))

private theorem refinedCell_aligned (err : ℕ → ℕ) (a : ℕ) (cell : ℕ → ℕ × ℕ) (b : ℕ) :
    refinedCell err a cell (4*b) = cell b := by
  unfold refinedCell
  rw [if_pos (by omega),show 4*b/4=b by omega]

private theorem refinedCell_unfold {err : ℕ → ℕ} {a b : ℕ} {cell : ℕ → ℕ × ℕ}
    (hstep : ∀ d, d < a → b/4 ≤ d → cell d = refinedCellStep err a d (cell (d+1)))
    (hb : b < 4*a) :
    refinedCell err a cell b =
      prependWindows (refinedErrors err) (4*a) b (4*(b/4+1)-b) (cell (b/4+1)) := by
  unfold refinedCell
  split
  · rename_i h
    rw [hstep (b/4) (by omega) le_rfl]
    have he : 4*(b/4+1)-b=4 := by omega
    rw [he]
    have hmul : 4*(b/4)=b := by omega
    simp only [refinedCellStep,hmul]
  · rfl

theorem refinedCell_step {err : ℕ → ℕ} {a i b : ℕ} {cell : ℕ → ℕ × ℕ}
    (hstep : ∀ d, i ≤ d → d < a → cell d = refinedCellStep err a d (cell (d+1)))
    (hi : 4*i ≤ b) (hb : b < 4*a) :
    refinedCell err a cell b = weightedCellStep (refinedErrors err) (4*a) b
      (refinedCell err a cell (b+1)) := by
  rw [refinedCell_unfold (fun d hd hil => hstep d (by omega) hd) hb]
  by_cases hc : (b+1)%4=0
  · have h₁ : b+1=4*(b/4+1) := by omega
    have hd : 4*(b/4+1)-b=1 := by omega
    rw [hd,h₁,refinedCell_aligned]
    rfl
  · have h₁ : (b+1)/4=b/4 := by omega
    have ht : b+1<4*a := by omega
    rw [refinedCell_unfold (fun d hd hil => hstep d (by omega) hd) ht]
    have he : 4*(b/4+1)-b=(4*((b+1)/4+1)-(b+1))+1 := by omega
    conv_lhs => rw [he]
    simp only [prependWindows_succ,h₁]

private theorem suffix_sum_complete {i a : ℕ} (ha : i ≤ a) (f t : ℕ → ℕ)
    (hend : t a = 0) (hstep : ∀ b, i ≤ b → b < a → t b = t (b+1)+f b) :
    t i = ∑ k ∈ Finset.range (a-i), f (i+k) := by
  have h (n : ℕ) (hn : n ≤ a-i) : t i = t (i+n)+∑ k ∈ Finset.range n, f (i+k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih (by omega),hstep (i+n) (by omega) (by omega)]
      simp only [Nat.succ_eq_add_one,Nat.add_assoc]
      omega
  simpa only [Nat.add_sub_of_le ha,hend,zero_add] using h (a-i) le_rfl

private theorem suffix_variation {i a : ℕ} (ha : i ≤ a) (w : ℕ → ℕ) :
    (if i < a then w i else 0) +
      (∑ k ∈ Finset.range (a-i),
        let u := w (i+k)
        let v := if i+k+1 < a then w (i+k+1) else 0
        u-v+(v-u)) =
      if i < a then w i+w (a-1)+
        ∑ k ∈ Finset.range (a-i-1), (w (i+k+1)-w (i+k)+(w (i+k)-w (i+k+1)))
      else 0 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rw [if_pos ha,show a-i=(a-i-1)+1 by omega,Finset.sum_range_succ]
  have ht : i+(a-i-1) = a-1 := by omega
  have ht' : ¬ i+(a-i-1)+1 < a := by omega
  simp only [if_neg ht',Nat.sub_zero,Nat.zero_sub,add_zero]
  rw [ht]
  have hs : ∑ k ∈ Finset.range (a-i-1),
       (w (i+k)-(if i+k+1<a then w (i+k+1) else 0)+
        ((if i+k+1<a then w (i+k+1) else 0)-w (i+k))) =
      ∑ k ∈ Finset.range (a-i-1), (w (i+k+1)-w (i+k)+(w (i+k)-w (i+k+1))) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [if_pos (show i+k+1<a by omega),Nat.add_comm]
  rw [hs,if_pos ha,show a-i-1+1-1=a-i-1 by omega]
  omega

private theorem weighted_cost_eq {i a : ℕ} (ha : i ≤ a) (err : ℕ → ℕ) (e : ℕ)
    (cell : ℕ → ℕ × ℕ) (hend : cell a = (0,0))
    (hstep : ∀ b, i ≤ b → b < a → cell b = weightedCellStep err a b (cell (b+1))) :
    weightedCost err i a e (cell i) = abelChainCost err i a e := by
  have hmass := suffix_sum_complete ha (fun b => roundUp (2*blockWeight err b) b)
    (fun b => (cell b).1) (congrArg Prod.fst hend)
    (fun b hb ht => congrArg Prod.fst (hstep b hb ht))
  have hvar := suffix_sum_complete ha (fun b =>
    let w := blockWeight err b
    let v := if b+1 < a then blockWeight err (b+1) else 0
    w-v+(v-w)) (fun b => (cell b).2) (congrArg Prod.snd hend)
    (fun b hb ht => by
      have h := congrArg Prod.snd (hstep b hb ht)
      simpa only [weightedCellStep,Nat.add_assoc] using h)
  dsimp only at hmass hvar
  have hv := suffix_variation ha (blockWeight err)
  dsimp only at hv
  unfold weightedCost abelChainCost
  dsimp only
  rw [hmass,hvar,hv]
  rfl


private theorem round_up_scale32 (m b : ℕ) (hb : 0 < b) :
    roundUp (m*32) (32*b) = roundUp m b := by
  unfold roundUp
  have he : m*32+32*b-1 = 31+32*(m+b-1) := by omega
  rw [he,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < 32)]
  norm_num

def windowFractionCost (err : ℕ → ℕ) (a e : ℕ) (cell : ℕ → ℕ × ℕ) (j b : ℕ) : ℕ :=
  let w := blockWeight err b
  roundUp (1000115*((32*a)^2*e+
    ((cell (b+1)).1+roundUp (2*w*(32*(b+1)-j)) j)+
    roundUp (208*(w+(cell b).2)) 3750000)) 1000000

private theorem window_fraction_eq {j b a e : ℕ} {err : ℕ → ℕ} {cell : ℕ → ℕ × ℕ}
    (ht : b < a) (hend : cell a = (0,0))
    (hstep : ∀ k, b≤k → k<a → cell k=weightedCellStep err a k (cell (k+1))) :
    windowFractionCost err a e cell j b = fractionCost err j b a e := by
  have hmass := suffix_sum_complete (i:=b+1) (a:=a) (by omega)
    (fun c => roundUp (2*blockWeight err c) c) (fun c => (cell c).1)
    (congrArg Prod.fst hend) (fun c hc hc' => congrArg Prod.fst (hstep c (by omega) hc'))
  have hv := suffix_sum_complete (i:=b) (a:=a) ht.le
    (fun c => let w := blockWeight err c
              let v := if c+1<a then blockWeight err (c+1) else 0
              w-v+(v-w)) (fun c => (cell c).2) (congrArg Prod.snd hend)
    (fun c hc hc' => by
      simpa only [weightedCellStep,Nat.add_assoc] using congrArg Prod.snd (hstep c hc hc'))
  have hvar := suffix_variation ht.le (blockWeight err)
  dsimp only at hmass hv hvar
  rw [←hv,if_pos ht] at hvar
  have hvariation : blockVariation err b a = blockWeight err b + (cell b).2 := by
    simpa only [blockVariation, if_pos ht] using hvar.symm
  have hsum :
      (∑ k ∈ Finset.range (a-b),
        roundUp (2*blockWeight err (b+k)*(32*(b+k+1)-startTick j b k)) (startTick j b k)) =
      (cell (b+1)).1 + roundUp (2*blockWeight err b*(32*(b+1)-j)) j := by
    rw [show a-b=(a-(b+1))+1 by omega, Finset.sum_range_succ', hmass]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have he : b+(k+1) = b+1+k := by omega
    simp only [startTick,Nat.succ_ne_zero,if_false,he]
    rw [show 32*(b+1+k+1)-32*(b+1+k) = 32 by omega,round_up_scale32 _ _ (by omega)]
  unfold windowFractionCost fractionCost
  change roundUp (1000115*((32*a)^2*e+
      ((cell (b+1)).1+roundUp (2*blockWeight err b*(32*(b+1)-j)) j)+
      roundUp (208*(blockWeight err b+(cell b).2)) 3750000)) 1000000 = _
  rw [←hvariation,←hsum]

theorem refined_abel_eq {i a e : ℕ} {err : ℕ → ℕ} {cell : ℕ → ℕ × ℕ}
    (hi : i ≤ a) (hend : cell a = (0,0))
    (hstep : ∀ b, i ≤ b → b < a → cell b = refinedCellStep err a b (cell (b+1))) :
    weightedCost (refinedErrors err) (4*i) (4*a) e (cell i) =
      abelChainCost (refinedErrors err) (4*i) (4*a) e := by
  rw [←refinedCell_aligned err a cell i]
  exact weighted_cost_eq (by omega) _ _ _
    (by rw [refinedCell_aligned,hend])
    (fun b hb ht => refinedCell_step hstep hb ht)

theorem refined_fraction_eq {j i a e : ℕ} {err : ℕ → ℕ} {cell : ℕ → ℕ × ℕ}
    (hi : 4*i ≤ (4*j)/32) (ht : (4*j)/32 < 4*a) (hend : cell a = (0,0))
    (hstep : ∀ b, i ≤ b → b < a → cell b = refinedCellStep err a b (cell (b+1))) :
    windowFractionCost (refinedErrors err) (4*a) e (refinedCell err a cell) (4*j) ((4*j)/32) =
      fractionCost (refinedErrors err) (4*j) ((4*j)/32) (4*a) e :=
  window_fraction_eq ht (by rw [refinedCell_aligned,hend])
    (fun b hb hbt => refinedCell_step hstep (hi.trans hb) hbt)

end
end TwinJacobsthal.Pass157
