import JacobsthalFormal.FastSharpLogV226
import BrunTitchmarsh.PrimeLogPrefixSound47

namespace JacobsthalFormal.Pass18.Weighted
open JacobsthalLean BrunTitchmarsh
open scoped BigOperators

/-- Outward division of a log interval at scale 10^18 into a weighted interval at scale 10^24. -/
def quotient (p lo hi : ℕ) : ℕ × ℕ :=
  let d := p*(p-1)
  (10^6*lo/d,10^6*hi/d+1)

def direct (p : ℕ) : ℕ × ℕ :=
  match sharpLogPosNat p with
  | some v => quotient p v.lo v.hi
  | none => (0,0)

def series (r p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => series r p n + (10^18*r^(n+1))/((n+1)*p^(n+1))

def anchored (a al au p : ℕ) : ℕ × ℕ :=
  let r := p-a
  let b := series r p 10
  quotient p (al+b) (au+b+(2*10^18*r^11/p^11+11))

def total (f : ℕ → ℕ × ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | p::ps =>
    let v := f p
    let s := total f ps
    (v.1+s.1,v.2+s.2)

def Bounded (ps : List ℕ) (l h : ℕ) : Prop :=
  (l:ℝ) ≤ (ps.map primeLogTerm47).sum*10^24 ∧ (ps.map primeLogTerm47).sum*10^24 ≤ (h:ℝ)

theorem join {ps qs : List ℕ} {l h a b : ℕ} (x : Bounded ps l h) (y : Bounded qs a b) :
    Bounded (ps++qs) (l+a) (h+b) := by
  simp only [Bounded,List.map_append,List.sum_append,Nat.cast_add,add_mul]
  exact ⟨add_le_add x.1 y.1,add_le_add x.2 y.2⟩

private theorem floor_iv (a d : ℕ) (hd : 0 < d) :
    ((a/d:ℕ):ℝ) ≤ (a:ℝ)/d ∧ (a:ℝ)/d ≤ ((a/d:ℕ):ℝ)+1 := by
  have hr : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hr).2
    exact_mod_cast Nat.div_mul_le_self a d
  · apply (div_le_iff₀ hr).2
    have h := (Nat.lt_mul_div_succ a hd).le
    rw [Nat.mul_comm d] at h
    exact_mod_cast h

private noncomputable def expansion (x : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, x^(i+1)/((i:ℝ)+1)

private theorem rounded_series {r p : ℕ} (hp : 0 < p) (n : ℕ) :
    (series r p n:ℝ) ≤ expansion ((r:ℝ)/p) n * 10^18 ∧
    expansion ((r:ℝ)/p) n * 10^18 ≤ (series r p n:ℝ)+n := by
  induction n with
  | zero => simp [series,expansion]
  | succ n ih =>
    have hf := floor_iv (10^18*r^(n+1)) ((n+1)*p^(n+1)) (by positivity)
    have he : (((r:ℝ)/p)^(n+1)/((n:ℝ)+1))*10^18 =
        (10^18*(r:ℝ)^(n+1))/(((n:ℝ)+1)*(p:ℝ)^(n+1)) := by
      rw [div_pow]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [show expansion ((r:ℝ)/p) (n+1) = expansion ((r:ℝ)/p) n + ((r:ℝ)/p)^(n+1)/((n:ℝ)+1) by
      simp only [expansion,Finset.sum_range_succ], add_mul, he, series]
    push_cast at hf ⊢
    constructor <;> linarith [ih.1, ih.2, hf.1,hf.2]

private theorem log_local {a p : ℕ} (ha : 1 ≤ a) (hap : a ≤ p) (hpa : p ≤ 2*a) :
    let r := p-a
    (series r p 10 : ℝ) ≤ (Real.log p-Real.log a)*10^18 ∧
    (Real.log p-Real.log a)*10^18 ≤ (series r p 10:ℝ) + (2*10^18*r^11/p^11:ℕ) + 11 := by
  let r := p-a
  let x := (r:ℝ)/p
  have hp : 0 < p := by omega
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hr : (r:ℝ) = (p:ℝ)-a := by simp [r,Nat.cast_sub hap]
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx2 : x ≤ 1/2 := by
    apply (div_le_iff₀ hp').2
    have hp2 : (p:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast hpa
    linarith only [hr,hp2]
  have hx : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hl := hs.summable.sum_le_tsum (Finset.range 10) (fun j _ => by positivity :
    ∀ j ∉ Finset.range 10, 0 ≤ x^(j+1)/((j:ℝ)+1))
  rw [hs.tsum_eq] at hl
  have hu := Real.abs_log_sub_add_sum_range_le hx 10
  rw [abs_of_nonneg hx0] at hu
  have e : 1-x = (a:ℝ)/p := by dsimp [x]; rw [hr]; field_simp
  rw [e,Real.log_div ha'.ne' hp'.ne'] at hl
  have hu' := (abs_le.mp hu).1
  rw [e,Real.log_div ha'.ne' hp'.ne'] at hu'
  have ht : x^11/(1-x) ≤ 2*x^11 := by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [mul_nonneg (show 0 ≤ 1-2*x by linarith) (pow_nonneg hx0 11)]
  rw [e] at ht
  have ht' : (10^18:ℝ)*(2*x^11) ≤ ((2*10^18*r^11/p^11:ℕ):ℝ)+1 := by
    have b := (floor_iv (2*10^18*r^11) (p^11) (by positivity)).2
    push_cast at b
    dsimp [x]
    rw [div_pow]
    convert b using 1
    ring
  have low : expansion x 10 ≤ Real.log p-Real.log a := by unfold expansion; linarith only [hl]
  have high : Real.log p-Real.log a ≤ expansion x 10 + 2*x^11 := by
    unfold expansion
    linarith only [hu',ht]
  have H := rounded_series (r := r) hp 10
  change (series r p 10:ℝ) ≤ expansion x 10 * 10^18 ∧ _ at H
  constructor
  · exact H.1.trans (mul_le_mul_of_nonneg_right low (by norm_num))
  · linarith [mul_le_mul_of_nonneg_right high (show 0 ≤ (10^18:ℝ) by norm_num),H.2,ht']

private theorem quotient_sound {p l h : ℕ} (hp : 2 ≤ p)
    (hl : (l:ℝ) ≤ Real.log p * 10^18) (hu : Real.log p * 10^18 ≤ (h:ℝ)) :
    ((quotient p l h).1:ℝ) ≤ primeLogTerm47 p * 10^24 ∧
    primeLogTerm47 p * 10^24 ≤ ((quotient p l h).2:ℝ) := by
  let d := p*(p-1)
  have hd : 0 < d := Nat.mul_pos (by omega) (by omega)
  have hr : (0:ℝ) < d := by exact_mod_cast hd
  have hc : (d:ℝ) = (p:ℝ)*((p:ℝ)-1) := by simp [d,Nat.cast_sub (show 1 ≤ p by omega)]
  have h1 : 1000000*(l:ℝ) ≤ Real.log p*10^24 := by linarith
  have h2 : Real.log p*10^24 ≤ 1000000*(h:ℝ) := by linarith
  have e1 := (floor_iv (10^6*l) d hd).1
  have e2 := (floor_iv (10^6*h) d hd).2
  rw [primeLogTerm47, ← hc,div_mul_eq_mul_div]
  change ((10^6*l/d:ℕ):ℝ) ≤ _ ∧ _ ≤ ((10^6*h/d+1:ℕ):ℝ)
  push_cast at e1 e2 ⊢
  exact ⟨e1.trans (div_le_div_of_nonneg_right h1 hr.le),(div_le_div_of_nonneg_right h2 hr.le).trans e2⟩

private theorem total_sound (f : ℕ → ℕ × ℕ) (ps : List ℕ)
    (hf : ∀ p ∈ ps, ((f p).1:ℝ) ≤ primeLogTerm47 p * 10^24 ∧ primeLogTerm47 p * 10^24 ≤ ((f p).2:ℝ)) :
    Bounded ps (total f ps).1 (total f ps).2 := by
  induction ps with
  | nil => simp [total,Bounded]
  | cons p ps ih =>
    have hx := hf p List.mem_cons_self
    have hy := ih (fun q h => hf q (List.mem_cons_of_mem _ h))
    simp only [Bounded,total,List.map_cons,List.sum_cons,add_mul,Nat.cast_add]
    exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem checked_anchor {ps : List ℕ} {a al au l h : ℕ} (ha : 2 ≤ a)
    (hc : (sharpLogPosNat a).any (fun v => decide (al ≤ v.lo ∧ v.hi ≤ au)) = true)
    (hm : ps.all (fun p => decide (a ≤ p ∧ p ≤ 2*a)) = true)
    (he : total (anchored a al au) ps = (l,h)) : Bounded ps l h := by
  have hl : Encloses (⟨al,au⟩:NIV) (Real.log a) := by
    cases hv : sharpLogPosNat a with
    | none => simp [hv] at hc
    | some v =>
      have hd : al ≤ v.lo ∧ v.hi ≤ au := by simpa [hv] using hc
      have H := encloses_sharpLogPosNat hv
      exact ⟨le_trans (by exact_mod_cast hd.1) H.1,H.2.trans (by exact_mod_cast hd.2)⟩
  have hs := total_sound (anchored a al au) ps (by
    intro p hp
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp hm p hp)
    have b := log_local (by omega : 1 ≤ a) h₁ h₂
    change (al:ℝ) ≤ Real.log a*1000000000000000000 ∧ Real.log a*1000000000000000000 ≤ (au:ℝ) at hl
    unfold anchored
    apply quotient_sound (ha.trans h₁) <;> push_cast <;> linarith [b.1,b.2,hl.1,hl.2])
  rw [he] at hs
  exact hs

theorem checked_direct {ps : List ℕ} {l h : ℕ}
    (hm : ps.all (fun p => decide (2 ≤ p) && (sharpLogPosNat p).isSome) = true)
    (he : total direct ps = (l,h)) : Bounded ps l h := by
  have hs := total_sound direct ps (by
    intro p hp
    have hj := List.all_eq_true.mp hm p hp
    have h2 : 2 ≤ p := by simp only [Bool.and_eq_true,decide_eq_true_eq] at hj; exact hj.1
    cases hv : sharpLogPosNat p with
    | none => simp [hv] at hj
    | some v =>
      simp only [direct,hv]
      have hx := encloses_sharpLogPosNat hv
      apply quotient_sound h2 <;> norm_num [Encloses, ivScale] at hx <;> linarith [hx.1,hx.2])
  rw [he] at hs
  exact hs
end JacobsthalFormal.Pass18.Weighted
