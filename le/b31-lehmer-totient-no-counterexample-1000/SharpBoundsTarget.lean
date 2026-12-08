import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity


namespace SharpBounds

/-- Verified Lehmer totient prefix `[2, C]`: every `n ∈ [2, C]` with `φ(n) ∣ (n - 1)` is prime. -/
def target_pred (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ C → Nat.totient n ∣ (n - 1) → Nat.Prime n

end SharpBounds

namespace SharpBounds
private theorem no_pair {n : ℕ} (hn : 2≤n) (hd : n.totient ∣ n-1)
    {p q : ℕ} (hp : p∈n.primeFactors) (hq : q∈n.primeFactors) : ¬ p ∣ q-1 := by
  intro h
  have qp := Nat.prime_of_mem_primeFactors hq
  have t := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  rw [Nat.totient_prime qp] at t
  have u := (h.trans t).trans hd
  have v := Nat.dvd_of_mem_primeFactors hp
  have w := Nat.dvd_sub v u
  rw [show n-(n-1)=1 by omega] at w
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one w
private noncomputable def ratio (p : ℕ) : ℝ := (p:ℝ)/((p:ℝ)-1)
private theorem ratio_nonneg (p:ℕ) : 0 ≤ ratio p := by
  cases p with
  | zero => simp [ratio]
  | succ p => simp [ratio]; positivity
private theorem ratio_anti {p q:ℕ} (hp : 2≤p) (hpq : p≤q) : ratio q ≤ ratio p := by
  have h : (2:ℝ)≤p := by exact_mod_cast hp
  have g : (p:ℝ)≤q := by exact_mod_cast hpq
  apply (div_le_div_iff₀ (by linarith : (0:ℝ)<q-1) (by linarith : (0:ℝ)<p-1)).mpr
  linarith
private theorem ratio_compare (S B : Finset ℕ) (m:ℕ) (hm:2≤m) (hc:S.card≤B.card)
    (hS:∀ p ∈ S, p ∉ B → m≤p) (hB:∀ p ∈ B, 2≤p ∧ p≤m) :
    S.prod ratio ≤ B.prod ratio := by
  have hm' : (2:ℝ)≤m := by exact_mod_cast hm
  have h1 : 1≤ratio m := (le_div_iff₀ (by linarith : 0<(m:ℝ)-1)).mpr (by linarith)
  have hd : (S \ B).prod ratio ≤ (B \ S).prod ratio := calc
    _ ≤ ∏ _p ∈ S \ B, ratio m := Finset.prod_le_prod₀ (fun p _ => ratio_nonneg p) (fun p h => ratio_anti hm (hS p (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2))
    _ ≤ ∏ _p ∈ B \ S, ratio m := by simp only [Finset.prod_const];exact pow_le_pow_right₀ h1 (Finset.card_sdiff_le_card_sdiff_iff.mpr hc)
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => ratio_nonneg m) (fun p h => ratio_anti (hB p (Finset.mem_sdiff.mp h).1).1 (hB p (Finset.mem_sdiff.mp h).1).2)
  calc
    _ = (S ∩ B).prod ratio * (S \ B).prod ratio := (S.prod_inter_mul_prod_sdiff B ratio).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Finset.prod_nonneg fun p _ => ratio_nonneg p)
    _ = _ := by rw [Finset.inter_comm];exact B.prod_inter_mul_prod_sdiff S ratio
private theorem coprime_predecessor {n p : ℕ} (hn : 2≤n) (hp : p∈n.primeFactors)
    (hd : n.totient ∣ n-1) : ¬ p ∣ n.totient := by
  intro h
  have w := Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hp) (h.trans hd)
  rw [show n-(n-1)=1 by omega] at w
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one w

private theorem squarefree_lehmer {n:ℕ} (hn: 2≤n) (hd:n.totient ∣ n-1) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hh
  have dvdn : p ∣ n := (dvd_mul_right p p).trans hh
  have mem := Nat.mem_primeFactors.mpr ⟨hp,dvdn,by omega⟩
  apply coprime_predecessor hn mem hd
  have t := Nat.totient_dvd_of_dvd hh
  rw [←pow_two,show 2=1+1 by decide,Nat.totient_prime_pow_succ hp,pow_one] at t
  exact (dvd_mul_right p (p-1)).trans t

private theorem ratio_identity {n:ℕ} (hn:0<n) :
    (n.totient:ℝ)*n.primeFactors.prod ratio = n := by
  have he := Nat.totient_mul_prod_primeFactors n
  have cast_pred (p:ℕ) (hp:p∈n.primeFactors) : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := Nat.cast_sub (Nat.pos_of_mem_primeFactors hp)
  have he' : (n.totient:ℝ)*(∏ p∈n.primeFactors,(p:ℝ)) = (n:ℝ)*(∏ p∈n.primeFactors,((p-1:ℕ):ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_prod] using congrArg (fun k:ℕ => (k:ℝ)) he
  rw [Finset.prod_congr rfl cast_pred] at he'
  have pos : 0 < ∏ p∈n.primeFactors, ((p:ℝ)-1) := Finset.prod_pos fun p hp => by
    have t : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  change _ * (∏ p∈n.primeFactors, (p:ℝ)/((p:ℝ)-1)) = _
  rw [Finset.prod_div_distrib,←mul_div_assoc]
  apply (div_eq_iff pos.ne').mpr
  exact he'

private theorem lehmer_index {n:ℕ} (hn:4≤n) (np:¬n.Prime) (hd:n.totient ∣ n-1) :
    ∃ k:ℕ, 2≤k ∧ n-1=n.totient*k := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,?_,hk⟩
  by_contra! h
  interval_cases k <;> simp at hk
  · omega
  · exact np ((Nat.totient_eq_iff_prime (by omega)).mp hk.symm)

private theorem three_index {n k : ℕ} (hn:4≤n) (hd:n.totient ∣ n-1) (h3:3∈n.primeFactors)
    (hk:2≤k) (he:n-1=n.totient*k) : 3≤k := by
  have hsf := squarefree_lehmer (by omega) hd
  have prod := Nat.prod_primeFactors_of_squarefree hsf
  have phi := Nat.totient_eq_div_primeFactors_mul n
  rw [prod,Nat.div_self (by omega),one_mul] at phi
  have hm : (∏ p∈n.primeFactors, (p-1)) ≡ 3-1 [MOD 3] := by
    apply Nat.prod_modEq_single (a:=3) (by simp [h3])
    intro p hp ne
    have pp := Nat.prime_of_mem_primeFactors hp
    have nd : ¬ 3 ∣ p := fun h => ne (((Nat.dvd_prime pp).mp h).resolve_left (by decide)).symm
    have nb := no_pair (by omega) hd h3 hp
    have p2 := pp.two_le
    change (p-1)%3=1%3
    omega
  rw [← phi] at hm
  change n.totient % 3 = (3-1)%3 at hm
  have d3 := Nat.dvd_of_mem_primeFactors h3
  by_contra! h
  have ek : k=2 := by omega
  rw [ek] at he
  omega

private theorem many_factors {n:ℕ} (hn:4≤n) (np:¬n.Prime) (hd:n.totient ∣ n-1) : 11≤n.primeFactors.card := by
  by_contra! few
  have hc : n.primeFactors.card≤10 := by omega
  have h2 : 2∉n.primeFactors := fun h => coprime_predecessor (by omega) h hd (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
  obtain ⟨k,hk,he⟩ := lehmer_index hn np hd
  have ident := ratio_identity (show 0<n by omega)
  have hpos : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0<n by omega)
  have eqn : (n:ℝ) = (n.totient:ℝ)*k + 1 := by exact_mod_cast (show n=n.totient*k+1 by omega)
  by_cases h3 : 3∈n.primeFactors
  ·
    let B : Finset ℕ := {3,5,11,17,23,29,41,47,53,59}
    have test : ∀ i : Fin 59, i.val.Prime → (i.val≠2 ∧ ¬ 3 ∣ i.val-1) → i.val∈B := by decide +kernel
    have hbd := ratio_compare n.primeFactors B 59 (by decide) (by exact hc.trans (by decide)) (by
      intro p hp out; by_contra! lt
      exact out (test ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),no_pair (by omega) hd h3 hp⟩)) (by decide)
    have bound : n.primeFactors.prod ratio < 3 := hbd.trans_lt (by norm_num [B,ratio,Finset.prod_insert])
    have hk3 := three_index hn hd h3 hk he
    have kk : (3:ℝ) ≤ k := by exact_mod_cast hk3
    nlinarith only [bound,ident,eqn,mul_le_mul_of_nonneg_left kk hpos.le,mul_lt_mul_of_pos_left bound hpos]
  ·
    by_cases h5 : 5∈n.primeFactors
    ·
      by_cases h7 : 7∈n.primeFactors
      ·
        by_cases h13 : 13∈n.primeFactors
        ·
          by_cases h23 : 23∈n.primeFactors
          ·
            let B : Finset ℕ := {5,7,13,17,19,23,37,59,67,73}
            have test : ∀ i : Fin 73, i.val.Prime → (i.val≠3 ∧ i.val≠2 ∧ ¬ 5 ∣ i.val-1 ∧ ¬ 7 ∣ i.val-1 ∧ ¬ 13 ∣ i.val-1 ∧ ¬ 23 ∣ i.val-1) → i.val∈B := by decide +kernel
            have hbd := ratio_compare n.primeFactors B 73 (by decide) (by exact hc.trans (by decide)) (by
              intro p hp out; by_contra! lt
              exact out (test ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h3 (e ▸ hp)),(fun e => h2 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h13 hp,no_pair (by omega) hd h23 hp⟩)) (by decide)
            have bound : n.primeFactors.prod ratio < 2 := hbd.trans_lt (by norm_num [B,ratio,Finset.prod_insert])
            have kk : (2:ℝ) ≤ k := by exact_mod_cast hk
            nlinarith only [bound,ident,eqn,mul_le_mul_of_nonneg_left kk hpos.le,mul_lt_mul_of_pos_left bound hpos]
          ·
            let B : Finset ℕ := {5,7,13,17,19,37,47,59,67,73}
            have test : ∀ i : Fin 73, i.val.Prime → (i.val≠3 ∧ i.val≠23 ∧ i.val≠2 ∧ ¬ 5 ∣ i.val-1 ∧ ¬ 7 ∣ i.val-1 ∧ ¬ 13 ∣ i.val-1) → i.val∈B := by decide +kernel
            have hbd := ratio_compare n.primeFactors B 73 (by decide) (by exact hc.trans (by decide)) (by
              intro p hp out; by_contra! lt
              exact out (test ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h3 (e ▸ hp)),(fun e => h23 (e ▸ hp)),(fun e => h2 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h13 hp⟩)) (by decide)
            have bound : n.primeFactors.prod ratio < 2 := hbd.trans_lt (by norm_num [B,ratio,Finset.prod_insert])
            have kk : (2:ℝ) ≤ k := by exact_mod_cast hk
            nlinarith only [bound,ident,eqn,mul_le_mul_of_nonneg_left kk hpos.le,mul_lt_mul_of_pos_left bound hpos]
        ·
          let B : Finset ℕ := {5,7,17,19,23,37,47,53,59,67}
          have test : ∀ i : Fin 67, i.val.Prime → (i.val≠3 ∧ i.val≠13 ∧ i.val≠2 ∧ ¬ 5 ∣ i.val-1 ∧ ¬ 7 ∣ i.val-1) → i.val∈B := by decide +kernel
          have hbd := ratio_compare n.primeFactors B 67 (by decide) (by exact hc.trans (by decide)) (by
            intro p hp out; by_contra! lt
            exact out (test ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h3 (e ▸ hp)),(fun e => h13 (e ▸ hp)),(fun e => h2 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp⟩)) (by decide)
          have bound : n.primeFactors.prod ratio < 2 := hbd.trans_lt (by norm_num [B,ratio,Finset.prod_insert])
          have kk : (2:ℝ) ≤ k := by exact_mod_cast hk
          nlinarith only [bound,ident,eqn,mul_le_mul_of_nonneg_left kk hpos.le,mul_lt_mul_of_pos_left bound hpos]
      ·
        let B : Finset ℕ := {5,13,17,19,23,29,37,43,47,53}
        have test : ∀ i : Fin 53, i.val.Prime → (i.val≠3 ∧ i.val≠7 ∧ i.val≠2 ∧ ¬ 5 ∣ i.val-1) → i.val∈B := by decide +kernel
        have hbd := ratio_compare n.primeFactors B 53 (by decide) (by exact hc.trans (by decide)) (by
          intro p hp out; by_contra! lt
          exact out (test ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h3 (e ▸ hp)),(fun e => h7 (e ▸ hp)),(fun e => h2 (e ▸ hp)),no_pair (by omega) hd h5 hp⟩)) (by decide)
        have bound : n.primeFactors.prod ratio < 2 := hbd.trans_lt (by norm_num [B,ratio,Finset.prod_insert])
        have kk : (2:ℝ) ≤ k := by exact_mod_cast hk
        nlinarith only [bound,ident,eqn,mul_le_mul_of_nonneg_left kk hpos.le,mul_lt_mul_of_pos_left bound hpos]
    ·
      let B : Finset ℕ := {7,11,13,17,19,23,29,31,37,41}
      have test : ∀ i : Fin 41, i.val.Prime → (i.val≠3 ∧ i.val≠5 ∧ i.val≠2) → i.val∈B := by decide +kernel
      have hbd := ratio_compare n.primeFactors B 41 (by decide) (by exact hc.trans (by decide)) (by
        intro p hp out; by_contra! lt
        exact out (test ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h3 (e ▸ hp)),(fun e => h5 (e ▸ hp)),(fun e => h2 (e ▸ hp))⟩)) (by decide)
      have bound : n.primeFactors.prod ratio < 2 := hbd.trans_lt (by norm_num [B,ratio,Finset.prod_insert])
      have kk : (2:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [bound,ident,eqn,mul_le_mul_of_nonneg_left kk hpos.le,mul_lt_mul_of_pos_left bound hpos]
private theorem four_le {n:ℕ} (hn:2≤n) (np:¬ n.Prime) : 4≤n := by
  by_contra! h
  rcases (show n=2 ∨ n=3 by omega) with rfl|rfl
  · exact np Nat.prime_two
  · exact np Nat.prime_three
private def predProd (s : List ℕ) : ℕ := (s.map (fun q => q-1)).prod

private theorem loss (s : List ℕ) (p : ℕ) (hp : ∀ q ∈ s, p ≤ q ∧ 1 ≤ q) :
    p*s.prod ≤ p*predProd s + s.length*s.prod := by
  induction s with
  | nil => simp [predProd]
  | cons a s ih =>
    obtain ⟨hp',ha⟩ := hp a (by simp)
    have h := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have t := Nat.mul_le_mul_left (a-1) h
    have hpF := Nat.mul_le_mul_right s.prod hp'
    have ha' : (a-1)+1=a := by omega
    have e := congrArg (fun z => z * (p*s.prod)) ha'
    change p*(a*s.prod) ≤ p*((a-1)*predProd s)+(s.length+1)*(a*s.prod)
    nlinarith only [t,hpF,e,show 0≤s.length*s.prod by omega,
      Nat.mul_le_mul_right (s.length*s.prod) (Nat.sub_le a 1)]
private theorem prod_pos_pred (s : List ℕ) (hp : ∀ q ∈ s, 2≤q) :
    0 < predProd s ∧ predProd s ≤ s.prod := by
  induction s with
  | nil => decide
  | cons a s ih =>
    have ha := hp a (by simp)
    obtain ⟨hh,hle⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    exact ⟨Nat.mul_pos (show 0<a-1 by omega) hh, Nat.mul_le_mul (Nat.sub_le _ _) hle⟩

private theorem below {p P B : ℕ} {s : List ℕ} (h2 : 2≤B) (hp : 2≤p)
    (hs : ∀ q ∈ s, 2≤q) (he : P*(p*s.prod)=B*((p-1)*predProd s)+1) : P<B := by
  obtain ⟨pos,hle⟩ := prod_pos_pred s hs
  have hh := Nat.mul_le_mul_left p hle
  have hpd := congrArg (fun z => z*predProd s) (show p-1+1=p by omega)
  have lt : (p-1)*predProd s < p*s.prod := by nlinarith only [hh,hpd,pos]
  by_contra! hb
  have t := Nat.mul_le_mul hb (show (p-1)*predProd s+1 ≤ p*s.prod by omega)
  nlinarith
private theorem next_bd {p P B : ℕ} {s : List ℕ} (gap : P<B) (hp : 2≤p)
    (hs : ∀ q ∈ s, p < q) (he : P*(p*s.prod)=B*((p-1)*predProd s)+1) :
    p ≤ (s.length+1)*B/(B-P) := by
  have t := loss (p::s) p (by intro q h; rcases List.mem_cons.mp h with rfl|h; exact ⟨le_rfl,by omega⟩; have := hs q h; omega)
  change p*(p*s.prod) ≤ p*((p-1)*predProd s)+(s.length+1)*(p*s.prod) at t
  have tt := Nat.mul_le_mul_left B t
  have eq := congrArg (p*·) he
  have d := congrArg (fun z => z*(p*(p*s.prod))) (show B-P+P=B by omega)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  by_contra! hh
  have hpos := prod_pos_pred s (by intro q h; have := hs q h;omega)
  have hmul := Nat.mul_le_mul_right (p*s.prod) hh.le
  nlinarith only [tt,eq,d,hmul,hp]

private def cleared : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, P, B => decide (P ≠ B+1)
  | 1, lo, P, B => decide (¬ (B-P) ∣ (B-1) ∨ (B-1)/(B-P) ≤ lo)
  | r+2, lo, P, B =>
    (List.range' (lo+1) ((r+2)*B/(B-P)-lo)).all (fun p =>
      if P*p < B*(p-1) ∧ P.Coprime (p-1) ∧ p.Coprime B ∧ Nat.Prime p then
        cleared (r+1) p (P*p) (B*(p-1)) else true)

private theorem survives (s : List ℕ) (lo P B : ℕ) (hb : 2≤B)
    (sorted : s.Pairwise (· < ·)) (low : ∀ p ∈ s, lo<p)
    (pr : ∀ p ∈ s, Nat.Prime p) (he : P*s.prod=B*predProd s+1) :
    cleared s.length lo P B = false := by
  induction s generalizing lo P B with
  | nil => simpa [cleared,predProd] using he
  | cons p s ih =>
    have pp := pr p (by simp)
    have h2 := pp.two_le
    have hl := low p (by simp)
    have spr : ∀ q∈s, Nat.Prime q := fun q h => pr q (List.mem_cons_of_mem _ h)
    have ord := List.pairwise_cons.mp sorted
    change P*(p*s.prod)=B*((p-1)*predProd s)+1 at he
    have hg := below hb h2 (fun q h => (spr q h).two_le) he
    have hge := next_bd hg h2 ord.1 he
    cases s with
    | nil =>
      simp only [predProd,List.map_nil,List.prod_nil,mul_one] at he
      have d := congrArg (fun z => z*p) (show B-P+P=B by omega)
      have e := congrArg (B*·) (show p-1+1=p by omega)
      have xx : B-1=(B-P)*p := by
        apply Nat.sub_eq_of_eq_add
        nlinarith only [he,d,e]
      simp [cleared,xx,show 0<B-P by omega,hl.not_ge]
    | cons q t =>
      have he' : P*p*(q*t.prod) = B*(p-1)*((q-1)*predProd t)+1 := by simpa [predProd,mul_assoc] using he
      have hb' : 2≤B*(p-1) := le_trans hb (Nat.le_mul_of_pos_right _ (by omega))
      have good := below hb' (spr q (by simp)).two_le (fun a h => (spr a (List.mem_cons_of_mem _ h)).two_le) he'
      have cp : (P*(p*(q*t.prod))).Coprime (B*((p-1)*predProd (q::t))) := by
        change (P*(p*(q::t).prod)).Coprime _
        rw [he]; simp
      have c1 : P.Coprime (p-1) := Nat.Coprime.of_dvd (dvd_mul_right ..) (dvd_mul_of_dvd_right (dvd_mul_right ..) _) cp
      have c2 : p.Coprime B := Nat.Coprime.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right ..) _) (dvd_mul_right ..) cp
      have next := ih p (P*p) (B*(p-1)) hb' ord.2 ord.1 spr he'
      change ((List.range' (lo+1) ((t.length+2)*B/(B-P)-lo)).all _) = false
      apply List.all_eq_false.mpr
      refine ⟨p,?_,?_⟩
      · have hh : p ≤ (t.length+2)*B/(B-P) := hge
        simp only [List.mem_range'_1]; omega
      · have cond : P*p < B*(p-1) ∧ P.Coprime (p-1) ∧ p.Coprime B ∧ Nat.Prime p := ⟨good,c1,c2,pp⟩
        simp [cond,show cleared (t.length+1) p (P*p) (B*(p-1))=false from next]

private theorem reduced_case {n:ℕ} (hn:4≤n) (np:¬n.Prime) (hd:n.totient ∣ n-1)
    (hc:n.primeFactors.card ≤ 14) : 3 ∉ n.primeFactors ∧ n=2*n.totient+1 := by
  have h2 : 2∉n.primeFactors := fun h => coprime_predecessor (by omega) h hd (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
  obtain ⟨k,hk,he⟩ := lehmer_index hn np hd
  have ident := ratio_identity (show 0<n by omega)
  have pos : 0<(n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0<n by omega)
  have eqn : (n:ℝ)=(n.totient:ℝ)*k+1 := by exact_mod_cast (show n=n.totient*k+1 by omega)
  have ki (hb : n.primeFactors.prod ratio < 3) : k < 3 := by
    by_contra! h
    have h' : (3:ℝ)≤k := by exact_mod_cast h
    nlinarith only [ident,eqn,mul_lt_mul_of_pos_left hb pos,mul_le_mul_of_nonneg_left h' pos.le]
  by_cases h3 : 3∈n.primeFactors
  ·
    let A : Finset ℕ := {3,5,11,17,23,29,41,47,53,59,71,83,89,101}
    have cert : ∀ i : Fin 101, i.val.Prime → (i.val≠2 ∧ ¬ 3 ∣ i.val-1) → i.val∈A := by decide +kernel
    have hbd := ratio_compare n.primeFactors A 101 (by decide) (by rw [show A.card=14 by decide]; omega) (by
      intro p hp out; by_contra! lt
      exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),no_pair (by omega) hd h3 hp⟩)) (by decide)
    have bound : n.primeFactors.prod ratio < 3 := hbd.trans_lt (by norm_num [A,ratio,Finset.prod_insert])
    have := three_index hn hd h3 hk he
    have := ki bound
    omega
  ·
    let A : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47,53}
    have cert : ∀ i : Fin 53, i.val.Prime → (i.val≠2 ∧ i.val≠3) → i.val∈A := by decide +kernel
    have hbd := ratio_compare n.primeFactors A 53 (by decide) (by rw [show A.card=14 by decide]; omega) (by
      intro p hp out; by_contra! lt
      exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),fun e => h3 (e ▸ hp)⟩)) (by decide)
    have bound : n.primeFactors.prod ratio < 3 := hbd.trans_lt (by norm_num [A,ratio,Finset.prod_insert])
    have := ki bound
    have h : k=2 := by omega
    rw [h] at he
    exact ⟨h3,by omega⟩
private theorem root_fails {n : ℕ} (hn : 4≤n) (np : ¬n.Prime) (hd : n.totient ∣ n-1)
    (hc:n.primeFactors.card ≤ 14) : cleared n.primeFactors.card 3 1 2 = false := by
  obtain ⟨h3,eqn⟩ := reduced_case hn np hd hc
  let s := n.primeFactors.sort
  have perm : s.Perm n.primeFactors.toList := n.primeFactors.sort_perm_toList (· ≤ ·)
  have len : s.length = n.primeFactors.card := by simp [s]
  have mem {q:ℕ} : q∈s ↔ q∈n.primeFactors := by simp [s]
  have pr : ∀ q∈s, Nat.Prime q := fun q h => Nat.prime_of_mem_primeFactors (mem.mp h)
  have h2 : 2∉n.primeFactors := fun h => coprime_predecessor (by omega) h hd (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
  have hlow : ∀ p ∈ s, 3 < p := by
    intro p hp
    have hp2 := (pr p hp).two_le
    have ne2 : p≠2 := fun e => h2 (e ▸ mem.mp hp)
    have ne3 : p≠3 := fun e => h3 (e ▸ mem.mp hp)
    omega
  have prod : s.prod=n := perm.prod_eq.trans (Finset.prod_toList n.primeFactors |>.trans (Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)))
  have phi := Nat.totient_eq_div_primeFactors_mul n
  rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd),Nat.div_self (by omega),one_mul] at phi
  have pp : predProd s=n.totient := ((perm.map (fun p => p-1)).prod_eq.trans (n.primeFactors.prod_map_toList _)).trans phi.symm
  rw [←len]
  apply survives s 3 1 2 (by decide) n.primeFactors.sortedLT_sort.pairwise hlow pr
  simpa only [one_mul,prod,pp] using eqn

private def gate (r p P B : ℕ) : Prop :=
  P*p < B*(p-1) ∧ P.Coprime (p-1) ∧ p.Coprime B ∧ Nat.Prime p
private instance (r p P B : ℕ) : Decidable (gate r p P B) := by unfold gate; infer_instance
private theorem split_clear (r lo P B : ℕ) (hits : List ℕ)
    (outside : (List.range' (lo+1) ((r+2)*B/(B-P)-lo)).all (fun p => !decide (gate r p P B) || hits.contains p) = true)
    (inside : ∀ p ∈ hits, cleared (r+1) p (P*p) (B*(p-1)) = true) :
    cleared (r+2) lo P B = true := by
  apply List.all_eq_true.mpr
  intro p h
  by_cases hg : gate r p P B
  · have hp := List.all_eq_true.mp outside p h
    have hit : p ∈ hits := by simpa [hg] using hp
    change (if gate r p P B then _ else _) = true
    rw [if_pos hg]
    exact inside p hit
  · change (if gate r p P B then _ else _) = true
    rw [if_neg hg]
private theorem cons_results {p : ℕ} {ps : List ℕ} {F : ℕ → Prop} (h : F p)
    (t : ∀ q ∈ ps, F q) : ∀ q ∈ p::ps, F q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hs
  · exact h
  · exact t q hs

private theorem nil_results {F:ℕ→Prop} : ∀ q∈([]:List ℕ), F q := by simp
private def twoRange (P B l h : ℕ) : Prop :=
  ∀ p, l < p → p ≤ h → P*p < B*(p-1) → p.Prime → cleared 1 p (P*p) (B*(p-1)) = true
private theorem two_split {P B l m h : ℕ} (a : twoRange P B l m) (b : twoRange P B m h) :
    twoRange P B l h := by
  intro p hl hh hp
  by_cases t : p≤m
  · exact a p hl t hp
  · exact b p (by omega) hh hp
private theorem two_test (P B l k : ℕ)
    (cert : ∀ i : Fin k, let p := l+i.val+1; P*p < B*(p-1) → cleared 1 p (P*p) (B*(p-1)) = true) :
    twoRange P B l (l+k) := by
  intro p hl hh hp _
  let i : Fin k := ⟨p-l-1,by omega⟩
  have h := cert i
  have e : l+i.val+1=p := by dsimp [i]; omega
  dsimp only at h
  rw [e] at h
  exact h hp
private theorem two_empty (P B l h : ℕ) (bd : P < B) (hhi : h*(B-P) ≤ B) : twoRange P B l h := by
  intro p hl hh hp _
  have t := Nat.mul_le_mul_right (B-P) hh
  have e := congrArg (p*·) (show B-P+P=B by omega)
  have f := congrArg (B*·) (show p-1+1=p by omega)
  nlinarith
private theorem end_clear (P B lo hi : ℕ) (hb : hi = 2*B/(B-P)) (a : twoRange P B lo hi) :
    cleared 2 lo P B = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have h : p∈List.range' (lo+1) (2*B/(B-P)-lo) := hp
  rw [List.mem_range'_1,←hb] at h
  by_cases good : P*p < B*(p-1) ∧ P.Coprime (p-1) ∧ p.Coprime B ∧ Nat.Prime p
  · rw [if_pos good]
    exact a p (by omega) (by omega) good.1 good.2.2.2
  · exact if_neg good

private def residues : List ℕ := [1,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,121,127,131,137,139,143,149,151,157,163,167,169,173,179,181,187,191,193,197,199,209]
private theorem wheel {p : ℕ} (hp : p.Prime) (hh : 7 < p) : p%210 ∈ residues := by
  have nd (q:ℕ) (h : 2≤q) (lt : q<p) : ¬q ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with e|e <;> omega
  have a := nd 2 (by decide) (by omega)
  have b := nd 3 (by decide) (by omega)
  have c := nd 5 (by decide) (by omega)
  have d := nd 7 (by decide) (by omega)
  have ok : ∀ i : Fin 210, i.val%2≠0 → i.val%3≠0 → i.val%5≠0 → i.val%7≠0 → i.val∈residues := by decide +kernel
  exact ok ⟨p%210,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
private def trial (a b p : ℕ) : Bool :=
  let den := a*p-b
  let num := b*(p-1)-1
  num%den != 0 || decide (num/den ≤ p)
private theorem wheel_test (P B l h g k A : ℕ) (hl : 7≤l) (ha : A=B-P) (hab : P<B)
    (bounds : g=l/210 ∧ h/210<g+k)
    (cert : ∀ j:Fin k, residues.all (fun t => let p:=210*(g+j.val)+t; decide (p≤l ∨ h<p) || trial A B p) = true) :
    twoRange P B l h := by
  intro p pl ph hp prime
  have w := wheel prime (by omega)
  let j : Fin k := ⟨p/210-g,by omega⟩
  have hit := List.all_eq_true.mp (cert j) (p%210) w
  have eq : 210*(g+j.val)+p%210=p := by dsimp [j]; omega
  dsimp only at hit
  rw [eq] at hit
  have hf : ¬ (p≤l ∨ h<p) := by omega
  simp only [decide_eq_false hf,Bool.false_or] at hit
  have e := congrArg (p*·) (show B-P+P=B by omega)
  have f := congrArg (B*·) (show p-1+1=p by omega)
  have gap : B*(p-1)-P*p=A*p-B := by
    rw [ha]
    apply Nat.sub_eq_of_eq_add
    have t : B ≤ (B-P)*p := by nlinarith only [e,f,hp]
    have sub := Nat.sub_add_cancel t
    nlinarith only [e,f,sub]
  change decide (¬ (B*(p-1)-P*p) ∣ (B*(p-1)-1) ∨ (B*(p-1)-1)/(B*(p-1)-P*p) ≤ p) = true
  rw [gap,decide_eq_true_eq]
  simpa [trial,Nat.dvd_iff_mod_eq_zero] using hit


private theorem fc6 : cleared 5 23 3380195 3649536 = true := by decide +kernel

private theorem fc7 : cleared 5 37 5437705 5971968 = true := by decide +kernel

private theorem fc8 : cleared 5 47 6907355 7630848 = true := by decide +kernel

private theorem fc5 : cleared 6 19 146965 165888 = true := split_clear 4 19 146965 165888 [23, 37, 47] (by decide +kernel) (cons_results fc6 (cons_results fc7 (cons_results fc8 nil_results)))

private theorem fc9 : cleared 6 23 177905 202752 = true := by decide +kernel

private theorem fc10 : cleared 6 37 286195 331776 = true := by decide +kernel

private theorem fc4 : cleared 7 17 7735 9216 = true := split_clear 5 17 7735 9216 [19, 23, 37] (by decide +kernel) (cons_results fc5 (cons_results fc9 (cons_results fc10 nil_results)))

private theorem fc11 : cleared 7 19 8645 10368 = true := by decide +kernel

private theorem fc12 : cleared 7 23 10465 12672 = true := by decide +kernel

private theorem fc13 : cleared 7 37 16835 20736 = true := by decide +kernel

private theorem fc3 : cleared 8 13 455 576 = true := split_clear 6 13 455 576 [17, 19, 23, 37] (by decide +kernel) (cons_results fc4 (cons_results fc11 (cons_results fc12 (cons_results fc13 nil_results))))

private theorem fc14 : cleared 8 17 595 768 = true := by decide +kernel

private theorem fc15 : cleared 8 19 665 864 = true := by decide +kernel

private theorem fc16 : cleared 8 23 805 1056 = true := by decide +kernel

private theorem fc2 : cleared 9 7 35 48 = true := split_clear 7 7 35 48 [13, 17, 19, 23] (by decide +kernel) (cons_results fc3 (cons_results fc14 (cons_results fc15 (cons_results fc16 nil_results))))

private theorem fc17 : cleared 9 13 65 96 = true := by decide +kernel

private theorem fc18 : cleared 9 17 85 128 = true := by decide +kernel

private theorem fc19 : cleared 9 19 95 144 = true := by decide +kernel

private theorem fc20 : cleared 9 23 115 176 = true := by decide +kernel

private theorem fc1 : cleared 10 5 5 8 = true := split_clear 8 5 5 8 [7, 13, 17, 19, 23] (by decide +kernel) (cons_results fc2 (cons_results fc17 (cons_results fc18 (cons_results fc19 (cons_results fc20 nil_results)))))

private theorem fc21 : cleared 10 7 7 12 = true := by decide +kernel

private theorem fc22 : cleared 10 11 11 20 = true := by decide +kernel

private theorem fc23 : cleared 10 13 13 24 = true := by decide +kernel

private theorem fc24 : cleared 10 17 17 32 = true := by decide +kernel

private theorem fc25 : cleared 10 19 19 36 = true := by decide +kernel

private theorem clear11 : cleared 11 3 1 2 = true := split_clear 9 3 1 2 [5, 7, 11, 13, 17, 19] (by decide +kernel) (cons_results fc1 (cons_results fc21 (cons_results fc22 (cons_results fc23 (cons_results fc24 (cons_results fc25 nil_results))))))

private theorem fc36 : twoRange 36090521165335 36211338510336 73 299 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc37 : twoRange 36090521165335 36211338510336 299 599 := wheel_test _ _ 299 599 1 2 120817345001 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc35 : cleared 2 73 36090521165335 36211338510336 = true := end_clear _ _ _ 599 (by decide) (two_split fc36 fc37)

private theorem fc39 : twoRange 41034428174285 41240691081216 83 199 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc40 : twoRange 41034428174285 41240691081216 199 399 := wheel_test _ _ 199 399 0 2 206262906931 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc38 : cleared 2 83 41034428174285 41240691081216 = true := end_clear _ _ _ 399 (by decide) (two_split fc39 fc40)

private theorem fc42 : twoRange 44000772379655 44258302623744 89 171 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc43 : twoRange 44000772379655 44258302623744 171 343 := wheel_test _ _ 171 343 0 2 257530244089 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc41 : cleared 2 89 44000772379655 44258302623744 = true := end_clear _ _ _ 343 (by decide) (two_split fc42 fc43)

private theorem fc45 : twoRange 47955897986815 48281784680448 97 148 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc46 : twoRange 47955897986815 48281784680448 148 296 := wheel_test _ _ 148 296 0 2 325886693633 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc44 : cleared 2 97 47955897986815 48281784680448 = true := end_clear _ _ _ 296 (by decide) (two_split fc45 fc46)

private theorem fc48 : twoRange 52899804995765 53311137251328 107 129 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc49 : twoRange 52899804995765 53311137251328 129 259 := two_test _ _ 129 130 (by decide +kernel)

private theorem fc47 : cleared 2 107 52899804995765 53311137251328 = true := end_clear _ _ _ 259 (by decide) (two_split fc48 fc49)

private theorem fc51 : twoRange 53888586397555 54317007765504 109 126 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc52 : twoRange 53888586397555 54317007765504 126 253 := two_test _ _ 126 127 (by decide +kernel)

private theorem fc50 : cleared 2 109 53888586397555 54317007765504 = true := end_clear _ _ _ 253 (by decide) (two_split fc51 fc52)

private theorem fc54 : twoRange 80585684245885 81475511648256 163 183 := two_test _ _ 163 20 (by decide +kernel)

private theorem fc53 : cleared 2 163 80585684245885 81475511648256 = true := end_clear _ _ _ 183 (by decide) fc54

private theorem fc56 : twoRange 82563247049465 83487252676608 167 180 := two_test _ _ 167 13 (by decide +kernel)

private theorem fc55 : cleared 2 167 82563247049465 83487252676608 = true := end_clear _ _ _ 180 (by decide) fc56

private theorem fc57 : cleared 2 173 85529591254835 86504864219136 = true := by decide +kernel

private theorem fc34 : cleared 3 67 494390700895 502935257088 = true := split_clear 1 67 494390700895 502935257088 [73, 83, 89, 97, 107, 109, 163, 167, 173] (by decide +kernel) (cons_results fc35 (cons_results fc38 (cons_results fc41 (cons_results fc44 (cons_results fc47 (cons_results fc50 (cons_results fc53 (cons_results fc55 (cons_results fc57 nil_results)))))))))

private theorem fc60 : twoRange 44709153085415 44989844815872 83 160 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc61 : twoRange 44709153085415 44989844815872 160 320 := wheel_test _ _ 160 320 0 2 280691730457 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc59 : cleared 2 83 44709153085415 44989844815872 = true := end_clear _ _ _ 320 (by decide) (two_split fc60 fc61)

private theorem fc63 : twoRange 47941140055445 48281784680448 89 141 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc64 : twoRange 47941140055445 48281784680448 141 283 := wheel_test _ _ 141 283 0 2 340644625003 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc62 : cleared 2 89 47941140055445 48281784680448 = true := end_clear _ _ _ 283 (by decide) (two_split fc63 fc64)

private theorem fc66 : twoRange 52250456015485 52671037833216 97 125 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc67 : twoRange 52250456015485 52671037833216 125 250 := two_test _ _ 125 125 (by decide +kernel)

private theorem fc65 : cleared 2 97 52250456015485 52671037833216 = true := end_clear _ _ _ 250 (by decide) (two_split fc66 fc67)

private theorem fc69 : twoRange 57637100965535 58157604274176 107 111 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc70 : twoRange 57637100965535 58157604274176 111 223 := two_test _ _ 111 112 (by decide +kernel)

private theorem fc68 : cleared 2 107 57637100965535 58157604274176 = true := end_clear _ _ _ 223 (by decide) (two_split fc69 fc70)

private theorem fc72 : twoRange 58714429955545 59254917562368 109 219 := two_test _ _ 109 110 (by decide +kernel)

private theorem fc71 : cleared 2 109 58714429955545 59254917562368 = true := end_clear _ _ _ 219 (by decide) fc72

private theorem fc73 : cleared 2 163 87802312685815 88882376343552 = true := by decide +kernel

private theorem fc58 : cleared 3 73 538664495005 548656644096 = true := split_clear 1 73 538664495005 548656644096 [83, 89, 97, 107, 109, 163] (by decide +kernel) (cons_results fc59 (cons_results fc62 (cons_results fc65 (cons_results fc68 (cons_results fc71 (cons_results fc73 nil_results))))))

private theorem fc76 : twoRange 54508419515095 54987588108288 89 114 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc77 : twoRange 54508419515095 54987588108288 114 229 := two_test _ _ 114 115 (by decide +kernel)

private theorem fc75 : cleared 2 89 54508419515095 54987588108288 = true := end_clear _ _ _ 229 (by decide) (two_split fc76 fc77)

private theorem fc79 : twoRange 59408052729935 59986459754496 97 103 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc80 : twoRange 59408052729935 59986459754496 103 207 := two_test _ _ 103 104 (by decide +kernel)

private theorem fc78 : cleared 2 97 59408052729935 59986459754496 = true := end_clear _ _ _ 207 (by decide) (two_split fc79 fc80)

private theorem fc82 : twoRange 65532594248485 66235049312256 107 188 := two_test _ _ 107 81 (by decide +kernel)

private theorem fc81 : cleared 2 107 65532594248485 66235049312256 = true := end_clear _ _ _ 188 (by decide) fc82

private theorem fc84 : twoRange 66757502552195 67484767223808 109 185 := two_test _ _ 109 76 (by decide +kernel)

private theorem fc83 : cleared 2 109 66757502552195 67484767223808 = true := end_clear _ _ _ 185 (by decide) fc84

private theorem fc74 : cleared 3 83 612454151855 624858955776 = true := split_clear 1 83 612454151855 624858955776 [89, 97, 107, 109] (by decide +kernel) (cons_results fc75 (cons_results fc78 (cons_results fc81 (cons_results fc83 nil_results))))

private theorem fc85 : cleared 3 89 656727945965 670580342784 = true := by decide +kernel

private theorem fc86 : cleared 3 97 715759671445 731542192128 = true := by decide +kernel

private theorem fc87 : cleared 3 107 789549328295 807744503808 = true := by decide +kernel

private theorem fc88 : cleared 3 109 804307259665 822984966144 = true := by decide +kernel

private theorem fc33 : cleared 4 59 7378965685 7620231168 = true := split_clear 2 59 7378965685 7620231168 [67, 73, 83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc34 (cons_results fc58 (cons_results fc74 (cons_results fc85 (cons_results fc86 (cons_results fc87 (cons_results fc88 nil_results)))))))

private theorem fc92 : twoRange 50771411130895 51195340652544 83 120 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc93 : twoRange 50771411130895 51195340652544 120 241 := two_test _ _ 120 121 (by decide +kernel)

private theorem fc91 : cleared 2 83 50771411130895 51195340652544 = true := end_clear _ _ _ 241 (by decide) (two_split fc92 fc93)

private theorem fc95 : twoRange 54441633622285 54941341188096 89 109 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc96 : twoRange 54441633622285 54941341188096 109 219 := two_test _ _ 109 110 (by decide +kernel)

private theorem fc94 : cleared 2 89 54441633622285 54941341188096 = true := end_clear _ _ _ 219 (by decide) (two_split fc95 fc96)

private theorem fc98 : twoRange 59335263610805 59936008568832 97 99 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc99 : twoRange 59335263610805 59936008568832 99 199 := two_test _ _ 99 100 (by decide +kernel)

private theorem fc97 : cleared 2 97 59335263610805 59936008568832 = true := end_clear _ _ _ 199 (by decide) (two_split fc98 fc99)

private theorem fc101 : twoRange 65452301096455 66179342794752 107 182 := two_test _ _ 107 75 (by decide +kernel)

private theorem fc100 : cleared 2 107 65452301096455 66179342794752 = true := end_clear _ _ _ 182 (by decide) fc101

private theorem fc103 : twoRange 66675708593585 67428009639936 109 179 := two_test _ _ 109 70 (by decide +kernel)

private theorem fc102 : cleared 2 109 66675708593585 67428009639936 = true := end_clear _ _ _ 179 (by decide) fc103

private theorem fc90 : cleared 3 73 611703748565 624333422592 = true := split_clear 1 73 611703748565 624333422592 [83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc91 (cons_results fc94 (cons_results fc97 (cons_results fc100 (cons_results fc102 nil_results)))))

private theorem fc104 : cleared 3 83 695498782615 711046397952 = true := by decide +kernel

private theorem fc105 : cleared 3 89 745775803045 763074183168 = true := by decide +kernel

private theorem fc106 : cleared 3 97 812811830285 832444563456 = true := by decide +kernel

private theorem fc107 : cleared 3 107 896606864335 919157538816 = true := by decide +kernel

private theorem fc108 : cleared 3 109 913365871145 936500133888 = true := by decide +kernel

private theorem fc89 : cleared 4 67 8379503405 8671297536 = true := split_clear 2 67 8379503405 8671297536 [73, 83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc90 (cons_results fc104 (cons_results fc105 (cons_results fc106 (cons_results fc107 (cons_results fc108 nil_results))))))

private theorem fc110 : cleared 3 83 757782255685 775686979584 = true := by decide +kernel

private theorem fc111 : cleared 3 89 812561695855 832444563456 = true := by decide +kernel

private theorem fc112 : cleared 3 97 885600949415 908121341952 = true := by decide +kernel

private theorem fc113 : cleared 3 107 976900016365 1002717315072 = true := by decide +kernel

private theorem fc114 : cleared 3 109 995159829755 1021636509696 = true := by decide +kernel

private theorem fc109 : cleared 4 73 9129906695 9459597312 = true := split_clear 2 73 9129906695 9459597312 [83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc110 (cons_results fc111 (cons_results fc112 (cons_results fc113 (cons_results fc114 nil_results)))))

private theorem fc115 : cleared 4 83 10380578845 10773430272 = true := by decide +kernel

private theorem fc116 : cleared 4 89 11130982135 11561730048 = true := by decide +kernel

private theorem fc117 : cleared 4 97 12131519855 12612796416 = true := by decide +kernel

private theorem fc32 : cleared 5 37 125067215 131383296 = true := split_clear 3 37 125067215 131383296 [59, 67, 73, 83, 89, 97] (by decide +kernel) (cons_results fc33 (cons_results fc89 (cons_results fc109 (cons_results fc115 (cons_results fc116 (cons_results fc117 nil_results))))))

private theorem fc118 : cleared 5 59 199431505 211673088 = true := by decide +kernel

private theorem fc119 : cleared 5 67 226473065 240869376 = true := by decide +kernel

private theorem fc120 : cleared 5 73 246754235 262766592 = true := by decide +kernel

private theorem fc31 : cleared 6 23 3380195 3649536 = true := split_clear 4 23 3380195 3649536 [37, 59, 67, 73] (by decide +kernel) (cons_results fc32 (cons_results fc118 (cons_results fc119 (cons_results fc120 nil_results))))

private theorem fc121 : cleared 6 37 5437705 5971968 = true := by decide +kernel

private theorem fc122 : cleared 6 47 6907355 7630848 = true := by decide +kernel

private theorem fc123 : cleared 6 59 8670935 9621504 = true := by decide +kernel

private theorem fc30 : cleared 7 19 146965 165888 = true := split_clear 5 19 146965 165888 [23, 37, 47, 59] (by decide +kernel) (cons_results fc31 (cons_results fc121 (cons_results fc122 (cons_results fc123 nil_results))))

private theorem fc124 : cleared 7 23 177905 202752 = true := by decide +kernel

private theorem fc125 : cleared 7 37 286195 331776 = true := by decide +kernel

private theorem fc126 : cleared 7 47 363545 423936 = true := by decide +kernel

private theorem fc29 : cleared 8 17 7735 9216 = true := split_clear 6 17 7735 9216 [19, 23, 37, 47] (by decide +kernel) (cons_results fc30 (cons_results fc124 (cons_results fc125 (cons_results fc126 nil_results))))

private theorem fc127 : cleared 8 19 8645 10368 = true := by decide +kernel

private theorem fc128 : cleared 8 23 10465 12672 = true := by decide +kernel

private theorem fc129 : cleared 8 37 16835 20736 = true := by decide +kernel

private theorem fc28 : cleared 9 13 455 576 = true := split_clear 7 13 455 576 [17, 19, 23, 37] (by decide +kernel) (cons_results fc29 (cons_results fc127 (cons_results fc128 (cons_results fc129 nil_results))))

private theorem fc130 : cleared 9 17 595 768 = true := by decide +kernel

private theorem fc131 : cleared 9 19 665 864 = true := by decide +kernel

private theorem fc132 : cleared 9 23 805 1056 = true := by decide +kernel

private theorem fc27 : cleared 10 7 35 48 = true := split_clear 8 7 35 48 [13, 17, 19, 23] (by decide +kernel) (cons_results fc28 (cons_results fc130 (cons_results fc131 (cons_results fc132 nil_results))))

private theorem fc133 : cleared 10 13 65 96 = true := by decide +kernel

private theorem fc134 : cleared 10 17 85 128 = true := by decide +kernel

private theorem fc135 : cleared 10 19 95 144 = true := by decide +kernel

private theorem fc136 : cleared 10 23 115 176 = true := by decide +kernel

private theorem fc137 : cleared 10 29 145 224 = true := by decide +kernel

private theorem fc26 : cleared 11 5 5 8 = true := split_clear 9 5 5 8 [7, 13, 17, 19, 23, 29] (by decide +kernel) (cons_results fc27 (cons_results fc133 (cons_results fc134 (cons_results fc135 (cons_results fc136 (cons_results fc137 nil_results))))))

private theorem fc138 : cleared 11 7 7 12 = true := by decide +kernel

private theorem fc139 : cleared 11 11 11 20 = true := by decide +kernel

private theorem fc140 : cleared 11 13 13 24 = true := by decide +kernel

private theorem fc141 : cleared 11 17 17 32 = true := by decide +kernel

private theorem fc142 : cleared 11 19 19 36 = true := by decide +kernel

private theorem fc143 : cleared 11 23 23 44 = true := by decide +kernel

private theorem clear12 : cleared 12 3 1 2 = true := split_clear 10 3 1 2 [5, 7, 11, 13, 17, 19, 23] (by decide +kernel) (cons_results fc26 (cons_results fc138 (cons_results fc139 (cons_results fc140 (cons_results fc141 (cons_results fc142 (cons_results fc143 nil_results)))))))

private theorem fc155 : twoRange 11440695209411195 11442782969266176 317 5480 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc156 : twoRange 11440695209411195 11442782969266176 5480 8420 := wheel_test _ _ 5480 8420 26 15 2087759854981 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc157 : twoRange 11440695209411195 11442782969266176 8420 10961 := wheel_test _ _ 8420 10961 40 13 2087759854981 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc154 : cleared 2 317 11440695209411195 11442782969266176 = true := end_clear _ _ _ 10961 (by decide) (two_split fc155 (two_split fc156 fc157))

private theorem fc159 : twoRange 12523410844371245 12529123124576256 347 2193 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc160 : twoRange 12523410844371245 12529123124576256 2193 4386 := wheel_test _ _ 2193 4386 10 11 5712280205011 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc158 : cleared 2 347 12523410844371245 12529123124576256 = true := end_clear _ _ _ 4386 (by decide) (two_split fc159 fc160)

private theorem fc162 : twoRange 12595591886701915 12601545801596928 349 2116 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc163 : twoRange 12595591886701915 12601545801596928 2116 4233 := wheel_test _ _ 2116 4233 10 11 5953914895013 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc161 : cleared 2 349 12595591886701915 12601545801596928 = true := end_clear _ _ _ 4233 (by decide) (two_split fc162 fc163)

private theorem fc165 : twoRange 12739953971363255 12746391155638272 353 1980 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc166 : twoRange 12739953971363255 12746391155638272 1980 3960 := wheel_test _ _ 1980 3960 9 10 6437184275017 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc164 : cleared 2 353 12739953971363255 12746391155638272 = true := end_clear _ _ _ 3960 (by decide) (two_split fc165 fc166)

private theorem fc168 : twoRange 12956497098355265 12963659186700288 359 1810 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc169 : twoRange 12956497098355265 12963659186700288 1810 3620 := wheel_test _ _ 1810 3620 8 10 7162088345023 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc167 : cleared 2 359 12956497098355265 12963659186700288 = true := end_clear _ _ _ 3620 (by decide) (two_split fc168 fc169)

private theorem fc171 : twoRange 13245221267677945 13253349894782976 367 1630 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc172 : twoRange 13245221267677945 13253349894782976 1630 3260 := wheel_test _ _ 1630 3260 7 9 8128627105031 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc170 : cleared 2 367 13245221267677945 13253349894782976 = true := end_clear _ _ _ 3260 (by decide) (two_split fc171 fc172)

private theorem fc174 : twoRange 13461764394669955 13470617925844992 373 1521 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc175 : twoRange 13461764394669955 13470617925844992 1521 3042 := wheel_test _ _ 1521 3042 7 8 8853531175037 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc173 : cleared 2 373 13461764394669955 13470617925844992 = true := end_clear _ _ _ 3042 (by decide) (two_split fc174 fc175)

private theorem fc177 : twoRange 13822669606323305 13832731310948352 383 1374 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc178 : twoRange 13822669606323305 13832731310948352 1374 2749 := wheel_test _ _ 1374 2749 6 8 10061704625047 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc176 : cleared 2 383 13822669606323305 13832731310948352 = true := end_clear _ _ _ 2749 (by decide) (two_split fc177 fc178)

private theorem fc180 : twoRange 14039212733315315 14049999342010368 389 1302 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc181 : twoRange 14039212733315315 14049999342010368 1302 2605 := wheel_test _ _ 1302 2605 6 7 10786608695053 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc179 : cleared 2 389 14039212733315315 14049999342010368 = true := end_clear _ _ _ 2605 (by decide) (two_split fc180 fc181)

private theorem fc183 : twoRange 14327936902637995 14339690050093056 397 1220 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc184 : twoRange 14327936902637995 14339690050093056 1220 2440 := wheel_test _ _ 1220 2440 5 7 11753147455061 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc182 : cleared 2 397 14327936902637995 14339690050093056 = true := end_clear _ _ _ 2440 (by decide) (two_split fc183 fc184)

private theorem fc186 : twoRange 15627195664590055 15643298236465152 433 971 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc187 : twoRange 15627195664590055 15643298236465152 971 1942 := wheel_test _ _ 971 1942 4 6 16102571875097 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc185 : cleared 2 433 15627195664590055 15643298236465152 = true := end_clear _ _ _ 1942 (by decide) (two_split fc186 fc187)

private theorem fc189 : twoRange 16854273384211445 16874483745816576 467 834 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc190 : twoRange 16854273384211445 16874483745816576 834 1669 := wheel_test _ _ 834 1669 3 5 20210361605131 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc188 : cleared 2 467 16854273384211445 16874483745816576 = true := end_clear _ _ _ 1669 (by decide) (two_split fc189 fc190)

private theorem fc192 : twoRange 17287359638195465 17309019807940608 479 799 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc193 : twoRange 17287359638195465 17309019807940608 799 1598 := wheel_test _ _ 799 1598 3 5 21660169745143 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc191 : cleared 2 479 17287359638195465 17309019807940608 = true := end_clear _ _ _ 1598 (by decide) (two_split fc192 fc193)

private theorem fc195 : twoRange 17576083807518145 17598710516023296 487 777 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc196 : twoRange 17576083807518145 17598710516023296 777 1555 := wheel_test _ _ 777 1555 3 5 22626708505151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc194 : cleared 2 487 17576083807518145 17598710516023296 = true := end_clear _ _ _ 1555 (by decide) (two_split fc195 fc196)

private theorem fc198 : twoRange 18009170061502165 18033246578147328 499 748 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc199 : twoRange 18009170061502165 18033246578147328 748 1497 := wheel_test _ _ 748 1497 3 5 24076516645163 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc197 : cleared 2 499 18009170061502165 18033246578147328 = true := end_clear _ _ _ 1497 (by decide) (two_split fc198 fc199)

private theorem fc201 : twoRange 18153532146163505 18178091932188672 503 740 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc202 : twoRange 18153532146163505 18178091932188672 740 1480 := wheel_test _ _ 740 1480 3 5 24559786025167 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc200 : cleared 2 503 18153532146163505 18178091932188672 = true := end_clear _ _ _ 1480 (by decide) (two_split fc201 fc202)

private theorem fc204 : twoRange 18370075273155515 18395359963250688 509 727 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc205 : twoRange 18370075273155515 18395359963250688 727 1455 := wheel_test _ _ 727 1455 3 4 25284690095173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc203 : cleared 2 509 18370075273155515 18395359963250688 = true := end_clear _ _ _ 1455 (by decide) (two_split fc204 fc205)

private theorem fc207 : twoRange 18875342569470205 18902318702395392 523 700 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc208 : twoRange 18875342569470205 18902318702395392 700 1401 := wheel_test _ _ 700 1401 3 4 26976132925187 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc206 : cleared 2 523 18875342569470205 18902318702395392 = true := end_clear _ _ _ 1401 (by decide) (two_split fc207 fc208)

private theorem fc210 : twoRange 20102420289091595 20133504211746816 557 647 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc211 : twoRange 20102420289091595 20133504211746816 647 1295 := wheel_test _ _ 647 1295 3 4 31083922655221 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc209 : cleared 2 557 20102420289091595 20133504211746816 = true := end_clear _ _ _ 1295 (by decide) (two_split fc210 fc211)

private theorem fc213 : twoRange 20318963416083605 20350772242808832 563 639 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc214 : twoRange 20318963416083605 20350772242808832 639 1279 := wheel_test _ _ 639 1279 3 4 31808826725227 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc212 : cleared 2 563 20318963416083605 20350772242808832 = true := end_clear _ _ _ 1279 (by decide) (two_split fc213 fc214)

private theorem fc216 : twoRange 20535506543075615 20568040273870848 569 632 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc217 : twoRange 20535506543075615 20568040273870848 632 1264 := wheel_test _ _ 632 1264 3 4 32533730795233 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc215 : cleared 2 569 20535506543075615 20568040273870848 = true := end_clear _ _ _ 1264 (by decide) (two_split fc216 fc217)

private theorem fc219 : twoRange 20824230712398295 20857730981953536 577 622 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc220 : twoRange 20824230712398295 20857730981953536 622 1245 := wheel_test _ _ 622 1245 2 4 33500269555241 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc218 : cleared 2 577 20824230712398295 20857730981953536 = true := end_clear _ _ _ 1245 (by decide) (two_split fc219 fc220)

private theorem fc222 : twoRange 21185135924051645 21219844367056896 587 611 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc223 : twoRange 21185135924051645 21219844367056896 611 1222 := wheel_test _ _ 611 1222 2 4 34708443005251 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc221 : cleared 2 587 21185135924051645 21219844367056896 = true := end_clear _ _ _ 1222 (by decide) (two_split fc222 fc223)

private theorem fc225 : twoRange 21906946347358345 21944071137263616 607 1182 := wheel_test _ _ 607 1182 2 4 37124789905271 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc224 : cleared 2 607 21906946347358345 21944071137263616 = true := end_clear _ _ _ 1182 (by decide) fc225

private theorem fc227 : twoRange 22340032601342365 22378607199387648 619 1160 := wheel_test _ _ 619 1160 2 4 38574598045283 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc226 : cleared 2 619 22340032601342365 22378607199387648 = true := end_clear _ _ _ 1160 (by decide) fc227

private theorem fc229 : twoRange 23206205109310405 23247679323635712 643 1121 := wheel_test _ _ 643 1121 3 3 41474214325307 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc228 : cleared 2 643 23206205109310405 23247679323635712 = true := end_clear _ _ _ 1121 (by decide) fc229

private theorem fc231 : twoRange 23567110320963755 23609792708739072 653 1106 := wheel_test _ _ 653 1106 3 3 42682387775317 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc230 : cleared 2 653 23567110320963755 23609792708739072 = true := end_clear _ _ _ 1106 (by decide) fc231

private theorem fc233 : twoRange 24649825955923805 24696132864049152 683 1066 := wheel_test _ _ 683 1066 3 3 46306908125347 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc232 : cleared 2 683 24649825955923805 24696132864049152 = true := end_clear _ _ _ 1066 (by decide) fc233

private theorem fc235 : twoRange 25949084717875865 25999741050421248 719 1026 := wheel_test _ _ 719 1026 3 2 50656332545383 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc234 : cleared 2 719 25949084717875865 25999741050421248 = true := end_clear _ _ _ 1026 (by decide) fc235

private theorem fc237 : twoRange 26237808887198545 26289431758503936 727 1018 := wheel_test _ _ 727 1018 3 2 51622871305391 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc236 : cleared 2 727 26237808887198545 26289431758503936 = true := end_clear _ _ _ 1018 (by decide) fc237

private theorem fc239 : twoRange 26454352014190555 26506699789565952 733 1012 := wheel_test _ _ 733 1012 3 2 52347775375397 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc238 : cleared 2 733 26454352014190555 26506699789565952 = true := end_clear _ _ _ 1012 (by decide) fc239

private theorem fc241 : twoRange 26670895141182565 26723967820627968 739 1007 := wheel_test _ _ 739 1007 3 2 53072679445403 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc240 : cleared 2 739 26670895141182565 26723967820627968 = true := end_clear _ _ _ 1007 (by decide) fc241

private theorem fc243 : twoRange 27753610776142615 27810307975938048 769 981 := wheel_test _ _ 769 981 3 2 56697199795433 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc242 : cleared 2 769 27753610776142615 27810307975938048 = true := end_clear _ _ _ 981 (by decide) fc243

private theorem fc245 : twoRange 27897972860803955 27955153329979392 773 977 := wheel_test _ _ 773 977 3 2 57180469175437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc244 : cleared 2 773 27897972860803955 27955153329979392 = true := end_clear _ _ _ 977 (by decide) fc245

private theorem fc247 : twoRange 28403240157118645 28462112069124096 787 966 := wheel_test _ _ 787 966 3 2 58871912005451 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc246 : cleared 2 787 28403240157118645 28462112069124096 = true := end_clear _ _ _ 966 (by decide) fc247

private theorem fc249 : twoRange 28764145368771995 28824225454227456 797 959 := wheel_test _ _ 797 959 3 2 60080085455461 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc248 : cleared 2 797 28764145368771995 28824225454227456 = true := end_clear _ _ _ 959 (by decide) fc249

private theorem fc251 : twoRange 29197231622756015 29258761516351488 809 951 := wheel_test _ _ 809 951 3 2 61529893595473 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc250 : cleared 2 809 29197231622756015 29258761516351488 = true := end_clear _ _ _ 951 (by decide) fc251

private theorem fc253 : twoRange 29702498919070705 29765720255496192 823 941 := two_test _ _ 823 118 (by decide +kernel)

private theorem fc252 : cleared 2 823 29702498919070705 29765720255496192 = true := end_clear _ _ _ 941 (by decide) fc253

private theorem fc255 : twoRange 30279947257716065 30345101671661568 839 931 := two_test _ _ 839 92 (by decide +kernel)

private theorem fc254 : cleared 2 839 30279947257716065 30345101671661568 = true := end_clear _ _ _ 931 (by decide) fc255

private theorem fc257 : twoRange 30785214554030755 30852060410806272 853 923 := two_test _ _ 853 70 (by decide +kernel)

private theorem fc256 : cleared 2 853 30785214554030755 30852060410806272 = true := end_clear _ _ _ 923 (by decide) fc257

private theorem fc259 : twoRange 30929576638692095 30996905764847616 857 920 := two_test _ _ 857 63 (by decide +kernel)

private theorem fc258 : cleared 2 857 30929576638692095 30996905764847616 = true := end_clear _ _ _ 920 (by decide) fc259

private theorem fc261 : twoRange 31146119765684105 31214173795909632 863 917 := two_test _ _ 863 54 (by decide +kernel)

private theorem fc260 : cleared 2 863 31146119765684105 31214173795909632 = true := end_clear _ _ _ 917 (by decide) fc261

private theorem fc263 : twoRange 32012292273652145 32083245920157696 887 904 := two_test _ _ 887 17 (by decide +kernel)

private theorem fc262 : cleared 2 887 32012292273652145 32083245920157696 = true := end_clear _ _ _ 904 (by decide) fc263

private theorem fc153 : cleared 3 73 36090521165335 36211338510336 = true := split_clear 1 73 36090521165335 36211338510336 [317, 347, 349, 353, 359, 367, 373, 383, 389, 397, 433, 467, 479, 487, 499, 503, 509, 523, 557, 563, 569, 577, 587, 607, 619, 643, 653, 683, 719, 727, 733, 739, 769, 773, 787, 797, 809, 823, 839, 853, 857, 863, 887] (by decide +kernel) (cons_results fc154 (cons_results fc158 (cons_results fc161 (cons_results fc164 (cons_results fc167 (cons_results fc170 (cons_results fc173 (cons_results fc176 (cons_results fc179 (cons_results fc182 (cons_results fc185 (cons_results fc188 (cons_results fc191 (cons_results fc194 (cons_results fc197 (cons_results fc200 (cons_results fc203 (cons_results fc206 (cons_results fc209 (cons_results fc212 (cons_results fc215 (cons_results fc218 (cons_results fc221 (cons_results fc224 (cons_results fc226 (cons_results fc228 (cons_results fc230 (cons_results fc232 (cons_results fc234 (cons_results fc236 (cons_results fc238 (cons_results fc240 (cons_results fc242 (cons_results fc244 (cons_results fc246 (cons_results fc248 (cons_results fc250 (cons_results fc252 (cons_results fc254 (cons_results fc256 (cons_results fc258 (cons_results fc260 (cons_results fc262 nil_results)))))))))))))))))))))))))))))))))))))))))))

private theorem fc266 : twoRange 9314815195562695 9320396184354816 227 1670 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc267 : twoRange 9314815195562695 9320396184354816 1670 3340 := wheel_test _ _ 1670 3340 7 9 5580988792121 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc265 : cleared 2 227 9314815195562695 9320396184354816 = true := end_clear _ _ _ 3340 (by decide) (two_split fc266 fc267)

private theorem fc269 : twoRange 9561021764608405 9567840330842112 233 1403 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc270 : twoRange 9561021764608405 9567840330842112 1403 2806 := wheel_test _ _ 1403 2806 6 8 6818566233707 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc268 : cleared 2 233 9561021764608405 9567840330842112 = true := end_clear _ _ _ 2806 (by decide) (two_split fc269 fc270)

private theorem fc272 : twoRange 10545848040791245 10557616916791296 257 897 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc273 : twoRange 10545848040791245 10557616916791296 897 1794 := wheel_test _ _ 897 1794 4 5 11768876000051 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc271 : cleared 2 257 10545848040791245 10557616916791296 = true := end_clear _ _ _ 1794 (by decide) (two_split fc272 fc273)

private theorem fc275 : twoRange 10792054609836955 10805061063278592 263 830 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc276 : twoRange 10792054609836955 10805061063278592 830 1661 := wheel_test _ _ 830 1661 3 5 13006453441637 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc274 : cleared 2 263 10792054609836955 10805061063278592 = true := end_clear _ _ _ 1661 (by decide) (two_split fc275 fc276)

private theorem fc278 : twoRange 11612743173322655 11629874884902912 283 678 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc279 : twoRange 11612743173322655 11629874884902912 678 1357 := wheel_test _ _ 678 1357 3 4 17131711580257 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc277 : cleared 2 283 11612743173322655 11629874884902912 = true := end_clear _ _ _ 1357 (by decide) (two_split fc278 fc279)

private theorem fc281 : twoRange 12023087455065505 12042281795715072 293 627 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc282 : twoRange 12023087455065505 12042281795715072 627 1254 := wheel_test _ _ 627 1254 2 4 19194340649567 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc280 : cleared 2 293 12023087455065505 12042281795715072 = true := end_clear _ _ _ 1254 (by decide) (two_split fc281 fc282)

private theorem fc284 : twoRange 13007913731248345 13032058381664256 317 539 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc285 : twoRange 13007913731248345 13032058381664256 539 1079 := wheel_test _ _ 539 1079 2 4 24144650415911 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc283 : cleared 2 317 13007913731248345 13032058381664256 = true := end_clear _ _ _ 1079 (by decide) (two_split fc284 fc285)

private theorem fc287 : twoRange 14238946576476895 14269279114100736 347 470 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc288 : twoRange 14238946576476895 14269279114100736 470 940 := wheel_test _ _ 470 940 2 3 30332537623841 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc286 : cleared 2 347 14238946576476895 14269279114100736 = true := end_clear _ _ _ 940 (by decide) (two_split fc287 fc288)

private theorem fc290 : twoRange 14321015432825465 14351760496263168 349 466 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc291 : twoRange 14321015432825465 14351760496263168 466 933 := wheel_test _ _ 466 933 2 3 30745063437703 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc289 : cleared 2 349 14321015432825465 14351760496263168 = true := end_clear _ _ _ 933 (by decide) (two_split fc290 fc291)

private theorem fc293 : twoRange 14485153145522605 14516723260588032 353 459 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc294 : twoRange 14485153145522605 14516723260588032 459 919 := wheel_test _ _ 459 919 2 3 31570115065427 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc292 : cleared 2 353 14485153145522605 14516723260588032 = true := end_clear _ _ _ 919 (by decide) (two_split fc293 fc294)

private theorem fc296 : twoRange 14731359714568315 14764167407075328 359 450 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc297 : twoRange 14731359714568315 14764167407075328 450 900 := wheel_test _ _ 450 900 2 3 32807692507013 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc295 : cleared 2 359 14731359714568315 14764167407075328 = true := end_clear _ _ _ 900 (by decide) (two_split fc296 fc297)

private theorem fc299 : twoRange 15059635139962595 15094092935725056 367 438 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc300 : twoRange 15059635139962595 15094092935725056 438 876 := wheel_test _ _ 438 876 2 3 34457795762461 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc298 : cleared 2 367 15059635139962595 15094092935725056 = true := end_clear _ _ _ 876 (by decide) (two_split fc299 fc300)

private theorem fc302 : twoRange 15305841709008305 15341537082212352 373 429 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc303 : twoRange 15305841709008305 15341537082212352 429 859 := wheel_test _ _ 429 859 2 3 35695373204047 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc301 : cleared 2 373 15305841709008305 15341537082212352 = true := end_clear _ _ _ 859 (by decide) (two_split fc302 fc303)

private theorem fc305 : twoRange 15716185990751155 15753943993024512 383 417 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc306 : twoRange 15716185990751155 15753943993024512 417 834 := wheel_test _ _ 417 834 1 3 37758002273357 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc304 : cleared 2 383 15716185990751155 15753943993024512 = true := end_clear _ _ _ 834 (by decide) (two_split fc305 fc306)

private theorem fc308 : twoRange 15962392559796865 16001388139511808 389 410 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc309 : twoRange 15962392559796865 16001388139511808 410 820 := wheel_test _ _ 410 820 1 3 38995579714943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc307 : cleared 2 389 15962392559796865 16001388139511808 = true := end_clear _ _ _ 820 (by decide) (two_split fc308 fc309)

private theorem fc311 : twoRange 16290667985191145 16331313668161536 397 401 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc312 : twoRange 16290667985191145 16331313668161536 401 803 := wheel_test _ _ 401 803 1 3 40645682970391 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc310 : cleared 2 397 16290667985191145 16331313668161536 = true := end_clear _ _ _ 803 (by decide) (two_split fc311 fc312)

private theorem fc314 : twoRange 17767907399465405 17815978547085312 433 741 := wheel_test _ _ 433 741 2 2 48071147619907 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc313 : cleared 2 433 17767907399465405 17815978547085312 = true := end_clear _ _ _ 741 (by decide) fc314

private theorem fc316 : twoRange 18014113968511115 18063422693572608 439 732 := wheel_test _ _ 439 732 2 2 49308725061493 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc315 : cleared 2 439 18014113968511115 18063422693572608 = true := end_clear _ _ _ 732 (by decide) fc316

private theorem fc318 : twoRange 19163077957391095 19218162043846656 467 697 := wheel_test _ _ 467 697 2 2 55084086455561 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc317 : cleared 2 467 19163077957391095 19218162043846656 = true := end_clear _ _ _ 697 (by decide) fc318

private theorem fc320 : twoRange 19655491095482515 19713050336821248 479 684 := wheel_test _ _ 479 684 2 2 57559241338733 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc319 : cleared 2 479 19655491095482515 19713050336821248 = true := end_clear _ _ _ 684 (by decide) fc320

private theorem fc322 : twoRange 19983766520876795 20042975865470976 487 677 := wheel_test _ _ 487 677 2 2 59209344594181 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc321 : cleared 2 487 19983766520876795 20042975865470976 = true := end_clear _ _ _ 677 (by decide) fc322

private theorem fc324 : twoRange 20640317371665355 20702826922770432 503 662 := wheel_test _ _ 503 662 2 2 62509551105077 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc323 : cleared 2 503 20640317371665355 20702826922770432 = true := end_clear _ _ _ 662 (by decide) fc324

private theorem fc326 : twoRange 20886523940711065 20950271069257728 509 657 := wheel_test _ _ 509 657 2 2 63747128546663 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc325 : cleared 2 509 20886523940711065 20950271069257728 = true := end_clear _ _ _ 657 (by decide) fc326

private theorem fc328 : twoRange 21461005935151055 21527640744394752 523 646 := two_test _ _ 523 123 (by decide +kernel)

private theorem fc327 : cleared 2 523 21461005935151055 21527640744394752 = true := end_clear _ _ _ 646 (by decide) fc328

private theorem fc330 : twoRange 22856176493076745 22929824241156096 557 622 := two_test _ _ 557 65 (by decide +kernel)

private theorem fc329 : cleared 2 557 22856176493076745 22929824241156096 = true := end_clear _ _ _ 622 (by decide) fc330

private theorem fc332 : twoRange 23102383062122455 23177268387643392 563 619 := two_test _ _ 563 56 (by decide +kernel)

private theorem fc331 : cleared 2 563 23102383062122455 23177268387643392 = true := end_clear _ _ _ 619 (by decide) fc332

private theorem fc334 : twoRange 23348589631168165 23424712534130688 569 615 := two_test _ _ 569 46 (by decide +kernel)

private theorem fc333 : cleared 2 569 23348589631168165 23424712534130688 = true := end_clear _ _ _ 615 (by decide) fc334

private theorem fc336 : twoRange 23676865056562445 23754638062780416 577 610 := two_test _ _ 577 33 (by decide +kernel)

private theorem fc335 : cleared 2 577 23676865056562445 23754638062780416 = true := end_clear _ _ _ 610 (by decide) fc336

private theorem fc338 : twoRange 24087209338305295 24167044973592576 587 605 := two_test _ _ 587 18 (by decide +kernel)

private theorem fc337 : cleared 2 587 24087209338305295 24167044973592576 = true := end_clear _ _ _ 605 (by decide) fc338

private theorem fc264 : cleared 3 83 41034428174285 41240691081216 = true := split_clear 1 83 41034428174285 41240691081216 [227, 233, 257, 263, 283, 293, 317, 347, 349, 353, 359, 367, 373, 383, 389, 397, 433, 439, 467, 479, 487, 503, 509, 523, 557, 563, 569, 577, 587] (by decide +kernel) (cons_results fc265 (cons_results fc268 (cons_results fc271 (cons_results fc274 (cons_results fc277 (cons_results fc280 (cons_results fc283 (cons_results fc286 (cons_results fc289 (cons_results fc292 (cons_results fc295 (cons_results fc298 (cons_results fc301 (cons_results fc304 (cons_results fc307 (cons_results fc310 (cons_results fc313 (cons_results fc315 (cons_results fc317 (cons_results fc319 (cons_results fc321 (cons_results fc323 (cons_results fc325 (cons_results fc327 (cons_results fc329 (cons_results fc331 (cons_results fc333 (cons_results fc335 (cons_results fc337 nil_results)))))))))))))))))))))))))))))

private theorem fc341 : twoRange 7612133621680315 7612428051283968 173 25854 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc342 : twoRange 7612133621680315 7612428051283968 25854 28794 := wheel_test _ _ 25854 28794 123 15 294429603653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc343 : twoRange 7612133621680315 7612428051283968 28794 31734 := wheel_test _ _ 28794 31734 137 15 294429603653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc344 : twoRange 7612133621680315 7612428051283968 31734 34674 := wheel_test _ _ 31734 34674 151 15 294429603653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc345 : twoRange 7612133621680315 7612428051283968 34674 37614 := wheel_test _ _ 34674 37614 165 15 294429603653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc346 : twoRange 7612133621680315 7612428051283968 37614 40554 := wheel_test _ _ 37614 40554 179 15 294429603653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc347 : twoRange 7612133621680315 7612428051283968 40554 43494 := wheel_test _ _ 40554 43494 193 15 294429603653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc348 : twoRange 7612133621680315 7612428051283968 43494 46434 := wheel_test _ _ 43494 46434 207 15 294429603653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc349 : twoRange 7612133621680315 7612428051283968 46434 49374 := wheel_test _ _ 46434 49374 221 15 294429603653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc350 : twoRange 7612133621680315 7612428051283968 49374 51709 := wheel_test _ _ 49374 51709 235 12 294429603653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc340 : cleared 2 173 7612133621680315 7612428051283968 = true := end_clear _ _ _ 51709 (by decide) (two_split (two_split (two_split fc341 fc342) (two_split fc343 (two_split fc344 fc345))) (two_split (two_split fc346 fc347) (two_split fc348 (two_split fc349 fc350))))

private theorem fc352 : twoRange 8492149069273415 8497594103758848 193 1560 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc353 : twoRange 8492149069273415 8497594103758848 1560 3121 := wheel_test _ _ 1560 3121 7 8 5445034485433 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc351 : cleared 2 193 8492149069273415 8497594103758848 = true := end_clear _ _ _ 3121 (by decide) (two_split fc352 fc353)

private theorem fc355 : twoRange 8756153703551345 8763143919501312 199 1253 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc356 : twoRange 8756153703551345 8763143919501312 1253 2507 := wheel_test _ _ 1253 2507 5 7 6990215949967 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc354 : cleared 2 199 8756153703551345 8763143919501312 = true := end_clear _ _ _ 2507 (by decide) (two_split fc355 fc356)

private theorem fc358 : twoRange 9988175330181685 10002376392966144 227 704 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc359 : twoRange 9988175330181685 10002376392966144 704 1408 := wheel_test _ _ 704 1408 3 4 14201062784459 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc357 : cleared 2 227 9988175330181685 10002376392966144 = true := end_clear _ _ _ 1408 (by decide) (two_split fc358 fc359)

private theorem fc361 : twoRange 10252179964459615 10267926208708608 233 652 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc362 : twoRange 10252179964459615 10267926208708608 652 1304 := wheel_test _ _ 652 1304 3 4 15746244248993 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc360 : cleared 2 233 10252179964459615 10267926208708608 = true := end_clear _ _ _ 1304 (by decide) (two_split fc361 fc362)

private theorem fc364 : twoRange 11308198501571335 11330125471678464 257 516 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc365 : twoRange 11308198501571335 11330125471678464 516 1033 := wheel_test _ _ 516 1033 2 3 21926970107129 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc363 : cleared 2 257 11308198501571335 11330125471678464 = true := end_clear _ _ _ 1033 (by decide) (two_split fc364 fc365)

private theorem fc367 : twoRange 11572203135849265 11595675287420928 263 494 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc368 : twoRange 11572203135849265 11595675287420928 494 988 := wheel_test _ _ 494 988 2 3 23472151571663 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc366 : cleared 2 263 11572203135849265 11595675287420928 = true := end_clear _ _ _ 988 (by decide) (two_split fc367 fc368)

private theorem fc370 : twoRange 12452218583442365 12480841339895808 283 436 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc371 : twoRange 12452218583442365 12480841339895808 436 872 := wheel_test _ _ 436 872 2 3 28622756453443 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc369 : cleared 2 283 12452218583442365 12480841339895808 = true := end_clear _ _ _ 872 (by decide) (two_split fc370 fc371)

private theorem fc373 : twoRange 12892226307238915 12923424366133248 293 414 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc374 : twoRange 12892226307238915 12923424366133248 414 828 := wheel_test _ _ 414 828 1 3 31198058894333 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc372 : cleared 2 293 12892226307238915 12923424366133248 = true := end_clear _ _ _ 828 (by decide) (two_split fc373 fc374)

private theorem fc376 : twoRange 13948244844350635 13985623629103104 317 374 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc377 : twoRange 13948244844350635 13985623629103104 374 748 := wheel_test _ _ 374 748 1 3 37378784752469 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc375 : cleared 2 317 13948244844350635 13985623629103104 = true := end_clear _ _ _ 748 (by decide) (two_split fc376 fc377)

private theorem fc379 : twoRange 15268268015740285 15313372707815424 347 679 := wheel_test _ _ 347 679 1 3 45104692075139 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc378 : cleared 2 347 15268268015740285 15313372707815424 = true := end_clear _ _ _ 679 (by decide) fc379

private theorem fc381 : twoRange 15356269560499595 15401889313062912 349 675 := wheel_test _ _ 349 675 1 3 45619752563317 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc380 : cleared 2 349 15356269560499595 15401889313062912 = true := end_clear _ _ _ 675 (by decide) fc381

private theorem fc383 : twoRange 15532272650018215 15578922523557888 353 667 := wheel_test _ _ 353 667 1 3 46649873539673 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc382 : cleared 2 353 15532272650018215 15578922523557888 = true := end_clear _ _ _ 667 (by decide) fc383

private theorem fc385 : twoRange 15796277284296145 15844472339300352 359 657 := wheel_test _ _ 359 657 1 3 48195055004207 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc384 : cleared 2 359 15796277284296145 15844472339300352 = true := end_clear _ _ _ 657 (by decide) fc385

private theorem fc387 : twoRange 16148283463333385 16198538760290304 367 644 := wheel_test _ _ 367 644 1 3 50255296956919 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc386 : cleared 2 367 16148283463333385 16198538760290304 = true := end_clear _ _ _ 644 (by decide) fc387

private theorem fc389 : twoRange 16412288097611315 16464088576032768 373 635 := wheel_test _ _ 373 635 1 3 51800478421453 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc388 : cleared 2 373 16412288097611315 16464088576032768 = true := end_clear _ _ _ 635 (by decide) fc389

private theorem fc391 : twoRange 16852295821407865 16906671602270208 383 621 := wheel_test _ _ 383 621 1 2 54375780862343 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc390 : cleared 2 383 16852295821407865 16906671602270208 = true := end_clear _ _ _ 621 (by decide) fc391

private theorem fc393 : twoRange 17116300455685795 17172221418012672 389 614 := wheel_test _ _ 389 614 1 2 55920962326877 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc392 : cleared 2 389 17116300455685795 17172221418012672 = true := end_clear _ _ _ 614 (by decide) fc393

private theorem fc395 : twoRange 17468306634723035 17526287839002624 397 604 := wheel_test _ _ 397 604 1 2 57981204279589 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc394 : cleared 2 397 17468306634723035 17526287839002624 = true := end_clear _ _ _ 604 (by decide) fc395

private theorem fc397 : twoRange 19052334440390615 19119586733457408 433 568 := two_test _ _ 433 135 (by decide +kernel)

private theorem fc396 : cleared 2 433 19052334440390615 19119586733457408 = true := end_clear _ _ _ 568 (by decide) fc397

private theorem fc399 : twoRange 19316339074668545 19385136549199872 439 563 := two_test _ _ 439 124 (by decide +kernel)

private theorem fc398 : cleared 2 439 19316339074668545 19385136549199872 = true := end_clear _ _ _ 563 (by decide) fc399

private theorem fc401 : twoRange 20548360701298885 20624369022664704 467 542 := two_test _ _ 467 75 (by decide +kernel)

private theorem fc400 : cleared 2 467 20548360701298885 20624369022664704 = true := end_clear _ _ _ 542 (by decide) fc401

private theorem fc403 : twoRange 21076369969854745 21155468654149632 479 534 := two_test _ _ 479 55 (by decide +kernel)

private theorem fc402 : cleared 2 479 21076369969854745 21155468654149632 = true := end_clear _ _ _ 534 (by decide) fc403

private theorem fc405 : twoRange 21428376148891985 21509535075139584 487 530 := two_test _ _ 487 43 (by decide +kernel)

private theorem fc404 : cleared 2 487 21428376148891985 21509535075139584 = true := end_clear _ _ _ 530 (by decide) fc405

private theorem fc407 : twoRange 21956385417447845 22040634706624512 499 523 := two_test _ _ 499 24 (by decide +kernel)

private theorem fc406 : cleared 2 499 21956385417447845 22040634706624512 = true := end_clear _ _ _ 523 (by decide) fc407

private theorem fc409 : twoRange 22132388506966465 22217667917119488 503 521 := two_test _ _ 503 18 (by decide +kernel)

private theorem fc408 : cleared 2 503 22132388506966465 22217667917119488 = true := end_clear _ _ _ 521 (by decide) fc409

private theorem fc410 : cleared 2 509 22396393141244395 22483217732861952 = true := by decide +kernel

private theorem fc339 : cleared 3 89 44000772379655 44258302623744 = true := split_clear 1 89 44000772379655 44258302623744 [173, 193, 199, 227, 233, 257, 263, 283, 293, 317, 347, 349, 353, 359, 367, 373, 383, 389, 397, 433, 439, 467, 479, 487, 499, 503, 509] (by decide +kernel) (cons_results fc340 (cons_results fc351 (cons_results fc354 (cons_results fc357 (cons_results fc360 (cons_results fc363 (cons_results fc366 (cons_results fc369 (cons_results fc372 (cons_results fc375 (cons_results fc378 (cons_results fc380 (cons_results fc382 (cons_results fc384 (cons_results fc386 (cons_results fc388 (cons_results fc390 (cons_results fc392 (cons_results fc394 (cons_results fc396 (cons_results fc398 (cons_results fc400 (cons_results fc402 (cons_results fc404 (cons_results fc406 (cons_results fc408 (cons_results fc410 nil_results)))))))))))))))))))))))))))

private theorem fc413 : twoRange 7816811371850845 7821649118232576 163 1616 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc414 : twoRange 7816811371850845 7821649118232576 1616 3233 := wheel_test _ _ 1616 3233 7 9 4837746381731 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc412 : cleared 2 163 7816811371850845 7821649118232576 = true := end_clear _ _ _ 3233 (by decide) (two_split fc413 fc414)

private theorem fc416 : twoRange 8008634963798105 8014776256954368 167 1305 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc417 : twoRange 8008634963798105 8014776256954368 1305 2610 := wheel_test _ _ 1305 2610 6 7 6141293156263 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc415 : cleared 2 167 8008634963798105 8014776256954368 = true := end_clear _ _ _ 2610 (by decide) (two_split fc416 fc417)

private theorem fc419 : twoRange 8296370351718995 8304466965037056 173 1025 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc420 : twoRange 8296370351718995 8304466965037056 1025 2051 := wheel_test _ _ 1025 2051 4 6 8096613318061 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc418 : cleared 2 173 8296370351718995 8304466965037056 = true := end_clear _ _ _ 2051 (by decide) (two_split fc419 fc420)

private theorem fc422 : twoRange 8584105739639885 8594157673119744 179 854 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc423 : twoRange 8584105739639885 8594157673119744 854 1709 := wheel_test _ _ 854 1709 4 5 10051933479859 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc421 : cleared 2 179 8584105739639885 8594157673119744 = true := end_clear _ _ _ 1709 (by decide) (two_split fc422 fc423)

private theorem fc425 : twoRange 9255488311455295 9270102658646016 193 634 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc426 : twoRange 9255488311455295 9270102658646016 634 1268 := wheel_test _ _ 634 1268 3 4 14614347190721 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc424 : cleared 2 193 9255488311455295 9270102658646016 = true := end_clear _ _ _ 1268 (by decide) (two_split fc425 fc426)

private theorem fc428 : twoRange 9543223699376185 9559793366728704 199 576 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc429 : twoRange 9543223699376185 9559793366728704 576 1153 := wheel_test _ _ 576 1153 2 4 16569667352519 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc427 : cleared 2 199 9543223699376185 9559793366728704 = true := end_clear _ _ _ 1153 (by decide) (two_split fc428 fc429)

private theorem fc431 : twoRange 10885988843007005 10911683337781248 227 424 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc432 : twoRange 10885988843007005 10911683337781248 424 849 := wheel_test _ _ 424 849 2 3 25694494774243 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc430 : cleared 2 227 10885988843007005 10911683337781248 = true := end_clear _ _ _ 849 (by decide) (two_split fc431 fc432)

private theorem fc434 : twoRange 11173724230927895 11201374045863936 233 405 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc435 : twoRange 11173724230927895 11201374045863936 405 810 := wheel_test _ _ 405 810 1 3 27649814936041 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc433 : cleared 2 233 11173724230927895 11201374045863936 = true := end_clear _ _ _ 810 (by decide) (two_split fc434 fc435)

private theorem fc437 : twoRange 12324665782611455 12360136878194688 257 348 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc438 : twoRange 12324665782611455 12360136878194688 348 696 := wheel_test _ _ 348 696 1 3 35471095583233 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc436 : cleared 2 257 12324665782611455 12360136878194688 = true := end_clear _ _ _ 696 (by decide) (two_split fc437 fc438)

private theorem fc440 : twoRange 12612401170532345 12649827586277376 263 337 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc441 : twoRange 12612401170532345 12649827586277376 337 675 := wheel_test _ _ 337 675 1 3 37426415745031 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc439 : cleared 2 263 12612401170532345 12649827586277376 = true := end_clear _ _ _ 675 (by decide) (two_split fc440 fc441)

private theorem fc443 : twoRange 13571519130268645 13615463279886336 283 309 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc444 : twoRange 13571519130268645 13615463279886336 309 619 := wheel_test _ _ 309 619 1 2 43944149617691 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc442 : cleared 2 283 13571519130268645 13615463279886336 = true := end_clear _ _ _ 619 (by decide) (two_split fc443 fc444)

private theorem fc446 : twoRange 14051078110136795 14098281126690816 293 298 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc447 : twoRange 14051078110136795 14098281126690816 298 597 := wheel_test _ _ 298 597 1 2 47203016554021 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc445 : cleared 2 293 14051078110136795 14098281126690816 = true := end_clear _ _ _ 597 (by decide) (two_split fc446 fc447)

private theorem fc449 : twoRange 15202019661820355 15257043959021568 317 554 := wheel_test _ _ 317 554 1 2 55024297201213 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc448 : cleared 2 317 15202019661820355 15257043959021568 = true := end_clear _ _ _ 554 (by decide) fc449

private theorem fc451 : twoRange 16640696601424805 16705497499435008 347 515 := wheel_test _ _ 347 515 1 2 64800898010203 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc450 : cleared 2 347 16640696601424805 16705497499435008 = true := end_clear _ _ _ 515 (by decide) fc451

private theorem fc453 : twoRange 16736608397398435 16802061068795904 349 513 := wheel_test _ _ 349 513 1 2 65452671397469 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc452 : cleared 2 349 16736608397398435 16802061068795904 = true := end_clear _ _ _ 513 (by decide) fc453

private theorem fc455 : twoRange 16928431989345695 16995188207517696 353 509 := wheel_test _ _ 353 509 1 2 66756218172001 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc454 : cleared 2 353 16928431989345695 16995188207517696 = true := end_clear _ _ _ 509 (by decide) fc455

private theorem fc457 : twoRange 17216167377266585 17284878915600384 359 503 := wheel_test _ _ 359 503 1 2 68711538333799 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc456 : cleared 2 359 17216167377266585 17284878915600384 = true := end_clear _ _ _ 503 (by decide) fc457

private theorem fc459 : twoRange 17599814561161105 17671133193043968 367 495 := two_test _ _ 367 128 (by decide +kernel)

private theorem fc458 : cleared 2 367 17599814561161105 17671133193043968 = true := end_clear _ _ _ 495 (by decide) fc459

private theorem fc461 : twoRange 17887549949081995 17960823901126656 373 490 := two_test _ _ 373 117 (by decide +kernel)

private theorem fc460 : cleared 2 373 17887549949081995 17960823901126656 = true := end_clear _ _ _ 490 (by decide) fc461

private theorem fc463 : twoRange 18367108928950145 18443641747931136 383 481 := two_test _ _ 383 98 (by decide +kernel)

private theorem fc462 : cleared 2 383 18367108928950145 18443641747931136 = true := end_clear _ _ _ 481 (by decide) fc463

private theorem fc465 : twoRange 19038491500765555 19119586733457408 397 471 := two_test _ _ 397 74 (by decide +kernel)

private theorem fc464 : cleared 2 397 19038491500765555 19119586733457408 = true := end_clear _ _ _ 471 (by decide) fc465

private theorem fc467 : twoRange 20764903828290895 20857730981953536 433 449 := two_test _ _ 433 16 (by decide +kernel)

private theorem fc466 : cleared 2 433 20764903828290895 20857730981953536 = true := end_clear _ _ _ 449 (by decide) fc467

private theorem fc468 : cleared 2 439 21052639216211785 21147421690036224 = true := by decide +kernel

private theorem fc411 : cleared 3 97 47955897986815 48281784680448 = true := split_clear 1 97 47955897986815 48281784680448 [163, 167, 173, 179, 193, 199, 227, 233, 257, 263, 283, 293, 317, 347, 349, 353, 359, 367, 373, 383, 397, 433, 439] (by decide +kernel) (cons_results fc412 (cons_results fc415 (cons_results fc418 (cons_results fc421 (cons_results fc424 (cons_results fc427 (cons_results fc430 (cons_results fc433 (cons_results fc436 (cons_results fc439 (cons_results fc442 (cons_results fc445 (cons_results fc448 (cons_results fc450 (cons_results fc452 (cons_results fc454 (cons_results fc456 (cons_results fc458 (cons_results fc460 (cons_results fc462 (cons_results fc464 (cons_results fc466 (cons_results fc468 nil_results)))))))))))))))))))))))

private theorem fc471 : twoRange 8622668214309695 8636404234715136 163 628 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc472 : twoRange 8622668214309695 8636404234715136 628 1257 := wheel_test _ _ 628 1257 2 4 13736020405441 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc470 : cleared 2 163 8622668214309695 8636404234715136 = true := end_clear _ _ _ 1257 (by decide) (two_split fc471 fc472)

private theorem fc474 : twoRange 8834267434292755 8849648783720448 167 575 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc475 : twoRange 8834267434292755 8849648783720448 575 1150 := wheel_test _ _ 575 1150 2 4 15381349427693 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc473 : cleared 2 167 8834267434292755 8849648783720448 = true := end_clear _ _ _ 1150 (by decide) (two_split fc474 fc475)

private theorem fc477 : twoRange 9151666264267345 9169515607228416 173 513 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc478 : twoRange 9151666264267345 9169515607228416 513 1027 := wheel_test _ _ 513 1027 2 3 17849342961071 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc476 : cleared 2 173 9151666264267345 9169515607228416 = true := end_clear _ _ _ 1027 (by decide) (two_split fc477 fc478)

private theorem fc480 : twoRange 9469065094241935 9489382430736384 179 467 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc481 : twoRange 9469065094241935 9489382430736384 467 934 := wheel_test _ _ 467 934 2 3 20317336494449 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc479 : cleared 2 179 9469065094241935 9489382430736384 = true := end_clear _ _ _ 934 (by decide) (two_split fc480 fc481)

private theorem fc483 : twoRange 10209662364182645 10235738352254976 193 392 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc484 : twoRange 10209662364182645 10235738352254976 392 785 := wheel_test _ _ 392 785 1 3 26075988072331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc482 : cleared 2 193 10209662364182645 10235738352254976 = true := end_clear _ _ _ 785 (by decide) (two_split fc483 fc484)

private theorem fc486 : twoRange 10527061194157235 10555605175762944 199 369 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc487 : twoRange 10527061194157235 10555605175762944 369 739 := wheel_test _ _ 369 739 1 3 28543981605709 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc485 : cleared 2 199 10527061194157235 10555605175762944 = true := end_clear _ _ _ 739 (by decide) (two_split fc486 fc487)

private theorem fc489 : twoRange 12008255734038655 12048317018800128 227 300 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc490 : twoRange 12008255734038655 12048317018800128 300 601 := wheel_test _ _ 300 601 1 2 40061284761473 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc488 : cleared 2 227 12008255734038655 12048317018800128 = true := end_clear _ _ _ 601 (by decide) (two_split fc489 fc490)

private theorem fc492 : twoRange 12325654564013245 12368183842308096 233 290 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc493 : twoRange 12325654564013245 12368183842308096 290 581 := wheel_test _ _ 290 581 1 2 42529278294851 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc491 : cleared 2 233 12325654564013245 12368183842308096 = true := end_clear _ _ _ 581 (by decide) (two_split fc492 fc493)

private theorem fc495 : twoRange 13595249883911605 13647651136339968 257 260 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc496 : twoRange 13595249883911605 13647651136339968 260 520 := wheel_test _ _ 260 520 1 2 52401252428363 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc494 : cleared 2 257 13595249883911605 13647651136339968 = true := end_clear _ _ _ 520 (by decide) (two_split fc495 fc496)

private theorem fc498 : twoRange 13912648713886195 13967517959847936 263 509 := wheel_test _ _ 263 509 1 2 54869245961741 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc497 : cleared 2 263 13912648713886195 13967517959847936 = true := end_clear _ _ _ 509 (by decide) fc498

private theorem fc500 : twoRange 14970644813801495 15033740704874496 283 476 := wheel_test _ _ 283 476 1 2 63095891073001 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc499 : cleared 2 283 14970644813801495 15033740704874496 = true := end_clear _ _ _ 476 (by decide) fc500

private theorem fc502 : twoRange 15499642863759145 15566852077387776 293 463 := wheel_test _ _ 293 463 1 2 67209213628631 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc501 : cleared 2 293 15499642863759145 15566852077387776 = true := end_clear _ _ _ 463 (by decide) fc502

private theorem fc504 : twoRange 16769238183657505 16846319371419648 317 437 := two_test _ _ 317 120 (by decide +kernel)

private theorem fc503 : cleared 2 317 16769238183657505 16846319371419648 = true := end_clear _ _ _ 437 (by decide) fc504

private theorem fc506 : twoRange 18356232333530455 18445653488959488 347 412 := two_test _ _ 347 65 (by decide +kernel)

private theorem fc505 : cleared 2 347 18356232333530455 18445653488959488 = true := end_clear _ _ _ 412 (by decide) fc506

private theorem fc508 : twoRange 18462031943521985 18552275763462144 349 411 := two_test _ _ 349 62 (by decide +kernel)

private theorem fc507 : cleared 2 349 18462031943521985 18552275763462144 = true := end_clear _ _ _ 411 (by decide) fc508

private theorem fc510 : twoRange 18673631163505045 18765520312467456 353 408 := two_test _ _ 353 55 (by decide +kernel)

private theorem fc509 : cleared 2 353 18673631163505045 18765520312467456 = true := end_clear _ _ _ 408 (by decide) fc510

private theorem fc512 : twoRange 18991029993479635 19085387135975424 359 404 := two_test _ _ 359 45 (by decide +kernel)

private theorem fc511 : cleared 2 359 18991029993479635 19085387135975424 = true := end_clear _ _ _ 404 (by decide) fc512

private theorem fc514 : twoRange 19414228433445755 19511876233986048 367 399 := two_test _ _ 367 32 (by decide +kernel)

private theorem fc513 : cleared 2 367 19414228433445755 19511876233986048 = true := end_clear _ _ _ 399 (by decide) fc514

private theorem fc516 : twoRange 19731627263420345 19831743057494016 373 396 := two_test _ _ 373 23 (by decide +kernel)

private theorem fc515 : cleared 2 373 19731627263420345 19831743057494016 = true := end_clear _ _ _ 396 (by decide) fc516

private theorem fc517 : cleared 2 383 20260625313377995 20364854430007296 = true := by decide +kernel

private theorem fc469 : cleared 3 107 52899804995765 53311137251328 = true := split_clear 1 107 52899804995765 53311137251328 [163, 167, 173, 179, 193, 199, 227, 233, 257, 263, 283, 293, 317, 347, 349, 353, 359, 367, 373, 383] (by decide +kernel) (cons_results fc470 (cons_results fc473 (cons_results fc476 (cons_results fc479 (cons_results fc482 (cons_results fc485 (cons_results fc488 (cons_results fc491 (cons_results fc494 (cons_results fc497 (cons_results fc499 (cons_results fc501 (cons_results fc503 (cons_results fc505 (cons_results fc507 (cons_results fc509 (cons_results fc511 (cons_results fc513 (cons_results fc515 (cons_results fc517 nil_results))))))))))))))))))))

private theorem fc520 : twoRange 8783839582801465 8799355258011648 163 567 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc521 : twoRange 8783839582801465 8799355258011648 567 1134 := wheel_test _ _ 567 1134 2 4 15515675210183 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc519 : cleared 2 163 8783839582801465 8799355258011648 = true := end_clear _ _ _ 1134 (by decide) (two_split fc520 fc521)

private theorem fc523 : twoRange 8999393928391685 9016623289073664 167 523 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc524 : twoRange 8999393928391685 9016623289073664 523 1046 := wheel_test _ _ 523 1046 2 3 17229360681979 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc522 : cleared 2 167 8999393928391685 9016623289073664 = true := end_clear _ _ _ 1046 (by decide) (two_split fc523 fc524)

private theorem fc526 : twoRange 9322725446777015 9342525335666688 173 471 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc527 : twoRange 9322725446777015 9342525335666688 471 943 := wheel_test _ _ 471 943 2 3 19799888889673 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc525 : cleared 2 173 9322725446777015 9342525335666688 = true := end_clear _ _ _ 943 (by decide) (two_split fc526 fc527)

private theorem fc529 : twoRange 9646056965162345 9668427382259712 179 432 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc530 : twoRange 9646056965162345 9668427382259712 432 864 := wheel_test _ _ 432 864 2 3 22370417097367 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc528 : cleared 2 179 9646056965162345 9668427382259712 = true := end_clear _ _ _ 864 (by decide) (two_split fc529 fc530)

private theorem fc532 : twoRange 10400497174728115 10428865490976768 193 367 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc533 : twoRange 10400497174728115 10428865490976768 367 735 := wheel_test _ _ 367 735 1 3 28368316248653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc531 : cleared 2 193 10400497174728115 10428865490976768 = true := end_clear _ _ _ 735 (by decide) (two_split fc532 fc533)

private theorem fc535 : twoRange 10723828693113445 10754767537569792 199 347 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc536 : twoRange 10723828693113445 10754767537569792 347 695 := wheel_test _ _ 347 695 1 3 30938844456347 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc534 : cleared 2 199 10723828693113445 10754767537569792 = true := end_clear _ _ _ 695 (by decide) (two_split fc535 fc536)

private theorem fc538 : twoRange 12232709112244985 12275643755003904 227 285 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc539 : twoRange 12232709112244985 12275643755003904 285 571 := wheel_test _ _ 285 571 1 2 42934642758919 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc537 : cleared 2 227 12232709112244985 12275643755003904 = true := end_clear _ _ _ 571 (by decide) (two_split fc538 fc539)

private theorem fc541 : twoRange 12556040630630315 12601545801596928 233 276 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc542 : twoRange 12556040630630315 12601545801596928 276 553 := wheel_test _ _ 276 553 1 2 45505170966613 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc540 : cleared 2 233 12556040630630315 12601545801596928 = true := end_clear _ _ _ 553 (by decide) (two_split fc541 fc542)

private theorem fc544 : twoRange 13849366704171635 13905153987969024 257 498 := wheel_test _ _ 257 498 1 2 55787283797389 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc543 : cleared 2 257 13849366704171635 13905153987969024 = true := end_clear _ _ _ 498 (by decide) fc544

private theorem fc546 : twoRange 14172698222556965 14231056034562048 263 487 := wheel_test _ _ 263 487 1 2 58357812005083 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc545 : cleared 2 263 14172698222556965 14231056034562048 = true := end_clear _ _ _ 487 (by decide) fc546

private theorem fc548 : twoRange 15250469950508065 15317396189872128 283 457 := wheel_test _ _ 283 457 1 2 66926239364063 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc547 : cleared 2 283 15250469950508065 15317396189872128 = true := end_clear _ _ _ 457 (by decide) fc548

private theorem fc550 : twoRange 15789355814483615 15860566267527168 293 445 := wheel_test _ _ 293 445 1 2 71210453043553 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc549 : cleared 2 293 15789355814483615 15860566267527168 = true := end_clear _ _ _ 445 (by decide) fc550

private theorem fc552 : twoRange 17082681888024935 17164174453899264 317 421 := two_test _ _ 317 104 (by decide +kernel)

private theorem fc551 : cleared 2 317 17082681888024935 17164174453899264 = true := end_clear _ _ _ 421 (by decide) fc552

private theorem fc554 : twoRange 18699339479951585 18793684686864384 347 398 := two_test _ _ 347 51 (by decide +kernel)

private theorem fc553 : cleared 2 347 18699339479951585 18793684686864384 = true := end_clear _ _ _ 398 (by decide) fc554

private theorem fc556 : twoRange 18807116652746695 18902318702395392 349 397 := two_test _ _ 349 48 (by decide +kernel)

private theorem fc555 : cleared 2 349 18807116652746695 18902318702395392 = true := end_clear _ _ _ 397 (by decide) fc556

private theorem fc558 : twoRange 19022670998336915 19119586733457408 353 394 := two_test _ _ 353 41 (by decide +kernel)

private theorem fc557 : cleared 2 353 19022670998336915 19119586733457408 = true := end_clear _ _ _ 394 (by decide) fc558

private theorem fc560 : twoRange 19346002516722245 19445488780050432 359 390 := two_test _ _ 359 31 (by decide +kernel)

private theorem fc559 : cleared 2 359 19346002516722245 19445488780050432 = true := end_clear _ _ _ 390 (by decide) fc560

private theorem fc562 : twoRange 19777111207902685 19880024842174464 367 386 := two_test _ _ 367 19 (by decide +kernel)

private theorem fc561 : cleared 2 367 19777111207902685 19880024842174464 = true := end_clear _ _ _ 386 (by decide) fc562

private theorem fc564 : twoRange 20100442726288015 20205926888767488 373 383 := two_test _ _ 373 10 (by decide +kernel)

private theorem fc563 : cleared 2 373 20100442726288015 20205926888767488 = true := end_clear _ _ _ 383 (by decide) fc564

private theorem fc518 : cleared 3 109 53888586397555 54317007765504 = true := split_clear 1 109 53888586397555 54317007765504 [163, 167, 173, 179, 193, 199, 227, 233, 257, 263, 283, 293, 317, 347, 349, 353, 359, 367, 373] (by decide +kernel) (cons_results fc519 (cons_results fc522 (cons_results fc525 (cons_results fc528 (cons_results fc531 (cons_results fc534 (cons_results fc537 (cons_results fc540 (cons_results fc543 (cons_results fc545 (cons_results fc547 (cons_results fc549 (cons_results fc551 (cons_results fc553 (cons_results fc555 (cons_results fc557 (cons_results fc559 (cons_results fc561 (cons_results fc563 nil_results)))))))))))))))))))

private theorem fc567 : twoRange 13457809269062795 13524934933610496 167 201 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc568 : twoRange 13457809269062795 13524934933610496 201 402 := wheel_test _ _ 201 402 0 2 67125664547701 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc566 : cleared 2 167 13457809269062795 13524934933610496 = true := end_clear _ _ _ 402 (by decide) (two_split fc567 fc568)

private theorem fc570 : twoRange 13941323374538105 14013788003500032 173 193 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc571 : twoRange 13941323374538105 14013788003500032 193 386 := wheel_test _ _ 193 386 0 2 72464628961927 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc569 : cleared 2 173 13941323374538105 14013788003500032 = true := end_clear _ _ _ 386 (by decide) (two_split fc570 fc571)

private theorem fc573 : twoRange 14424837480013415 14502641073389568 179 186 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc574 : twoRange 14424837480013415 14502641073389568 186 372 := wheel_test _ _ 186 372 0 2 77803593376153 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc572 : cleared 2 179 14424837480013415 14502641073389568 = true := end_clear _ _ _ 372 (by decide) (two_split fc573 fc574)

private theorem fc576 : twoRange 15553037059455805 15643298236465152 193 346 := wheel_test _ _ 193 346 0 2 90261177009347 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc575 : cleared 2 193 15553037059455805 15643298236465152 = true := end_clear _ _ _ 346 (by decide) fc576

private theorem fc578 : twoRange 16036551164931115 16132151306354688 199 337 := two_test _ _ 199 138 (by decide +kernel)

private theorem fc577 : cleared 2 199 16036551164931115 16132151306354688 = true := end_clear _ _ _ 337 (by decide) fc578

private theorem fc580 : twoRange 18292950323815895 18413465632505856 227 305 := two_test _ _ 227 78 (by decide +kernel)

private theorem fc579 : cleared 2 227 18292950323815895 18413465632505856 = true := end_clear _ _ _ 305 (by decide) fc580

private theorem fc582 : twoRange 18776464429291205 18902318702395392 233 300 := two_test _ _ 233 67 (by decide +kernel)

private theorem fc581 : cleared 2 233 18776464429291205 18902318702395392 = true := end_clear _ _ _ 300 (by decide) fc582

private theorem fc584 : twoRange 20710520851192445 20857730981953536 257 283 := two_test _ _ 257 26 (by decide +kernel)

private theorem fc583 : cleared 2 257 20710520851192445 20857730981953536 = true := end_clear _ _ _ 283 (by decide) fc584

private theorem fc586 : twoRange 21194034956667755 21346584051843072 263 279 := two_test _ _ 263 16 (by decide +kernel)

private theorem fc585 : cleared 2 263 21194034956667755 21346584051843072 = true := end_clear _ _ _ 279 (by decide) fc586

private theorem fc565 : cleared 3 163 80585684245885 81475511648256 = true := split_clear 1 163 80585684245885 81475511648256 [167, 173, 179, 193, 199, 227, 233, 257, 263] (by decide +kernel) (cons_results fc566 (cons_results fc569 (cons_results fc572 (cons_results fc575 (cons_results fc577 (cons_results fc579 (cons_results fc581 (cons_results fc583 (cons_results fc585 nil_results)))))))))

private theorem fc589 : twoRange 14283441739557445 14359807460376576 173 188 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc590 : twoRange 14283441739557445 14359807460376576 188 376 := wheel_test _ _ 188 376 0 2 76365720819131 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc588 : cleared 2 173 14283441739557445 14359807460376576 = true := end_clear _ _ _ 376 (by decide) (two_split fc589 fc590)

private theorem fc592 : twoRange 14778821221854235 14860730976436224 179 181 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc593 : twoRange 14778821221854235 14860730976436224 181 362 := wheel_test _ _ 181 362 0 2 81909754581989 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc591 : cleared 2 179 14778821221854235 14860730976436224 = true := end_clear _ _ _ 362 (by decide) (two_split fc592 fc593)

private theorem fc595 : twoRange 15934706680546745 16029552513908736 193 338 := wheel_test _ _ 193 338 0 2 94845833361991 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc594 : cleared 2 193 15934706680546745 16029552513908736 = true := end_clear _ _ _ 338 (by decide) fc595

private theorem fc597 : twoRange 16430086162843535 16530476029968384 199 329 := two_test _ _ 199 130 (by decide +kernel)

private theorem fc596 : cleared 2 199 16430086162843535 16530476029968384 = true := end_clear _ _ _ 329 (by decide) fc597

private theorem fc599 : twoRange 18741857080228555 18868119104913408 227 298 := two_test _ _ 227 71 (by decide +kernel)

private theorem fc598 : cleared 2 227 18741857080228555 18868119104913408 = true := end_clear _ _ _ 298 (by decide) fc599

private theorem fc601 : twoRange 19237236562525345 19369042620973056 233 293 := two_test _ _ 233 60 (by decide +kernel)

private theorem fc600 : cleared 2 233 19237236562525345 19369042620973056 = true := end_clear _ _ _ 293 (by decide) fc601

private theorem fc603 : twoRange 21218754491712505 21372736685211648 257 277 := two_test _ _ 257 20 (by decide +kernel)

private theorem fc602 : cleared 2 257 21218754491712505 21372736685211648 = true := end_clear _ _ _ 277 (by decide) fc603

private theorem fc605 : twoRange 21714133974009295 21873660201271296 263 274 := two_test _ _ 263 11 (by decide +kernel)

private theorem fc604 : cleared 2 263 21714133974009295 21873660201271296 = true := end_clear _ _ _ 274 (by decide) fc605

private theorem fc587 : cleared 3 167 82563247049465 83487252676608 = true := split_clear 1 167 82563247049465 83487252676608 [173, 179, 193, 199, 227, 233, 257, 263] (by decide +kernel) (cons_results fc588 (cons_results fc591 (cons_results fc594 (cons_results fc596 (cons_results fc598 (cons_results fc600 (cons_results fc602 (cons_results fc604 nil_results))))))))

private theorem fc608 : twoRange 15309796834615465 15397865831006208 179 349 := wheel_test _ _ 179 349 0 2 88068996390743 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc607 : cleared 2 179 15309796834615465 15397865831006208 = true := end_clear _ _ _ 349 (by decide) fc608

private theorem fc610 : twoRange 16507211112183155 16608933930074112 193 326 := two_test _ _ 193 133 (by decide +kernel)

private theorem fc609 : cleared 2 193 16507211112183155 16608933930074112 = true := end_clear _ _ _ 326 (by decide) fc610

private theorem fc612 : twoRange 17020388659712165 17127963115388928 199 318 := two_test _ _ 199 119 (by decide +kernel)

private theorem fc611 : cleared 2 199 17020388659712165 17127963115388928 = true := end_clear _ _ _ 318 (by decide) fc612

private theorem fc614 : twoRange 19415217214847545 19550099313524736 227 289 := two_test _ _ 227 62 (by decide +kernel)

private theorem fc613 : cleared 2 227 19415217214847545 19550099313524736 = true := end_clear _ _ _ 289 (by decide) fc614

private theorem fc616 : twoRange 19928394762376555 20069128498839552 233 285 := two_test _ _ 233 52 (by decide +kernel)

private theorem fc615 : cleared 2 233 19928394762376555 20069128498839552 = true := end_clear _ _ _ 285 (by decide) fc616

private theorem fc618 : twoRange 21981104952492595 22145245240098816 257 269 := two_test _ _ 257 12 (by decide +kernel)

private theorem fc617 : cleared 2 257 21981104952492595 22145245240098816 = true := end_clear _ _ _ 269 (by decide) fc618

private theorem fc619 : cleared 2 263 22494282500021605 22664274425413632 = true := by decide +kernel

private theorem fc606 : cleared 3 173 85529591254835 86504864219136 = true := split_clear 1 173 85529591254835 86504864219136 [179, 193, 199, 227, 233, 257, 263] (by decide +kernel) (cons_results fc607 (cons_results fc609 (cons_results fc611 (cons_results fc613 (cons_results fc615 (cons_results fc617 (cons_results fc619 nil_results)))))))

private theorem fc622 : twoRange 17079715543819565 17188315346239488 193 316 := two_test _ _ 193 123 (by decide +kernel)

private theorem fc621 : cleared 2 193 17079715543819565 17188315346239488 = true := end_clear _ _ _ 316 (by decide) fc622

private theorem fc624 : twoRange 17610691156580795 17725450200809472 199 308 := two_test _ _ 199 109 (by decide +kernel)

private theorem fc623 : cleared 2 199 17610691156580795 17725450200809472 = true := end_clear _ _ _ 308 (by decide) fc624

private theorem fc626 : twoRange 20088577349466535 20232079522136064 227 281 := two_test _ _ 227 54 (by decide +kernel)

private theorem fc625 : cleared 2 227 20088577349466535 20232079522136064 = true := end_clear _ _ _ 281 (by decide) fc626

private theorem fc628 : twoRange 20619552962227765 20769214376706048 233 277 := two_test _ _ 233 44 (by decide +kernel)

private theorem fc627 : cleared 2 233 20619552962227765 20769214376706048 = true := end_clear _ _ _ 277 (by decide) fc628

private theorem fc629 : cleared 2 257 22743455413272685 22917753794985984 = true := by decide +kernel

private theorem fc620 : cleared 3 179 88495935460205 89522475761664 = true := split_clear 1 179 88495935460205 89522475761664 [193, 199, 227, 233, 257] (by decide +kernel) (cons_results fc621 (cons_results fc623 (cons_results fc625 (cons_results fc627 (cons_results fc629 nil_results)))))

private theorem fc630 : cleared 3 193 95417405272735 96563569360896 = true := by decide +kernel

private theorem fc631 : cleared 3 199 98383749478105 99581180903424 = true := by decide +kernel

private theorem fc632 : cleared 3 227 112226689103165 113663368101888 = true := by decide +kernel

private theorem fc633 : cleared 3 233 115193033308535 116680979644416 = true := by decide +kernel

private theorem fc152 : cleared 4 67 494390700895 502935257088 = true := split_clear 2 67 494390700895 502935257088 [73, 83, 89, 97, 107, 109, 163, 167, 173, 179, 193, 199, 227, 233] (by decide +kernel) (cons_results fc153 (cons_results fc264 (cons_results fc339 (cons_results fc411 (cons_results fc469 (cons_results fc518 (cons_results fc565 (cons_results fc587 (cons_results fc606 (cons_results fc620 (cons_results fc630 (cons_results fc631 (cons_results fc632 (cons_results fc633 nil_results))))))))))))))

private theorem fc637 : twoRange 7287591952922645 7288354860171264 163 9553 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc638 : twoRange 7287591952922645 7288354860171264 9553 12493 := wheel_test _ _ 9553 12493 45 15 762907248619 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc639 : twoRange 7287591952922645 7288354860171264 12493 15433 := wheel_test _ _ 12493 15433 59 15 762907248619 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc640 : twoRange 7287591952922645 7288354860171264 15433 18373 := wheel_test _ _ 15433 18373 73 15 762907248619 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc641 : twoRange 7287591952922645 7288354860171264 18373 19106 := wheel_test _ _ 18373 19106 87 4 762907248619 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc636 : cleared 2 163 7287591952922645 7288354860171264 = true := end_clear _ _ _ 19106 (by decide) (two_split (two_split fc637 fc638) (two_split fc639 (two_split fc640 fc641)))

private theorem fc643 : twoRange 7734683483776795 7738253308329984 173 2167 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc644 : twoRange 7734683483776795 7738253308329984 2167 4335 := wheel_test _ _ 2167 4335 10 11 3569824553189 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc642 : cleared 2 173 7734683483776795 7738253308329984 = true := end_clear _ _ _ 4335 (by decide) (two_split fc643 fc644)

private theorem fc646 : twoRange 8002938402289285 8008192377225216 179 1524 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc647 : twoRange 8002938402289285 8008192377225216 1524 3048 := wheel_test _ _ 1524 3048 7 8 5253974935931 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc645 : cleared 2 179 8002938402289285 8008192377225216 = true := end_clear _ _ _ 3048 (by decide) (two_split fc646 fc647)

private theorem fc649 : twoRange 8628866545485095 8638050204647424 193 940 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc650 : twoRange 8628866545485095 8638050204647424 940 1881 := wheel_test _ _ 940 1881 4 5 9183659162329 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc648 : cleared 2 193 8628866545485095 8638050204647424 = true := end_clear _ _ _ 1881 (by decide) (two_split fc649 fc650)

private theorem fc652 : twoRange 8897121463997585 8907989273542656 199 819 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc653 : twoRange 8897121463997585 8907989273542656 819 1639 := wheel_test _ _ 819 1639 3 5 10867809545071 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc651 : cleared 2 199 8897121463997585 8907989273542656 = true := end_clear _ _ _ 1639 (by decide) (two_split fc652 fc653)

private theorem fc655 : twoRange 10148977750389205 10167704928387072 227 542 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc656 : twoRange 10148977750389205 10167704928387072 542 1085 := wheel_test _ _ 542 1085 2 4 18727177997867 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc654 : cleared 2 227 10148977750389205 10167704928387072 = true := end_clear _ _ _ 1085 (by decide) (two_split fc655 fc656)

private theorem fc658 : twoRange 10417232668901695 10437643997282304 233 511 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc659 : twoRange 10417232668901695 10437643997282304 511 1022 := wheel_test _ _ 511 1022 2 3 20411328380609 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc657 : cleared 2 233 10417232668901695 10437643997282304 = true := end_clear _ _ _ 1022 (by decide) (two_split fc658 fc659)

private theorem fc661 : twoRange 11490252342951655 11517400272863232 257 424 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc662 : twoRange 11490252342951655 11517400272863232 424 848 := wheel_test _ _ 424 848 2 3 27147929911577 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc660 : cleared 2 257 11490252342951655 11517400272863232 = true := end_clear _ _ _ 848 (by decide) (two_split fc661 fc662)

private theorem fc664 : twoRange 11758507261464145 11787339341758464 263 408 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc665 : twoRange 11758507261464145 11787339341758464 408 817 := wheel_test _ _ 408 817 1 3 28832080294319 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc663 : cleared 2 263 11758507261464145 11787339341758464 = true := end_clear _ _ _ 817 (by decide) (two_split fc664 fc665)

private theorem fc667 : twoRange 12026762179976635 12057278410653696 269 395 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc668 : twoRange 12026762179976635 12057278410653696 395 790 := wheel_test _ _ 395 790 1 3 30516230677061 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc666 : cleared 2 269 12026762179976635 12057278410653696 = true := end_clear _ _ _ 790 (by decide) (two_split fc667 fc668)

private theorem fc670 : twoRange 12652690323172445 12687136238075904 283 368 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc671 : twoRange 12652690323172445 12687136238075904 368 736 := wheel_test _ _ 368 736 1 3 34445914903459 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc669 : cleared 2 283 12652690323172445 12687136238075904 = true := end_clear _ _ _ 736 (by decide) (two_split fc670 fc671)

private theorem fc673 : twoRange 14172801528076555 14216790961815552 317 323 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc674 : twoRange 14172801528076555 14216790961815552 323 646 := wheel_test _ _ 323 646 1 3 43989433738997 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc672 : cleared 2 317 14172801528076555 14216790961815552 = true := end_clear _ _ _ 646 (by decide) (two_split fc673 fc674)

private theorem fc676 : twoRange 15514076120639005 15566486306291712 347 594 := wheel_test _ _ 347 594 1 2 52410185652707 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc675 : cleared 2 347 15514076120639005 15566486306291712 = true := end_clear _ _ _ 594 (by decide) fc676

private theorem fc678 : twoRange 15603494426809835 15656465995923456 349 591 := wheel_test _ _ 349 591 1 2 52971569113621 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc677 : cleared 2 349 15603494426809835 15656465995923456 = true := end_clear _ _ _ 591 (by decide) fc678

private theorem fc680 : twoRange 15782331039151495 15836425375186944 353 585 := wheel_test _ _ 353 585 1 2 54094336035449 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc679 : cleared 2 353 15782331039151495 15836425375186944 = true := end_clear _ _ _ 585 (by decide) fc680

private theorem fc682 : twoRange 16050585957663985 16106364444082176 359 577 := wheel_test _ _ 359 577 1 2 55778486418191 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc681 : cleared 2 359 16050585957663985 16106364444082176 = true := end_clear _ _ _ 577 (by decide) fc682

private theorem fc684 : twoRange 16408259182347305 16466283202609152 367 567 := wheel_test _ _ 367 567 1 2 58024020261847 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc683 : cleared 2 367 16408259182347305 16466283202609152 = true := end_clear _ _ _ 567 (by decide) fc684

private theorem fc686 : twoRange 16676514100859795 16736222271504384 373 560 := wheel_test _ _ 373 560 1 2 59708170644589 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc685 : cleared 2 373 16676514100859795 16736222271504384 = true := end_clear _ _ _ 560 (by decide) fc686

private theorem fc688 : twoRange 17123605631713945 17186120719663104 383 549 := wheel_test _ _ 383 549 1 2 62515087949159 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc687 : cleared 2 383 17123605631713945 17186120719663104 = true := end_clear _ _ _ 549 (by decide) fc688

private theorem fc690 : twoRange 17391860550226435 17456059788558336 389 543 := wheel_test _ _ 389 543 1 2 64199238331901 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc689 : cleared 2 389 17391860550226435 17456059788558336 = true := end_clear _ _ _ 543 (by decide) fc690

private theorem fc692 : twoRange 17749533774909755 17815978547085312 397 536 := two_test _ _ 397 139 (by decide +kernel)

private theorem fc691 : cleared 2 397 17749533774909755 17815978547085312 = true := end_clear _ _ _ 536 (by decide) fc692

private theorem fc694 : twoRange 19359063285984695 19435612960456704 433 507 := two_test _ _ 433 74 (by decide +kernel)

private theorem fc693 : cleared 2 433 19359063285984695 19435612960456704 = true := end_clear _ _ _ 507 (by decide) fc694

private theorem fc696 : twoRange 20879174490888805 20965267684196352 467 487 := two_test _ _ 467 20 (by decide +kernel)

private theorem fc695 : cleared 2 467 20879174490888805 20965267684196352 = true := end_clear _ _ _ 487 (by decide) fc696

private theorem fc697 : cleared 2 479 21415684327913785 21505145821986816 = true := by decide +kernel

private theorem fc635 : cleared 3 83 44709153085415 44989844815872 = true := split_clear 1 83 44709153085415 44989844815872 [163, 173, 179, 193, 199, 227, 233, 257, 263, 269, 283, 317, 347, 349, 353, 359, 367, 373, 383, 389, 397, 433, 467, 479] (by decide +kernel) (cons_results fc636 (cons_results fc642 (cons_results fc645 (cons_results fc648 (cons_results fc651 (cons_results fc654 (cons_results fc657 (cons_results fc660 (cons_results fc663 (cons_results fc666 (cons_results fc669 (cons_results fc672 (cons_results fc675 (cons_results fc677 (cons_results fc679 (cons_results fc681 (cons_results fc683 (cons_results fc685 (cons_results fc687 (cons_results fc689 (cons_results fc691 (cons_results fc693 (cons_results fc695 (cons_results fc697 nil_results))))))))))))))))))))))))

private theorem fc700 : twoRange 7814405829037535 7821649118232576 163 1079 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc701 : twoRange 7814405829037535 7821649118232576 1079 2159 := wheel_test _ _ 1079 2159 5 6 7243289195041 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc699 : cleared 2 163 7814405829037535 7821649118232576 = true := end_clear _ _ _ 2159 (by decide) (two_split fc700 fc701)

private theorem fc703 : twoRange 8006170389259315 8014776256954368 167 931 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc704 : twoRange 8006170389259315 8014776256954368 931 1862 := wheel_test _ _ 931 1862 4 5 8605867695053 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc702 : cleared 2 167 8006170389259315 8014776256954368 = true := end_clear _ _ _ 1862 (by decide) (two_split fc703 fc704)

private theorem fc706 : twoRange 8293817229591985 8304466965037056 173 779 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc707 : twoRange 8293817229591985 8304466965037056 779 1559 := wheel_test _ _ 779 1559 3 5 10649735445071 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc705 : cleared 2 173 8293817229591985 8304466965037056 = true := end_clear _ _ _ 1559 (by decide) (two_split fc706 fc707)

private theorem fc709 : twoRange 9252640030700885 9270102658646016 193 530 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc710 : twoRange 9252640030700885 9270102658646016 530 1061 := wheel_test _ _ 530 1061 2 4 17462627945131 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc708 : cleared 2 193 9252640030700885 9270102658646016 = true := end_clear _ _ _ 1061 (by decide) (two_split fc709 fc710)

private theorem fc712 : twoRange 9540286871033555 9559793366728704 199 490 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc713 : twoRange 9540286871033555 9559793366728704 490 980 := wheel_test _ _ 490 980 2 3 19506495695149 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc711 : cleared 2 199 9540286871033555 9559793366728704 = true := end_clear _ _ _ 980 (by decide) (two_split fc712 fc713)

private theorem fc715 : twoRange 10882638792586015 10911683337781248 227 375 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc716 : twoRange 10882638792586015 10911683337781248 375 751 := wheel_test _ _ 375 751 1 3 29044545195233 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc714 : cleared 2 227 10882638792586015 10911683337781248 = true := end_clear _ _ _ 751 (by decide) (two_split fc715 fc716)

private theorem fc718 : twoRange 11170285632918685 11201374045863936 233 360 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc719 : twoRange 11170285632918685 11201374045863936 360 720 := wheel_test _ _ 360 720 1 3 31088412945251 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc717 : cleared 2 233 11170285632918685 11201374045863936 = true := end_clear _ _ _ 720 (by decide) (two_split fc718 fc719)

private theorem fc721 : twoRange 12320872994249365 12360136878194688 257 314 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc722 : twoRange 12320872994249365 12360136878194688 314 629 := wheel_test _ _ 314 629 1 2 39263883945323 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc720 : cleared 2 257 12320872994249365 12360136878194688 = true := end_clear _ _ _ 629 (by decide) (two_split fc721 fc722)

private theorem fc724 : twoRange 12608519834582035 12649827586277376 263 306 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc725 : twoRange 12608519834582035 12649827586277376 306 612 := wheel_test _ _ 306 612 1 2 41307751695341 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc723 : cleared 2 263 12608519834582035 12649827586277376 = true := end_clear _ _ _ 612 (by decide) (two_split fc724 fc725)

private theorem fc727 : twoRange 12896166674914705 12939518294360064 269 298 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc728 : twoRange 12896166674914705 12939518294360064 298 596 := wheel_test _ _ 298 596 1 2 43351619445359 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc726 : cleared 2 269 12896166674914705 12939518294360064 = true := end_clear _ _ _ 596 (by decide) (two_split fc727 fc728)

private theorem fc730 : twoRange 13567342635690935 13615463279886336 283 565 := wheel_test _ _ 283 565 1 2 48120644195401 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc729 : cleared 2 283 13567342635690935 13615463279886336 = true := end_clear _ _ _ 565 (by decide) fc730

private theorem fc732 : twoRange 15197341397576065 15257043959021568 317 511 := wheel_test _ _ 317 511 1 2 59702561445503 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc731 : cleared 2 317 15197341397576065 15257043959021568 = true := end_clear _ _ _ 511 (by decide) fc732

private theorem fc734 : twoRange 16635575599239415 16705497499435008 347 477 := two_test _ _ 347 130 (by decide +kernel)

private theorem fc733 : cleared 2 347 16635575599239415 16705497499435008 = true := end_clear _ _ _ 477 (by decide) fc734

private theorem fc736 : twoRange 16731457879350305 16802061068795904 349 475 := two_test _ _ 349 126 (by decide +kernel)

private theorem fc735 : cleared 2 349 16731457879350305 16802061068795904 = true := end_clear _ _ _ 475 (by decide) fc736

private theorem fc738 : twoRange 16923222439572085 16995188207517696 353 472 := two_test _ _ 353 119 (by decide +kernel)

private theorem fc737 : cleared 2 353 16923222439572085 16995188207517696 = true := end_clear _ _ _ 472 (by decide) fc738

private theorem fc740 : twoRange 17210869279904755 17284878915600384 359 467 := two_test _ _ 359 108 (by decide +kernel)

private theorem fc739 : cleared 2 359 17210869279904755 17284878915600384 = true := end_clear _ _ _ 467 (by decide) fc740

private theorem fc742 : twoRange 17594398400348315 17671133193043968 367 460 := two_test _ _ 367 93 (by decide +kernel)

private theorem fc741 : cleared 2 367 17594398400348315 17671133193043968 = true := end_clear _ _ _ 460 (by decide) fc742

private theorem fc744 : twoRange 17882045240680985 17960823901126656 373 455 := two_test _ _ 373 82 (by decide +kernel)

private theorem fc743 : cleared 2 373 17882045240680985 17960823901126656 = true := end_clear _ _ _ 455 (by decide) fc744

private theorem fc746 : twoRange 18361456641235435 18443641747931136 383 448 := two_test _ _ 383 65 (by decide +kernel)

private theorem fc745 : cleared 2 383 18361456641235435 18443641747931136 = true := end_clear _ _ _ 448 (by decide) fc746

private theorem fc748 : twoRange 18649103481568105 18733332456013824 389 444 := two_test _ _ 389 55 (by decide +kernel)

private theorem fc747 : cleared 2 389 18649103481568105 18733332456013824 = true := end_clear _ _ _ 444 (by decide) fc748

private theorem fc750 : twoRange 19032632602011665 19119586733457408 397 439 := two_test _ _ 397 42 (by decide +kernel)

private theorem fc749 : cleared 2 397 19032632602011665 19119586733457408 = true := end_clear _ _ _ 439 (by decide) fc750

private theorem fc698 : cleared 3 89 47941140055445 48281784680448 = true := split_clear 1 89 47941140055445 48281784680448 [163, 167, 173, 193, 199, 227, 233, 257, 263, 269, 283, 317, 347, 349, 353, 359, 367, 373, 383, 389, 397] (by decide +kernel) (cons_results fc699 (cons_results fc702 (cons_results fc705 (cons_results fc708 (cons_results fc711 (cons_results fc714 (cons_results fc717 (cons_results fc720 (cons_results fc723 (cons_results fc726 (cons_results fc729 (cons_results fc731 (cons_results fc733 (cons_results fc735 (cons_results fc737 (cons_results fc739 (cons_results fc741 (cons_results fc743 (cons_results fc745 (cons_results fc747 (cons_results fc749 nil_results)))))))))))))))))))))

private theorem fc753 : twoRange 8516824330524055 8532708128980992 163 537 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc754 : twoRange 8516824330524055 8532708128980992 537 1074 := wheel_test _ _ 537 1074 2 4 15883798456937 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc752 : cleared 2 163 8516824330524055 8532708128980992 = true := end_clear _ _ _ 1074 (by decide) (two_split fc753 fc754)

private theorem fc756 : twoRange 8725826154585995 8743392280313856 167 497 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc757 : twoRange 8725826154585995 8743392280313856 497 995 := wheel_test _ _ 497 995 2 3 17566125727861 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc755 : cleared 2 167 8725826154585995 8743392280313856 = true := end_clear _ _ _ 995 (by decide) (two_split fc756 fc757)

private theorem fc759 : twoRange 9039328890678905 9059418507313152 173 450 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc760 : twoRange 9039328890678905 9059418507313152 450 901 := wheel_test _ _ 450 901 2 3 20089616634247 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc758 : cleared 2 173 9039328890678905 9059418507313152 = true := end_clear _ _ _ 901 (by decide) (two_split fc759 fc760)

private theorem fc762 : twoRange 9352831626771815 9375444734312448 179 414 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc763 : twoRange 9352831626771815 9375444734312448 414 829 := wheel_test _ _ 414 829 1 3 22613107540633 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc761 : cleared 2 179 9352831626771815 9375444734312448 = true := end_clear _ _ _ 829 (by decide) (two_split fc762 fc763)

private theorem fc765 : twoRange 10084338010988605 10112839263977472 193 354 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc766 : twoRange 10084338010988605 10112839263977472 354 709 := wheel_test _ _ 354 709 1 3 28501252988867 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc764 : cleared 2 193 10084338010988605 10112839263977472 = true := end_clear _ _ _ 709 (by decide) (two_split fc765 fc766)

private theorem fc768 : twoRange 10397840747081515 10428865490976768 199 336 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc769 : twoRange 10397840747081515 10428865490976768 336 672 := wheel_test _ _ 336 672 1 3 31024743895253 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc767 : cleared 2 199 10397840747081515 10428865490976768 = true := end_clear _ _ _ 672 (by decide) (two_split fc768 fc769)

private theorem fc771 : twoRange 11860853515515095 11903654550306816 227 278 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc772 : twoRange 11860853515515095 11903654550306816 278 556 := wheel_test _ _ 278 556 1 2 42801034791721 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc770 : cleared 2 227 11860853515515095 11903654550306816 = true := end_clear _ _ _ 556 (by decide) (two_split fc771 fc772)

private theorem fc774 : twoRange 12174356251608005 12219680777306112 233 269 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc775 : twoRange 12174356251608005 12219680777306112 269 539 := wheel_test _ _ 269 539 1 2 45324525698107 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc773 : cleared 2 233 12174356251608005 12219680777306112 = true := end_clear _ _ _ 539 (by decide) (two_split fc774 fc775)

private theorem fc777 : twoRange 13428367195979645 13483785685303296 257 486 := wheel_test _ _ 257 486 1 2 55418489323651 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc776 : cleared 2 257 13428367195979645 13483785685303296 = true := end_clear _ _ _ 486 (by decide) fc777

private theorem fc779 : twoRange 13741869932072555 13799811912302592 263 476 := wheel_test _ _ 263 476 1 2 57941980230037 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc778 : cleared 2 263 13741869932072555 13799811912302592 = true := end_clear _ _ _ 476 (by decide) fc779

private theorem fc781 : twoRange 14055372668165465 14115838139301888 269 466 := wheel_test _ _ 269 466 1 2 60465471136423 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc780 : cleared 2 269 14055372668165465 14115838139301888 = true := end_clear _ _ _ 466 (by decide) fc781

private theorem fc783 : twoRange 14786879052382255 14853232668966912 283 447 := wheel_test _ _ 283 447 1 2 66353616584657 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc782 : cleared 2 283 14786879052382255 14853232668966912 = true := end_clear _ _ _ 447 (by decide) fc783

private theorem fc785 : twoRange 16563394556908745 16644047955296256 317 412 := two_test _ _ 317 95 (by decide +kernel)

private theorem fc784 : cleared 2 317 16563394556908745 16644047955296256 = true := end_clear _ _ _ 412 (by decide) fc785

private theorem fc787 : twoRange 18130908237373295 18224179090292736 347 390 := two_test _ _ 347 43 (by decide +kernel)

private theorem fc786 : cleared 2 347 18130908237373295 18224179090292736 = true := end_clear _ _ _ 390 (by decide) fc787

private theorem fc789 : twoRange 18235409149404265 18329521165959168 349 389 := two_test _ _ 349 40 (by decide +kernel)

private theorem fc788 : cleared 2 349 18235409149404265 18329521165959168 = true := end_clear _ _ _ 389 (by decide) fc789

private theorem fc791 : twoRange 18444410973466205 18540205317292032 353 387 := two_test _ _ 353 34 (by decide +kernel)

private theorem fc790 : cleared 2 353 18444410973466205 18540205317292032 = true := end_clear _ _ _ 387 (by decide) fc791

private theorem fc793 : twoRange 18757913709559115 18856231544291328 359 383 := two_test _ _ 359 24 (by decide +kernel)

private theorem fc792 : cleared 2 359 18757913709559115 18856231544291328 = true := end_clear _ _ _ 383 (by decide) fc793

private theorem fc795 : twoRange 19175917357682995 19277599846957056 367 379 := two_test _ _ 367 12 (by decide +kernel)

private theorem fc794 : cleared 2 367 19175917357682995 19277599846957056 = true := end_clear _ _ _ 379 (by decide) fc795

private theorem fc796 : cleared 2 373 19489420093775905 19593626073956352 = true := by decide +kernel

private theorem fc751 : cleared 3 97 52250456015485 52671037833216 = true := split_clear 1 97 52250456015485 52671037833216 [163, 167, 173, 179, 193, 199, 227, 233, 257, 263, 269, 283, 317, 347, 349, 353, 359, 367, 373] (by decide +kernel) (cons_results fc752 (cons_results fc755 (cons_results fc758 (cons_results fc761 (cons_results fc764 (cons_results fc767 (cons_results fc770 (cons_results fc773 (cons_results fc776 (cons_results fc778 (cons_results fc780 (cons_results fc782 (cons_results fc784 (cons_results fc786 (cons_results fc788 (cons_results fc790 (cons_results fc792 (cons_results fc794 (cons_results fc796 nil_results)))))))))))))))))))

private theorem fc799 : twoRange 9394847457382205 9421531892416512 163 353 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc800 : twoRange 9394847457382205 9421531892416512 353 706 := wheel_test _ _ 353 706 1 3 26684435034307 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc798 : cleared 2 163 9394847457382205 9421531892416512 = true := end_clear _ _ _ 706 (by decide) (two_split fc799 fc800)

private theorem fc802 : twoRange 9625395861244345 9654162309513216 167 335 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc803 : twoRange 9625395861244345 9654162309513216 335 671 := wheel_test _ _ 335 671 1 3 28766448268871 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc801 : cleared 2 167 9625395861244345 9654162309513216 = true := end_clear _ _ _ 671 (by decide) (two_split fc802 fc803)

private theorem fc805 : twoRange 9971218467037555 10003107935158272 173 313 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc806 : twoRange 9971218467037555 10003107935158272 313 627 := wheel_test _ _ 313 627 1 2 31889468120717 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc804 : cleared 2 173 9971218467037555 10003107935158272 = true := end_clear _ _ _ 627 (by decide) (two_split fc805 fc806)

private theorem fc808 : twoRange 10317041072830765 10352053560803328 179 295 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc809 : twoRange 10317041072830765 10352053560803328 295 591 := wheel_test _ _ 295 591 1 2 35012487972563 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc807 : cleared 2 179 10317041072830765 10352053560803328 = true := end_clear _ _ _ 591 (by decide) (two_split fc808 fc809)

private theorem fc811 : twoRange 11123960486348255 11166260020641792 193 263 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc812 : twoRange 11123960486348255 11166260020641792 263 527 := wheel_test _ _ 263 527 1 2 42299534293537 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc810 : cleared 2 193 11123960486348255 11166260020641792 = true := end_clear _ _ _ 527 (by decide) (two_split fc811 fc812)

private theorem fc814 : twoRange 11469783092141465 11515205646286848 199 253 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc815 : twoRange 11469783092141465 11515205646286848 253 507 := wheel_test _ _ 253 507 1 2 45422554145383 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc813 : cleared 2 199 11469783092141465 11515205646286848 = true := end_clear _ _ _ 507 (by decide) (two_split fc814 fc815)

private theorem fc817 : twoRange 13083621919176445 13143618565963776 227 438 := wheel_test _ _ 227 438 1 2 59996646787331 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc816 : cleared 2 227 13083621919176445 13143618565963776 = true := end_clear _ _ _ 438 (by decide) fc817

private theorem fc819 : twoRange 13429444524969655 13492564191608832 233 427 := wheel_test _ _ 233 427 1 2 63119666639177 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc818 : cleared 2 233 13429444524969655 13492564191608832 = true := end_clear _ _ _ 427 (by decide) fc819

private theorem fc821 : twoRange 14812734948142495 14888346694189056 257 393 := two_test _ _ 257 136 (by decide +kernel)

private theorem fc820 : cleared 2 257 14812734948142495 14888346694189056 = true := end_clear _ _ _ 393 (by decide) fc821

private theorem fc823 : twoRange 15158557553935705 15237292319834112 263 387 := two_test _ _ 263 124 (by decide +kernel)

private theorem fc822 : cleared 2 263 15158557553935705 15237292319834112 = true := end_clear _ _ _ 387 (by decide) fc823

private theorem fc825 : twoRange 15504380159728915 15586237945479168 269 380 := two_test _ _ 269 111 (by decide +kernel)

private theorem fc824 : cleared 2 269 15504380159728915 15586237945479168 = true := end_clear _ _ _ 380 (by decide) fc825

private theorem fc827 : twoRange 16311299573246405 16400444405317632 283 367 := two_test _ _ 283 84 (by decide +kernel)

private theorem fc826 : cleared 2 283 16311299573246405 16400444405317632 = true := end_clear _ _ _ 367 (by decide) fc827

private theorem fc829 : twoRange 18270961006074595 18377802950639616 317 344 := two_test _ _ 317 27 (by decide +kernel)

private theorem fc828 : cleared 2 317 18270961006074595 18377802950639616 = true := end_clear _ _ _ 344 (by decide) fc829

private theorem fc797 : cleared 3 107 57637100965535 58157604274176 = true := split_clear 1 107 57637100965535 58157604274176 [163, 167, 173, 179, 193, 199, 227, 233, 257, 263, 269, 283, 317] (by decide +kernel) (cons_results fc798 (cons_results fc801 (cons_results fc804 (cons_results fc807 (cons_results fc810 (cons_results fc813 (cons_results fc816 (cons_results fc818 (cons_results fc820 (cons_results fc822 (cons_results fc824 (cons_results fc826 (cons_results fc828 nil_results)))))))))))))

private theorem fc832 : twoRange 9570452082753835 9599296645103616 163 332 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc833 : twoRange 9570452082753835 9599296645103616 332 665 := wheel_test _ _ 332 665 1 3 28844562349781 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc831 : cleared 2 163 9570452082753835 9599296645103616 = true := end_clear _ _ _ 665 (by decide) (two_split fc832 fc833)

private theorem fc835 : twoRange 9805309802576015 9836316315353088 167 317 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc836 : twoRange 9805309802576015 9836316315353088 317 634 := wheel_test _ _ 317 634 1 3 31006512777073 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc834 : cleared 2 167 9805309802576015 9836316315353088 = true := end_clear _ _ _ 634 (by decide) (two_split fc835 fc836)

private theorem fc838 : twoRange 10157596382309285 10191845820727296 173 297 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc839 : twoRange 10157596382309285 10191845820727296 297 595 := wheel_test _ _ 297 595 1 2 34249438418011 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc837 : cleared 2 173 10157596382309285 10191845820727296 = true := end_clear _ _ _ 595 (by decide) (two_split fc838 fc839)

private theorem fc841 : twoRange 10509882962042555 10547375326101504 179 281 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc842 : twoRange 10509882962042555 10547375326101504 281 562 := wheel_test _ _ 281 562 1 2 37492364058949 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc840 : cleared 2 179 10509882962042555 10547375326101504 = true := end_clear _ _ _ 562 (by decide) (two_split fc841 fc842)

private theorem fc844 : twoRange 11331884981420185 11376944171974656 193 252 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc845 : twoRange 11331884981420185 11376944171974656 252 504 := wheel_test _ _ 252 504 1 2 45059190554471 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc843 : cleared 2 193 11331884981420185 11376944171974656 = true := end_clear _ _ _ 504 (by decide) (two_split fc844 fc845)

private theorem fc847 : twoRange 11684171561153455 11732473677348864 199 242 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc848 : twoRange 11684171561153455 11732473677348864 242 485 := wheel_test _ _ 242 485 1 2 48302116195409 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc846 : cleared 2 199 11684171561153455 11732473677348864 = true := end_clear _ _ _ 485 (by decide) (two_split fc847 fc848)

private theorem fc850 : twoRange 13328175599908715 13391611369095168 227 422 := wheel_test _ _ 227 422 1 2 63435769186453 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc849 : cleared 2 227 13328175599908715 13391611369095168 = true := end_clear _ _ _ 422 (by decide) fc850

private theorem fc852 : twoRange 13680462179641985 13747140874469376 233 412 := wheel_test _ _ 233 412 1 1 66678694827391 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc851 : cleared 2 233 13680462179641985 13747140874469376 = true := end_clear _ _ _ 412 (by decide) fc852

private theorem fc854 : twoRange 15089608498575065 15169258895966208 257 380 := two_test _ _ 257 123 (by decide +kernel)

private theorem fc853 : cleared 2 257 15089608498575065 15169258895966208 = true := end_clear _ _ _ 380 (by decide) fc854

private theorem fc856 : twoRange 15441895078308335 15524788401340416 263 374 := two_test _ _ 263 111 (by decide +kernel)

private theorem fc855 : cleared 2 263 15441895078308335 15524788401340416 = true := end_clear _ _ _ 374 (by decide) fc856

private theorem fc858 : twoRange 15794181658041605 15880317906714624 269 368 := two_test _ _ 269 99 (by decide +kernel)

private theorem fc857 : cleared 2 269 15794181658041605 15880317906714624 = true := end_clear _ _ _ 368 (by decide) fc858

private theorem fc860 : twoRange 16616183677419235 16709886752587776 283 356 := two_test _ _ 283 73 (by decide +kernel)

private theorem fc859 : cleared 2 283 16616183677419235 16709886752587776 = true := end_clear _ _ _ 356 (by decide) fc860

private theorem fc862 : twoRange 18612474295907765 18724553949708288 317 334 := two_test _ _ 317 17 (by decide +kernel)

private theorem fc861 : cleared 2 317 18612474295907765 18724553949708288 = true := end_clear _ _ _ 334 (by decide) fc862

private theorem fc830 : cleared 3 109 58714429955545 59254917562368 = true := split_clear 1 109 58714429955545 59254917562368 [163, 167, 173, 179, 193, 199, 227, 233, 257, 263, 269, 283, 317] (by decide +kernel) (cons_results fc831 (cons_results fc834 (cons_results fc837 (cons_results fc840 (cons_results fc843 (cons_results fc846 (cons_results fc849 (cons_results fc851 (cons_results fc853 (cons_results fc855 (cons_results fc857 (cons_results fc859 (cons_results fc861 nil_results)))))))))))))

private theorem fc865 : twoRange 14662986218531105 14754474473029632 167 322 := wheel_test _ _ 167 322 0 2 91488254498527 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc864 : cleared 2 167 14662986218531105 14754474473029632 = true := end_clear _ _ _ 322 (by decide) fc865

private theorem fc867 : twoRange 15189800094645995 15287768731090944 173 312 := two_test _ _ 173 139 (by decide +kernel)

private theorem fc866 : cleared 2 173 15189800094645995 15287768731090944 = true := end_clear _ _ _ 312 (by decide) fc867

private theorem fc869 : twoRange 15716613970760885 15821062989152256 179 302 := two_test _ _ 179 123 (by decide +kernel)

private theorem fc868 : cleared 2 179 15716613970760885 15821062989152256 = true := end_clear _ _ _ 302 (by decide) fc869

private theorem fc871 : twoRange 16945846348362295 17065416257961984 193 285 := two_test _ _ 193 92 (by decide +kernel)

private theorem fc870 : cleared 2 193 16945846348362295 17065416257961984 = true := end_clear _ _ _ 285 (by decide) fc871

private theorem fc873 : twoRange 17472660224477185 17598710516023296 199 279 := two_test _ _ 199 80 (by decide +kernel)

private theorem fc872 : cleared 2 199 17472660224477185 17598710516023296 = true := end_clear _ _ _ 279 (by decide) fc873

private theorem fc875 : twoRange 19931124979680005 20087417053642752 227 257 := two_test _ _ 227 30 (by decide +kernel)

private theorem fc874 : cleared 2 227 19931124979680005 20087417053642752 = true := end_clear _ _ _ 257 (by decide) fc875

private theorem fc877 : twoRange 20457938855794895 20620711311704064 233 253 := two_test _ _ 233 20 (by decide +kernel)

private theorem fc876 : cleared 2 233 20457938855794895 20620711311704064 = true := end_clear _ _ _ 253 (by decide) fc877

private theorem fc863 : cleared 3 163 87802312685815 88882376343552 = true := split_clear 1 163 87802312685815 88882376343552 [167, 173, 179, 193, 199, 227, 233] (by decide +kernel) (cons_results fc864 (cons_results fc866 (cons_results fc868 (cons_results fc870 (cons_results fc872 (cons_results fc874 (cons_results fc876 nil_results)))))))

private theorem fc880 : twoRange 15562555925189455 15665244502228992 173 305 := two_test _ _ 173 132 (by decide +kernel)

private theorem fc879 : cleared 2 173 15562555925189455 15665244502228992 = true := end_clear _ _ _ 305 (by decide) fc880

private theorem fc882 : twoRange 16102297749184465 16211706519748608 179 296 := two_test _ _ 179 117 (by decide +kernel)

private theorem fc881 : cleared 2 179 16102297749184465 16211706519748608 = true := end_clear _ _ _ 296 (by decide) fc882

private theorem fc884 : twoRange 17361695338506155 17486784560627712 193 279 := two_test _ _ 193 86 (by decide +kernel)

private theorem fc883 : cleared 2 193 17361695338506155 17486784560627712 = true := end_clear _ _ _ 279 (by decide) fc884

private theorem fc886 : twoRange 17901437162501165 18033246578147328 199 273 := two_test _ _ 199 74 (by decide +kernel)

private theorem fc885 : cleared 2 199 17901437162501165 18033246578147328 = true := end_clear _ _ _ 273 (by decide) fc886

private theorem fc888 : twoRange 20420232341144545 20583402659905536 227 252 := two_test _ _ 227 25 (by decide +kernel)

private theorem fc887 : cleared 2 227 20420232341144545 20583402659905536 = true := end_clear _ _ _ 252 (by decide) fc888

private theorem fc890 : twoRange 20959974165139555 21129864677425152 233 248 := two_test _ _ 233 15 (by decide +kernel)

private theorem fc889 : cleared 2 233 20959974165139555 21129864677425152 = true := end_clear _ _ _ 248 (by decide) fc890

private theorem fc878 : cleared 3 167 89956970665835 91077002919936 = true := split_clear 1 167 89956970665835 91077002919936 [173, 179, 193, 199, 227, 233] (by decide +kernel) (cons_results fc879 (cons_results fc881 (cons_results fc883 (cons_results fc885 (cons_results fc887 (cons_results fc889 nil_results))))))

private theorem fc891 : cleared 3 173 93188957635865 94368942784512 = true := by decide +kernel

private theorem fc892 : cleared 3 179 96420944605895 97660882649088 = true := by decide +kernel

private theorem fc893 : cleared 3 193 103962247535965 105342075666432 = true := by decide +kernel

private theorem fc894 : cleared 3 199 107194234505995 108634015531008 = true := by decide +kernel

private theorem fc634 : cleared 4 73 538664495005 548656644096 = true := split_clear 2 73 538664495005 548656644096 [83, 89, 97, 107, 109, 163, 167, 173, 179, 193, 199] (by decide +kernel) (cons_results fc635 (cons_results fc698 (cons_results fc751 (cons_results fc797 (cons_results fc830 (cons_results fc863 (cons_results fc878 (cons_results fc891 (cons_results fc892 (cons_results fc893 (cons_results fc894 nil_results)))))))))))

private theorem fc898 : twoRange 8884872380960485 8907989273542656 163 385 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc899 : twoRange 8884872380960485 8907989273542656 385 770 := wheel_test _ _ 385 770 1 3 23116892582171 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc897 : cleared 2 163 8884872380960485 8907989273542656 = true := end_clear _ _ _ 770 (by decide) (two_split fc898 fc899)

private theorem fc901 : twoRange 9429956576111435 9457865154625536 173 338 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc902 : twoRange 9429956576111435 9457865154625536 338 677 := wheel_test _ _ 338 677 1 3 27908578514101 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc900 : cleared 2 173 9429956576111435 9457865154625536 = true := end_clear _ _ _ 677 (by decide) (two_split fc901 fc902)

private theorem fc904 : twoRange 10520124966413335 10557616916791296 193 281 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc905 : twoRange 10520124966413335 10557616916791296 281 563 := wheel_test _ _ 281 563 1 2 37491950377961 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc903 : cleared 2 193 10520124966413335 10557616916791296 = true := end_clear _ _ _ 563 (by decide) (two_split fc904 fc905)

private theorem fc907 : twoRange 10847175483503905 10887542445441024 199 269 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc908 : twoRange 10847175483503905 10887542445441024 269 539 := wheel_test _ _ 269 539 1 2 40366961937119 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc906 : cleared 2 199 10847175483503905 10887542445441024 = true := end_clear _ _ _ 539 (by decide) (two_split fc907 fc908)

private theorem fc910 : twoRange 12373411229926565 12427194912473088 227 231 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc911 : twoRange 12373411229926565 12427194912473088 231 462 := wheel_test _ _ 231 462 1 2 53783682546523 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc909 : cleared 2 227 12373411229926565 12427194912473088 = true := end_clear _ _ _ 462 (by decide) (two_split fc910 fc911)

private theorem fc913 : twoRange 12700461747017135 12757120441122816 233 450 := wheel_test _ _ 233 450 1 2 56658694105681 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc912 : cleared 2 233 12700461747017135 12757120441122816 = true := end_clear _ _ _ 450 (by decide) fc913

private theorem fc915 : twoRange 14008663815379415 14076822555721728 257 413 := wheel_test _ _ 257 413 1 1 68158740342313 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc914 : cleared 2 257 14008663815379415 14076822555721728 = true := end_clear _ _ _ 413 (by decide) fc915

private theorem fc917 : twoRange 14335714332469985 14406748084371456 263 405 := wheel_test _ _ 263 405 1 1 71033751901471 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc916 : cleared 2 263 14335714332469985 14406748084371456 = true := end_clear _ _ _ 405 (by decide) fc917

private theorem fc919 : twoRange 14662764849560555 14736673613021184 269 398 := two_test _ _ 269 129 (by decide +kernel)

private theorem fc918 : cleared 2 269 14662764849560555 14736673613021184 = true := end_clear _ _ _ 398 (by decide) fc919

private theorem fc921 : twoRange 15425882722771885 15506499846537216 283 384 := two_test _ _ 283 101 (by decide +kernel)

private theorem fc920 : cleared 2 283 15425882722771885 15506499846537216 = true := end_clear _ _ _ 384 (by decide) fc921

private theorem fc923 : twoRange 15970966917922835 16056375727620096 293 375 := two_test _ _ 293 82 (by decide +kernel)

private theorem fc922 : cleared 2 293 15970966917922835 16056375727620096 = true := end_clear _ _ _ 375 (by decide) fc923

private theorem fc925 : twoRange 17279168986285115 17376077842219008 317 358 := two_test _ _ 317 41 (by decide +kernel)

private theorem fc924 : cleared 2 317 17279168986285115 17376077842219008 = true := end_clear _ _ _ 358 (by decide) fc925

private theorem fc896 : cleared 3 89 54508419515095 54987588108288 = true := split_clear 1 89 54508419515095 54987588108288 [163, 173, 193, 199, 227, 233, 257, 263, 269, 283, 293, 317] (by decide +kernel) (cons_results fc897 (cons_results fc900 (cons_results fc903 (cons_results fc906 (cons_results fc909 (cons_results fc912 (cons_results fc914 (cons_results fc916 (cons_results fc918 (cons_results fc920 (cons_results fc922 (cons_results fc924 nil_results))))))))))))

private theorem fc928 : twoRange 6356661642103045 6358564733976576 107 3341 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc929 : twoRange 6356661642103045 6358564733976576 3341 6281 := wheel_test _ _ 3341 6281 15 15 1903091873531 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc930 : twoRange 6356661642103045 6358564733976576 6281 6682 := wheel_test _ _ 6281 6682 29 3 1903091873531 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc927 : cleared 2 107 6356661642103045 6358564733976576 = true := end_clear _ _ _ 6682 (by decide) (two_split fc928 (two_split fc929 fc930))

private theorem fc932 : twoRange 6475477747562915 6478537653485568 109 2117 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc933 : twoRange 6475477747562915 6478537653485568 2117 4234 := wheel_test _ _ 2117 4234 10 11 3059905922653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc931 : cleared 2 109 6475477747562915 6478537653485568 = true := end_clear _ _ _ 4234 (by decide) (two_split fc932 fc933)

private theorem fc935 : twoRange 9683512594979405 9717806480228352 163 283 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc936 : twoRange 9683512594979405 9717806480228352 283 566 := wheel_test _ _ 283 566 1 2 34293885248947 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc934 : cleared 2 163 9683512594979405 9717806480228352 = true := end_clear _ _ _ 566 (by decide) (two_split fc935 fc936)

private theorem fc938 : twoRange 10277593122278755 10317671077773312 173 257 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc939 : twoRange 10277593122278755 10317671077773312 257 514 := wheel_test _ _ 257 514 1 2 40077955494557 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc937 : cleared 2 173 10277593122278755 10317671077773312 = true := end_clear _ _ _ 514 (by decide) (two_split fc938 fc939)

private theorem fc941 : twoRange 10634041438658365 10677589836300288 179 245 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc942 : twoRange 10634041438658365 10677589836300288 245 490 := wheel_test _ _ 245 490 1 2 43548397641923 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc940 : cleared 2 179 10634041438658365 10677589836300288 = true := end_clear _ _ _ 490 (by decide) (two_split fc941 fc942)

private theorem fc944 : twoRange 11465754176877455 11517400272863232 193 223 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc945 : twoRange 11465754176877455 11517400272863232 223 446 := wheel_test _ _ 223 446 1 2 51646095985777 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc943 : cleared 2 193 11465754176877455 11517400272863232 = true := end_clear _ _ _ 446 (by decide) (two_split fc944 fc945)

private theorem fc947 : twoRange 11822202493257065 11877319031390208 199 215 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc948 : twoRange 11822202493257065 11877319031390208 215 430 := wheel_test _ _ 215 430 1 2 55116538133143 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc946 : cleared 2 199 11822202493257065 11877319031390208 = true := end_clear _ _ _ 430 (by decide) (two_split fc947 fc948)

private theorem fc950 : twoRange 13485627969695245 13556939904516096 227 380 := wheel_test _ _ 227 380 1 1 71311934820851 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc949 : cleared 2 227 13485627969695245 13556939904516096 = true := end_clear _ _ _ 380 (by decide) fc950

private theorem fc952 : twoRange 13842076286074855 13916858663043072 233 372 := two_test _ _ 233 139 (by decide +kernel)

private theorem fc951 : cleared 2 233 13842076286074855 13916858663043072 = true := end_clear _ _ _ 372 (by decide) fc952

private theorem fc954 : twoRange 15267869551593295 15356533697150976 257 346 := two_test _ _ 257 89 (by decide +kernel)

private theorem fc953 : cleared 2 257 15267869551593295 15356533697150976 = true := end_clear _ _ _ 346 (by decide) fc954

private theorem fc956 : twoRange 15624317867972905 15716452455677952 263 341 := two_test _ _ 263 78 (by decide +kernel)

private theorem fc955 : cleared 2 263 15624317867972905 15716452455677952 = true := end_clear _ _ _ 341 (by decide) fc956

private theorem fc958 : twoRange 15980766184352515 16076371214204928 269 336 := two_test _ _ 269 67 (by decide +kernel)

private theorem fc957 : cleared 2 269 15980766184352515 16076371214204928 = true := end_clear _ _ _ 336 (by decide) fc958

private theorem fc960 : twoRange 16812478922571605 16916181650767872 283 326 := two_test _ _ 283 43 (by decide +kernel)

private theorem fc959 : cleared 2 283 16812478922571605 16916181650767872 = true := end_clear _ _ _ 326 (by decide) fc960

private theorem fc962 : twoRange 17406559449870955 17516046248312832 293 319 := two_test _ _ 293 26 (by decide +kernel)

private theorem fc961 : cleared 2 293 17406559449870955 17516046248312832 = true := end_clear _ _ _ 319 (by decide) fc962

private theorem fc926 : cleared 3 97 59408052729935 59986459754496 = true := split_clear 1 97 59408052729935 59986459754496 [107, 109, 163, 173, 179, 193, 199, 227, 233, 257, 263, 269, 283, 293] (by decide +kernel) (cons_results fc927 (cons_results fc931 (cons_results fc934 (cons_results fc937 (cons_results fc940 (cons_results fc943 (cons_results fc946 (cons_results fc949 (cons_results fc951 (cons_results fc953 (cons_results fc955 (cons_results fc957 (cons_results fc959 (cons_results fc961 nil_results))))))))))))))

private theorem fc965 : twoRange 7143052773084865 7153385325723648 109 692 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc966 : twoRange 7143052773084865 7153385325723648 692 1384 := wheel_test _ _ 692 1384 3 4 10332552638783 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc964 : cleared 2 109 7143052773084865 7153385325723648 = true := end_clear _ _ _ 1384 (by decide) (two_split fc965 fc966)

private theorem fc968 : twoRange 10681812862503055 10730077988585472 163 222 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc969 : twoRange 10681812862503055 10730077988585472 222 444 := wheel_test _ _ 222 444 1 2 48265126082417 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc967 : cleared 2 163 10681812862503055 10730077988585472 = true := end_clear _ _ _ 444 (by decide) (two_split fc968 fc969)

private theorem fc971 : twoRange 11337138804987905 11392428481708032 173 206 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc972 : twoRange 11337138804987905 11392428481708032 206 412 := wheel_test _ _ 206 412 0 2 55289676720127 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc970 : cleared 2 173 11337138804987905 11392428481708032 = true := end_clear _ _ _ 412 (by decide) (two_split fc971 fc972)

private theorem fc974 : twoRange 11730334370478815 11789838777581568 179 198 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc975 : twoRange 11730334370478815 11789838777581568 198 396 := wheel_test _ _ 198 396 0 2 59504407102753 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc973 : cleared 2 179 11730334370478815 11789838777581568 = true := end_clear _ _ _ 396 (by decide) (two_split fc974 fc975)

private theorem fc977 : twoRange 12647790689957605 12717129467953152 193 366 := wheel_test _ _ 193 366 0 2 69338777995547 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc976 : cleared 2 193 12647790689957605 12717129467953152 = true := end_clear _ _ _ 366 (by decide) fc977

private theorem fc979 : twoRange 13040986255448515 13114539763826688 199 356 := wheel_test _ _ 199 356 0 2 73553508378173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc978 : cleared 2 199 13040986255448515 13114539763826688 = true := end_clear _ _ _ 356 (by decide) fc979

private theorem fc981 : twoRange 14875898894406095 14969121144569856 227 321 := two_test _ _ 227 94 (by decide +kernel)

private theorem fc980 : cleared 2 227 14875898894406095 14969121144569856 = true := end_clear _ _ _ 321 (by decide) fc981

private theorem fc983 : twoRange 15269094459897005 15366531440443392 233 315 := two_test _ _ 233 82 (by decide +kernel)

private theorem fc982 : cleared 2 233 15269094459897005 15366531440443392 = true := end_clear _ _ _ 315 (by decide) fc983

private theorem fc985 : twoRange 16841876721860645 16956172623937536 257 296 := two_test _ _ 257 39 (by decide +kernel)

private theorem fc984 : cleared 2 257 16841876721860645 16956172623937536 = true := end_clear _ _ _ 296 (by decide) fc985

private theorem fc987 : twoRange 17235072287351555 17353582919811072 263 292 := two_test _ _ 263 29 (by decide +kernel)

private theorem fc986 : cleared 2 263 17235072287351555 17353582919811072 = true := end_clear _ _ _ 292 (by decide) fc987

private theorem fc989 : twoRange 17628267852842465 17750993215684608 269 289 := two_test _ _ 269 20 (by decide +kernel)

private theorem fc988 : cleared 2 269 17628267852842465 17750993215684608 = true := end_clear _ _ _ 289 (by decide) fc989

private theorem fc963 : cleared 3 107 65532594248485 66235049312256 = true := split_clear 1 107 65532594248485 66235049312256 [109, 163, 173, 179, 193, 199, 227, 233, 257, 263, 269] (by decide +kernel) (cons_results fc964 (cons_results fc967 (cons_results fc970 (cons_results fc973 (cons_results fc976 (cons_results fc978 (cons_results fc980 (cons_results fc982 (cons_results fc984 (cons_results fc986 (cons_results fc988 nil_results)))))))))))

private theorem fc992 : twoRange 10881472916007785 10932532290256896 163 214 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc993 : twoRange 10881472916007785 10932532290256896 214 428 := wheel_test _ _ 214 428 1 2 51059374249111 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc991 : cleared 2 163 10881472916007785 10932532290256896 = true := end_clear _ _ _ 428 (by decide) (two_split fc992 fc993)

private theorem fc995 : twoRange 11549047941529735 11607379962494976 173 198 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc996 : twoRange 11549047941529735 11607379962494976 198 397 := wheel_test _ _ 198 397 0 2 58332020965241 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc994 : cleared 2 173 11549047941529735 11607379962494976 = true := end_clear _ _ _ 397 (by decide) (two_split fc995 fc996)

private theorem fc998 : twoRange 11949592956842905 12012288565837824 179 191 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc999 : twoRange 11949592956842905 12012288565837824 191 383 := wheel_test _ _ 191 383 0 2 62695608994919 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc997 : cleared 2 179 11949592956842905 12012288565837824 = true := end_clear _ _ _ 383 (by decide) (two_split fc998 fc999)

private theorem fc1001 : twoRange 12884197992573635 12957075306971136 193 355 := wheel_test _ _ 193 355 0 2 72877314397501 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1000 : cleared 2 193 12884197992573635 12957075306971136 = true := end_clear _ _ _ 355 (by decide) fc1001

private theorem fc1003 : twoRange 13284743007886805 13361983910313984 199 345 := wheel_test _ _ 199 345 0 2 77240902427179 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1002 : cleared 2 199 13284743007886805 13361983910313984 = true := end_clear _ _ _ 345 (by decide) fc1003

private theorem fc1005 : twoRange 15153953079348265 15251557392580608 227 312 := two_test _ _ 227 85 (by decide +kernel)

private theorem fc1004 : cleared 2 227 15153953079348265 15251557392580608 = true := end_clear _ _ _ 312 (by decide) fc1005

private theorem fc1007 : twoRange 15554498094661435 15656465995923456 233 307 := two_test _ _ 233 74 (by decide +kernel)

private theorem fc1006 : cleared 2 233 15554498094661435 15656465995923456 = true := end_clear _ _ _ 307 (by decide) fc1007

private theorem fc1009 : twoRange 17156678155914115 17276100409294848 257 289 := two_test _ _ 257 32 (by decide +kernel)

private theorem fc1008 : cleared 2 257 17156678155914115 17276100409294848 = true := end_clear _ _ _ 289 (by decide) fc1009

private theorem fc1011 : twoRange 17557223171227285 17681009012637696 263 285 := two_test _ _ 263 22 (by decide +kernel)

private theorem fc1010 : cleared 2 263 17557223171227285 17681009012637696 = true := end_clear _ _ _ 285 (by decide) fc1011

private theorem fc1013 : twoRange 17957768186540455 18085917615980544 269 282 := two_test _ _ 269 13 (by decide +kernel)

private theorem fc1012 : cleared 2 269 17957768186540455 18085917615980544 = true := end_clear _ _ _ 282 (by decide) fc1013

private theorem fc990 : cleared 3 109 66757502552195 67484767223808 = true := split_clear 1 109 66757502552195 67484767223808 [163, 173, 179, 193, 199, 227, 233, 257, 263, 269] (by decide +kernel) (cons_results fc991 (cons_results fc994 (cons_results fc997 (cons_results fc1000 (cons_results fc1002 (cons_results fc1004 (cons_results fc1006 (cons_results fc1008 (cons_results fc1010 (cons_results fc1012 nil_results))))))))))

private theorem fc1014 : cleared 3 163 99830026752365 101227150835712 = true := by decide +kernel

private theorem fc1015 : cleared 3 173 105954568270915 107475740393472 = true := by decide +kernel

private theorem fc1016 : cleared 3 179 109629293182045 111224894128128 = true := by decide +kernel

private theorem fc1017 : cleared 3 193 118203651308015 119972919508992 = true := by decide +kernel

private theorem fc1018 : cleared 3 199 121878376219145 123722073243648 = true := by decide +kernel

private theorem fc895 : cleared 4 83 612454151855 624858955776 = true := split_clear 2 83 612454151855 624858955776 [89, 97, 107, 109, 163, 173, 179, 193, 199] (by decide +kernel) (cons_results fc896 (cons_results fc926 (cons_results fc963 (cons_results fc990 (cons_results fc1014 (cons_results fc1015 (cons_results fc1016 (cons_results fc1017 (cons_results fc1018 nil_results)))))))))

private theorem fc1022 : twoRange 6816179351170735 6823825568169984 107 892 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1023 : twoRange 6816179351170735 6823825568169984 892 1784 := wheel_test _ _ 892 1784 4 5 7646216999249 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1021 : cleared 2 107 6816179351170735 6823825568169984 = true := end_clear _ _ _ 1784 (by decide) (two_split fc1022 fc1023)

private theorem fc1025 : twoRange 6943584572687945 6952576993984512 109 773 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1026 : twoRange 6943584572687945 6952576993984512 773 1546 := wheel_test _ _ 773 1546 3 5 8992421296567 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1024 : cleared 2 109 6943584572687945 6952576993984512 = true := end_clear _ _ _ 1546 (by decide) (two_split fc1025 fc1026)

private theorem fc1028 : twoRange 10383525553652615 10428865490976768 163 230 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1029 : twoRange 10383525553652615 10428865490976768 230 460 := wheel_test _ _ 230 460 1 2 45339937324153 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1027 : cleared 2 163 10383525553652615 10428865490976768 = true := end_clear _ _ _ 460 (by decide) (two_split fc1028 fc1029)

private theorem fc1031 : twoRange 10638335996687035 10686368342605824 167 222 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1032 : twoRange 10638335996687035 10686368342605824 222 444 := wheel_test _ _ 222 444 1 2 48032345918789 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1030 : cleared 2 167 10638335996687035 10686368342605824 = true := end_clear _ _ _ 444 (by decide) (two_split fc1031 fc1032)

private theorem fc1034 : twoRange 11020551661238665 11072622620049408 173 212 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1035 : twoRange 11020551661238665 11072622620049408 212 425 := wheel_test _ _ 212 425 1 2 52070958810743 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1033 : cleared 2 173 11020551661238665 11072622620049408 = true := end_clear _ _ _ 425 (by decide) (two_split fc1034 fc1035)

private theorem fc1037 : twoRange 12294603876410765 12360136878194688 193 377 := wheel_test _ _ 193 377 0 2 65533001783923 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1036 : cleared 2 193 12294603876410765 12360136878194688 = true := end_clear _ _ _ 377 (by decide) fc1037

private theorem fc1039 : twoRange 12676819540962395 12746391155638272 199 366 := wheel_test _ _ 199 366 0 2 69571614675877 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1038 : cleared 2 199 12676819540962395 12746391155638272 = true := end_clear _ _ _ 366 (by decide) fc1039

private theorem fc1041 : twoRange 14460492642203335 14548911117041664 227 329 := two_test _ _ 227 102 (by decide +kernel)

private theorem fc1040 : cleared 2 227 14460492642203335 14548911117041664 = true := end_clear _ _ _ 329 (by decide) fc1041

private theorem fc1043 : twoRange 14842708306754965 14935165394485248 233 323 := two_test _ _ 233 90 (by decide +kernel)

private theorem fc1042 : cleared 2 233 14842708306754965 14935165394485248 = true := end_clear _ _ _ 323 (by decide) fc1043

private theorem fc1045 : twoRange 16371570964961485 16480182504259584 257 303 := two_test _ _ 257 46 (by decide +kernel)

private theorem fc1044 : cleared 2 257 16371570964961485 16480182504259584 = true := end_clear _ _ _ 303 (by decide) fc1045

private theorem fc1047 : twoRange 16753786629513115 16866436781703168 263 299 := two_test _ _ 263 36 (by decide +kernel)

private theorem fc1046 : cleared 2 263 16753786629513115 16866436781703168 = true := end_clear _ _ _ 299 (by decide) fc1047

private theorem fc1049 : twoRange 17136002294064745 17252691059146752 269 295 := two_test _ _ 269 26 (by decide +kernel)

private theorem fc1048 : cleared 2 269 17136002294064745 17252691059146752 = true := end_clear _ _ _ 295 (by decide) fc1049

private theorem fc1050 : cleared 2 283 18027838844685215 18153951039848448 = true := by decide +kernel

private theorem fc1020 : cleared 3 97 63702610758605 64375712907264 = true := split_clear 1 97 63702610758605 64375712907264 [107, 109, 163, 167, 173, 193, 199, 227, 233, 257, 263, 269, 283] (by decide +kernel) (cons_results fc1021 (cons_results fc1024 (cons_results fc1027 (cons_results fc1030 (cons_results fc1033 (cons_results fc1036 (cons_results fc1038 (cons_results fc1040 (cons_results fc1042 (cons_results fc1044 (cons_results fc1046 (cons_results fc1048 (cons_results fc1050 nil_results)))))))))))))

private theorem fc1053 : twoRange 7659418033789795 7676803764191232 109 441 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1054 : twoRange 7659418033789795 7676803764191232 441 883 := wheel_test _ _ 441 883 2 3 17385730401437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1052 : cleared 2 109 7659418033789795 7676803764191232 = true := end_clear _ _ _ 883 (by decide) (two_split fc1053 fc1054)

private theorem fc1056 : twoRange 11453992105575565 11515205646286848 163 188 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1057 : twoRange 11453992105575565 11515205646286848 188 376 := wheel_test _ _ 188 376 0 2 61213540711283 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1055 : cleared 2 163 11453992105575565 11515205646286848 = true := end_clear _ _ _ 376 (by decide) (two_split fc1056 fc1057)

private theorem fc1059 : twoRange 11735071666448585 11799531711627264 167 183 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1060 : twoRange 11735071666448585 11799531711627264 183 366 := wheel_test _ _ 183 366 0 2 64460045178679 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1058 : cleared 2 167 11735071666448585 11799531711627264 = true := end_clear _ _ _ 366 (by decide) (two_split fc1059 fc1060)

private theorem fc1062 : twoRange 12156691007758115 12226020809637888 173 176 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1063 : twoRange 12156691007758115 12226020809637888 176 352 := wheel_test _ _ 176 352 0 2 69329801879773 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1061 : cleared 2 173 12156691007758115 12226020809637888 = true := end_clear _ _ _ 352 (by decide) (two_split fc1062 fc1063)

private theorem fc1065 : twoRange 13562088812123215 13647651136339968 193 319 := two_test _ _ 193 126 (by decide +kernel)

private theorem fc1064 : cleared 2 193 13562088812123215 13647651136339968 = true := end_clear _ _ _ 319 (by decide) fc1065

private theorem fc1067 : twoRange 13983708153432745 14074140234350592 199 311 := two_test _ _ 199 112 (by decide +kernel)

private theorem fc1066 : cleared 2 199 13983708153432745 14074140234350592 = true := end_clear _ _ _ 311 (by decide) fc1067

private theorem fc1069 : twoRange 15951265079543885 16064422691733504 227 283 := two_test _ _ 227 56 (by decide +kernel)

private theorem fc1068 : cleared 2 227 15951265079543885 16064422691733504 = true := end_clear _ _ _ 283 (by decide) fc1069

private theorem fc1071 : twoRange 16372884420853415 16490911789744128 233 279 := two_test _ _ 233 46 (by decide +kernel)

private theorem fc1070 : cleared 2 233 16372884420853415 16490911789744128 = true := end_clear _ _ _ 279 (by decide) fc1071

private theorem fc1072 : cleared 2 257 18059361786091535 18196868181786624 = true := by decide +kernel

private theorem fc1051 : cleared 3 107 70269890218255 71081516335104 = true := split_clear 1 107 70269890218255 71081516335104 [109, 163, 167, 173, 193, 199, 227, 233, 257] (by decide +kernel) (cons_results fc1052 (cons_results fc1055 (cons_results fc1058 (cons_results fc1061 (cons_results fc1064 (cons_results fc1066 (cons_results fc1068 (cons_results fc1070 (cons_results fc1072 nil_results)))))))))

private theorem fc1075 : twoRange 11668085415960155 11732473677348864 163 182 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1076 : twoRange 11668085415960155 11732473677348864 182 364 := wheel_test _ _ 182 364 0 2 64388261388709 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1074 : cleared 2 163 11668085415960155 11732473677348864 = true := end_clear _ _ _ 364 (by decide) (two_split fc1075 fc1076)

private theorem fc1078 : twoRange 11954418800400895 12022164385431552 167 177 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1079 : twoRange 11954418800400895 12022164385431552 177 354 := wheel_test _ _ 177 354 0 2 67745585030657 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1077 : cleared 2 167 11954418800400895 12022164385431552 = true := end_clear _ _ _ 354 (by decide) (two_split fc1078 fc1079)

private theorem fc1081 : twoRange 12383918877062005 12456700447555584 173 342 := wheel_test _ _ 173 342 0 2 72781570493579 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1080 : cleared 2 173 12383918877062005 12456700447555584 = true := end_clear _ _ _ 342 (by decide) fc1081

private theorem fc1083 : twoRange 13815585799265705 13905153987969024 193 310 := two_test _ _ 193 117 (by decide +kernel)

private theorem fc1082 : cleared 2 193 13815585799265705 13905153987969024 = true := end_clear _ _ _ 310 (by decide) fc1083

private theorem fc1085 : twoRange 14245085875926815 14339690050093056 199 303 := two_test _ _ 199 104 (by decide +kernel)

private theorem fc1084 : cleared 2 199 14245085875926815 14339690050093056 = true := end_clear _ _ _ 303 (by decide) fc1085

private theorem fc1087 : twoRange 16249419567011995 16367525006671872 227 277 := two_test _ _ 227 50 (by decide +kernel)

private theorem fc1086 : cleared 2 227 16249419567011995 16367525006671872 = true := end_clear _ _ _ 277 (by decide) fc1087

private theorem fc1089 : twoRange 16678919643673105 16802061068795904 233 272 := two_test _ _ 233 39 (by decide +kernel)

private theorem fc1088 : cleared 2 233 16678919643673105 16802061068795904 = true := end_clear _ _ _ 272 (by decide) fc1089

private theorem fc1090 : cleared 2 257 18396919950317545 18540205317292032 = true := by decide +kernel

private theorem fc1073 : cleared 3 109 71583346110185 72422677020672 = true := split_clear 1 109 71583346110185 72422677020672 [163, 167, 173, 193, 199, 227, 233, 257] (by decide +kernel) (cons_results fc1074 (cons_results fc1077 (cons_results fc1080 (cons_results fc1082 (cons_results fc1084 (cons_results fc1086 (cons_results fc1088 (cons_results fc1090 nil_results))))))))

private theorem fc1091 : cleared 3 163 107046655192295 108634015531008 = true := by decide +kernel

private theorem fc1092 : cleared 3 167 109673566976155 111316336902144 = true := by decide +kernel

private theorem fc1093 : cleared 3 173 113613934651945 115339818958848 = true := by decide +kernel

private theorem fc1094 : cleared 3 193 126748493571245 128751425814528 = true := by decide +kernel

private theorem fc1019 : cleared 4 89 656727945965 670580342784 = true := split_clear 2 89 656727945965 670580342784 [97, 107, 109, 163, 167, 173, 193] (by decide +kernel) (cons_results fc1020 (cons_results fc1051 (cons_results fc1073 (cons_results fc1091 (cons_results fc1092 (cons_results fc1093 (cons_results fc1094 nil_results)))))))

private theorem fc1098 : twoRange 8347905048063035 8374695015481344 109 312 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1099 : twoRange 8347905048063035 8374695015481344 312 625 := wheel_test _ _ 312 625 1 2 26789967418309 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1097 : cleared 2 109 8347905048063035 8374695015481344 = true := end_clear _ _ _ 625 (by decide) (two_split fc1098 fc1099)

private theorem fc1101 : twoRange 12483564429672245 12562042523222016 163 320 := wheel_test _ _ 163 320 0 2 78478093549771 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1100 : cleared 2 163 12483564429672245 12562042523222016 = true := end_clear _ _ _ 320 (by decide) fc1101

private theorem fc1103 : twoRange 12789909569050705 12872216412684288 167 312 := wheel_test _ _ 167 312 0 2 82306843633583 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1102 : cleared 2 167 12789909569050705 12872216412684288 = true := end_clear _ _ _ 312 (by decide) fc1103

private theorem fc1105 : twoRange 13249427278118395 13337477246877696 173 302 := two_test _ _ 173 129 (by decide +kernel)

private theorem fc1104 : cleared 2 173 13249427278118395 13337477246877696 = true := end_clear _ _ _ 302 (by decide) fc1105

private theorem fc1107 : twoRange 13708944987186085 13802738081071104 179 294 := two_test _ _ 179 115 (by decide +kernel)

private theorem fc1106 : cleared 2 179 13708944987186085 13802738081071104 = true := end_clear _ _ _ 294 (by decide) fc1107

private theorem fc1109 : twoRange 14781152975010695 14888346694189056 193 277 := two_test _ _ 193 84 (by decide +kernel)

private theorem fc1108 : cleared 2 193 14781152975010695 14888346694189056 = true := end_clear _ _ _ 277 (by decide) fc1109

private theorem fc1111 : twoRange 15240670684078385 15353607528382464 199 271 := two_test _ _ 199 72 (by decide +kernel)

private theorem fc1110 : cleared 2 199 15240670684078385 15353607528382464 = true := end_clear _ _ _ 271 (by decide) fc1111

private theorem fc1113 : twoRange 17385086659727605 17524824754618368 227 250 := two_test _ _ 227 23 (by decide +kernel)

private theorem fc1112 : cleared 2 227 17385086659727605 17524824754618368 = true := end_clear _ _ _ 250 (by decide) fc1113

private theorem fc1115 : twoRange 17844604368795295 17990085588811776 233 247 := two_test _ _ 233 14 (by decide +kernel)

private theorem fc1114 : cleared 2 233 17844604368795295 17990085588811776 = true := end_clear _ _ _ 247 (by decide) fc1115

private theorem fc1096 : cleared 3 107 76586284844615 77543472365568 = true := split_clear 1 107 76586284844615 77543472365568 [109, 163, 167, 173, 179, 193, 199, 227, 233] (by decide +kernel) (cons_results fc1097 (cons_results fc1100 (cons_results fc1102 (cons_results fc1104 (cons_results fc1106 (cons_results fc1108 (cons_results fc1110 (cons_results fc1112 (cons_results fc1114 nil_results)))))))))

private theorem fc1118 : twoRange 12716902082563315 12799062193471488 163 311 := wheel_test _ _ 163 311 0 2 82160110908173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1117 : cleared 2 163 12716902082563315 12799062193471488 = true := end_clear _ _ _ 311 (by decide) fc1118

private theorem fc1120 : twoRange 13028973299313335 13115088420470784 167 304 := two_test _ _ 167 137 (by decide +kernel)

private theorem fc1119 : cleared 2 167 13028973299313335 13115088420470784 = true := end_clear _ _ _ 304 (by decide) fc1120

private theorem fc1122 : twoRange 13497080124438365 13589127760969728 173 295 := two_test _ _ 173 122 (by decide +kernel)

private theorem fc1121 : cleared 2 173 13497080124438365 13589127760969728 = true := end_clear _ _ _ 295 (by decide) fc1122

private theorem fc1124 : twoRange 13965186949563395 14063167101468672 179 287 := two_test _ _ 179 108 (by decide +kernel)

private theorem fc1123 : cleared 2 179 13965186949563395 14063167101468672 = true := end_clear _ _ _ 287 (by decide) fc1124

private theorem fc1126 : twoRange 15057436208188465 15169258895966208 193 271 := two_test _ _ 193 78 (by decide +kernel)

private theorem fc1125 : cleared 2 193 15057436208188465 15169258895966208 = true := end_clear _ _ _ 271 (by decide) fc1126

private theorem fc1128 : twoRange 15525543033313495 15643298236465152 199 265 := two_test _ _ 199 66 (by decide +kernel)

private theorem fc1127 : cleared 2 199 15525543033313495 15643298236465152 = true := end_clear _ _ _ 265 (by decide) fc1128

private theorem fc1130 : twoRange 17710041550563635 17855481825460224 227 245 := two_test _ _ 227 18 (by decide +kernel)

private theorem fc1129 : cleared 2 227 17710041550563635 17855481825460224 = true := end_clear _ _ _ 245 (by decide) fc1130

private theorem fc1132 : twoRange 18178148375688665 18329521165959168 233 242 := two_test _ _ 233 9 (by decide +kernel)

private theorem fc1131 : cleared 2 233 18178148375688665 18329521165959168 = true := end_clear _ _ _ 242 (by decide) fc1132

private theorem fc1116 : cleared 3 109 78017804187505 79006556749824 = true := split_clear 1 109 78017804187505 79006556749824 [163, 167, 173, 179, 193, 199, 227, 233] (by decide +kernel) (cons_results fc1117 (cons_results fc1119 (cons_results fc1121 (cons_results fc1123 (cons_results fc1125 (cons_results fc1127 (cons_results fc1129 (cons_results fc1131 nil_results))))))))

private theorem fc1133 : cleared 3 163 116668826445535 118509835124736 = true := by decide +kernel

private theorem fc1134 : cleared 3 167 119531865131315 121436003893248 = true := by decide +kernel

private theorem fc1135 : cleared 3 173 123826423159985 125825257046016 = true := by decide +kernel

private theorem fc1136 : cleared 3 179 128120981188655 130214510198784 = true := by decide +kernel

private theorem fc1095 : cleared 4 97 715759671445 731542192128 = true := split_clear 2 97 715759671445 731542192128 [107, 109, 163, 167, 173, 179] (by decide +kernel) (cons_results fc1096 (cons_results fc1116 (cons_results fc1133 (cons_results fc1134 (cons_results fc1135 (cons_results fc1136 nil_results))))))

private theorem fc1140 : twoRange 14027922915817265 14132297838624768 163 270 := two_test _ _ 163 107 (by decide +kernel)

private theorem fc1139 : cleared 2 163 14027922915817265 14132297838624768 = true := end_clear _ _ _ 270 (by decide) fc1140

private theorem fc1142 : twoRange 14372166422953885 14481243464269824 167 265 := two_test _ _ 167 98 (by decide +kernel)

private theorem fc1141 : cleared 2 167 14372166422953885 14481243464269824 = true := end_clear _ _ _ 265 (by decide) fc1142

private theorem fc1144 : twoRange 14888531683658815 15004661902737408 173 258 := two_test _ _ 173 85 (by decide +kernel)

private theorem fc1143 : cleared 2 173 14888531683658815 15004661902737408 = true := end_clear _ _ _ 258 (by decide) fc1144

private theorem fc1146 : twoRange 15404896944363745 15528080341204992 179 252 := two_test _ _ 179 73 (by decide +kernel)

private theorem fc1145 : cleared 2 179 15404896944363745 15528080341204992 = true := end_clear _ _ _ 252 (by decide) fc1146

private theorem fc1148 : twoRange 16609749219341915 16749390030962688 193 239 := two_test _ _ 193 46 (by decide +kernel)

private theorem fc1147 : cleared 2 193 16609749219341915 16749390030962688 = true := end_clear _ _ _ 239 (by decide) fc1148

private theorem fc1150 : twoRange 17126114480046845 17272808469430272 199 235 := two_test _ _ 199 36 (by decide +kernel)

private theorem fc1149 : cleared 2 199 17126114480046845 17272808469430272 = true := end_clear _ _ _ 235 (by decide) fc1150

private theorem fc1138 : cleared 3 109 86060876784155 87236406411264 = true := split_clear 1 109 86060876784155 87236406411264 [163, 167, 173, 179, 193, 199] (by decide +kernel) (cons_results fc1139 (cons_results fc1141 (cons_results fc1143 (cons_results fc1145 (cons_results fc1147 (cons_results fc1149 nil_results))))))

private theorem fc1151 : cleared 3 163 128696540512085 130854609616896 = true := by decide +kernel

private theorem fc1152 : cleared 3 167 131854737825265 134085587632128 = true := by decide +kernel

private theorem fc1153 : cleared 3 173 136592033795035 138932054654976 = true := by decide +kernel

private theorem fc1137 : cleared 4 107 789549328295 807744503808 = true := split_clear 2 107 789549328295 807744503808 [109, 163, 167, 173] (by decide +kernel) (cons_results fc1138 (cons_results fc1151 (cons_results fc1152 (cons_results fc1153 nil_results))))

private theorem fc1154 : cleared 4 109 804307259665 822984966144 = true := by decide +kernel

private theorem fc151 : cleared 5 59 7378965685 7620231168 = true := split_clear 3 59 7378965685 7620231168 [67, 73, 83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc152 (cons_results fc634 (cons_results fc895 (cons_results fc1019 (cons_results fc1095 (cons_results fc1137 (cons_results fc1154 nil_results)))))))

private theorem fc1159 : twoRange 8275740014335885 8293645185712128 163 463 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1160 : twoRange 8275740014335885 8293645185712128 463 926 := wheel_test _ _ 463 926 2 3 17905171376243 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1158 : cleared 2 163 8275740014335885 8293645185712128 = true := end_clear _ _ _ 926 (by decide) (two_split fc1159 fc1160)

private theorem fc1162 : twoRange 8783454125644835 8805598592237568 173 397 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1163 : twoRange 8783454125644835 8805598592237568 397 795 := wheel_test _ _ 397 795 1 3 22144466592733 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1161 : cleared 2 173 8783454125644835 8805598592237568 = true := end_clear _ _ _ 795 (by decide) (two_split fc1162 fc1163)

private theorem fc1165 : twoRange 9088082592430205 9112770636152832 179 369 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1166 : twoRange 9088082592430205 9112770636152832 369 738 := wheel_test _ _ 369 738 1 3 24688043722627 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1164 : cleared 2 179 9088082592430205 9112770636152832 = true := end_clear _ _ _ 738 (by decide) (two_split fc1165 fc1166)

private theorem fc1168 : twoRange 9798882348262735 9829505405288448 193 320 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1169 : twoRange 9798882348262735 9829505405288448 320 641 := wheel_test _ _ 320 641 1 3 30623057025713 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1167 : cleared 2 193 9798882348262735 9829505405288448 = true := end_clear _ _ _ 641 (by decide) (two_split fc1168 fc1169)

private theorem fc1171 : twoRange 10103510815048105 10136677449203712 199 305 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1172 : twoRange 10103510815048105 10136677449203712 305 611 := wheel_test _ _ 305 611 1 2 33166634155607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1170 : cleared 2 199 10103510815048105 10136677449203712 = true := end_clear _ _ _ 611 (by decide) (two_split fc1171 fc1172)

private theorem fc1174 : twoRange 11525110326713165 11570146987474944 227 256 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1175 : twoRange 11525110326713165 11570146987474944 256 513 := wheel_test _ _ 256 513 1 2 45036660761779 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1173 : cleared 2 227 11525110326713165 11570146987474944 = true := end_clear _ _ _ 513 (by decide) (two_split fc1174 fc1175)

private theorem fc1177 : twoRange 11829738793498535 11877319031390208 233 249 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1178 : twoRange 11829738793498535 11877319031390208 249 499 := wheel_test _ _ 249 499 1 2 47580237891673 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1176 : cleared 2 233 11829738793498535 11877319031390208 = true := end_clear _ _ _ 499 (by decide) (two_split fc1177 fc1178)

private theorem fc1180 : twoRange 13048252660640015 13106007207051264 257 453 := wheel_test _ _ 257 453 1 2 57754546411249 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1179 : cleared 2 257 13048252660640015 13106007207051264 = true := end_clear _ _ _ 453 (by decide) fc1180

private theorem fc1182 : twoRange 13352881127425385 13413179250966528 263 444 := wheel_test _ _ 263 444 1 2 60298123541143 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1181 : cleared 2 263 13352881127425385 13413179250966528 = true := end_clear _ _ _ 444 (by decide) fc1182

private theorem fc1184 : twoRange 14368309350043285 14437086064017408 283 419 := two_test _ _ 283 136 (by decide +kernel)

private theorem fc1183 : cleared 2 283 14368309350043285 14437086064017408 = true := end_clear _ _ _ 419 (by decide) fc1184

private theorem fc1186 : twoRange 16094537328493715 16177727646203904 317 388 := two_test _ _ 317 71 (by decide +kernel)

private theorem fc1185 : cleared 2 317 16094537328493715 16177727646203904 = true := end_clear _ _ _ 388 (by decide) fc1186

private theorem fc1188 : twoRange 17617679662420565 17713587865780224 347 369 := two_test _ _ 347 22 (by decide +kernel)

private theorem fc1187 : cleared 2 347 17617679662420565 17713587865780224 = true := end_clear _ _ _ 369 (by decide) fc1188

private theorem fc1190 : twoRange 17719222484682355 17815978547085312 349 368 := two_test _ _ 349 19 (by decide +kernel)

private theorem fc1189 : cleared 2 349 17719222484682355 17815978547085312 = true := end_clear _ _ _ 368 (by decide) fc1190

private theorem fc1192 : twoRange 17922308129205935 18020759909695488 353 366 := two_test _ _ 353 13 (by decide +kernel)

private theorem fc1191 : cleared 2 353 17922308129205935 18020759909695488 = true := end_clear _ _ _ 366 (by decide) fc1192

private theorem fc1193 : cleared 2 359 18226936595991305 18327931953610752 = true := by decide +kernel

private theorem fc1157 : cleared 3 83 50771411130895 51195340652544 = true := split_clear 1 83 50771411130895 51195340652544 [163, 173, 179, 193, 199, 227, 233, 257, 263, 283, 317, 347, 349, 353, 359] (by decide +kernel) (cons_results fc1158 (cons_results fc1161 (cons_results fc1164 (cons_results fc1167 (cons_results fc1170 (cons_results fc1173 (cons_results fc1176 (cons_results fc1179 (cons_results fc1181 (cons_results fc1183 (cons_results fc1185 (cons_results fc1187 (cons_results fc1189 (cons_results fc1191 (cons_results fc1193 nil_results)))))))))))))))

private theorem fc1196 : twoRange 8873986280432455 8900497272471552 163 335 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1197 : twoRange 8873986280432455 8900497272471552 335 671 := wheel_test _ _ 335 671 1 3 26510992039097 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1195 : cleared 2 163 8873986280432455 8900497272471552 = true := end_clear _ _ _ 671 (by decide) (two_split fc1196 fc1197)

private theorem fc1199 : twoRange 9091752814921595 9120262637223936 167 319 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1200 : twoRange 9091752814921595 9120262637223936 319 639 := wheel_test _ _ 319 639 1 3 28509822302341 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1198 : cleared 2 167 9091752814921595 9120262637223936 = true := end_clear _ _ _ 639 (by decide) (two_split fc1199 fc1200)

private theorem fc1202 : twoRange 9418402616655305 9449910684352512 173 299 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1203 : twoRange 9418402616655305 9449910684352512 299 599 := wheel_test _ _ 299 599 1 2 31508067697207 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1201 : cleared 2 173 9418402616655305 9449910684352512 = true := end_clear _ _ _ 599 (by decide) (two_split fc1202 fc1203)

private theorem fc1205 : twoRange 10507235289101005 10548737508114432 193 254 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1206 : twoRange 10507235289101005 10548737508114432 254 508 := wheel_test _ _ 254 508 1 2 41502219013427 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1204 : cleared 2 193 10507235289101005 10548737508114432 = true := end_clear _ _ _ 508 (by decide) (two_split fc1205 fc1206)

private theorem fc1208 : twoRange 10833885090834715 10878385555243008 199 244 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1209 : twoRange 10833885090834715 10878385555243008 244 488 := wheel_test _ _ 244 488 1 2 44500464408293 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1207 : cleared 2 199 10833885090834715 10878385555243008 = true := end_clear _ _ _ 488 (by decide) (two_split fc1208 fc1209)

private theorem fc1211 : twoRange 12358250832258695 12416743108509696 227 424 := wheel_test _ _ 227 424 1 2 58492276251001 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1210 : cleared 2 227 12358250832258695 12416743108509696 = true := end_clear _ _ _ 424 (by decide) fc1211

private theorem fc1213 : twoRange 12684900633992405 12746391155638272 233 414 := wheel_test _ _ 233 414 1 1 61490521645867 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1212 : cleared 2 233 12684900633992405 12746391155638272 = true := end_clear _ _ _ 414 (by decide) fc1213

private theorem fc1215 : twoRange 13991499840927245 14064983344152576 257 382 := two_test _ _ 257 125 (by decide +kernel)

private theorem fc1214 : cleared 2 257 13991499840927245 14064983344152576 = true := end_clear _ _ _ 382 (by decide) fc1215

private theorem fc1217 : twoRange 14318149642660955 14394631391281152 263 376 := two_test _ _ 263 113 (by decide +kernel)

private theorem fc1216 : cleared 2 263 14318149642660955 14394631391281152 = true := end_clear _ _ _ 376 (by decide) fc1217

private theorem fc1219 : twoRange 15406982315106655 15493458215043072 283 358 := two_test _ _ 283 75 (by decide +kernel)

private theorem fc1218 : cleared 2 283 15406982315106655 15493458215043072 = true := end_clear _ _ _ 358 (by decide) fc1219

private theorem fc1221 : twoRange 17257997858264345 17361463815438336 317 335 := two_test _ _ 317 18 (by decide +kernel)

private theorem fc1220 : cleared 2 317 17257997858264345 17361463815438336 = true := end_clear _ _ _ 335 (by decide) fc1221

private theorem fc1194 : cleared 3 89 54441633622285 54941341188096 = true := split_clear 1 89 54441633622285 54941341188096 [163, 167, 173, 193, 199, 227, 233, 257, 263, 283, 317] (by decide +kernel) (cons_results fc1195 (cons_results fc1198 (cons_results fc1201 (cons_results fc1204 (cons_results fc1207 (cons_results fc1210 (cons_results fc1212 (cons_results fc1214 (cons_results fc1216 (cons_results fc1218 (cons_results fc1220 nil_results)))))))))))

private theorem fc1224 : twoRange 6348873206356135 6353216908296192 107 1462 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1225 : twoRange 6348873206356135 6353216908296192 1462 2925 := wheel_test _ _ 1462 2925 6 8 4343701940057 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1223 : cleared 2 107 6348873206356135 6353216908296192 = true := end_clear _ _ _ 2925 (by decide) (two_split fc1224 fc1225)

private theorem fc1227 : twoRange 6467543733577745 6473088925433856 109 1167 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1228 : twoRange 6467543733577745 6473088925433856 1167 2334 := wheel_test _ _ 1167 2334 5 7 5545191856111 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1226 : cleared 2 109 6467543733577745 6473088925433856 = true := end_clear _ _ _ 2334 (by decide) (two_split fc1227 fc1228)

private theorem fc1230 : twoRange 9671647968561215 9709633388150784 163 255 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1231 : twoRange 9671647968561215 9709633388150784 255 511 := wheel_test _ _ 255 511 1 2 37985419589569 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1229 : cleared 2 163 9671647968561215 9709633388150784 = true := end_clear _ _ _ 511 (by decide) (two_split fc1230 fc1231)

private theorem fc1233 : twoRange 9908989023004435 9949377422426112 167 246 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1234 : twoRange 9908989023004435 9949377422426112 246 492 := wheel_test _ _ 246 492 1 2 40388399421677 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1232 : cleared 2 167 9908989023004435 9949377422426112 = true := end_clear _ _ _ 492 (by decide) (two_split fc1233 fc1234)

private theorem fc1236 : twoRange 10265000604669265 10308993473839104 173 234 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1237 : twoRange 10265000604669265 10308993473839104 234 468 := wheel_test _ _ 234 468 1 2 43992869169839 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1235 : cleared 2 173 10265000604669265 10308993473839104 = true := end_clear _ _ _ 468 (by decide) (two_split fc1236 fc1237)

private theorem fc1239 : twoRange 10621012186334095 10668609525252096 179 224 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1240 : twoRange 10621012186334095 10668609525252096 224 448 := wheel_test _ _ 224 448 1 2 47597338918001 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1238 : cleared 2 179 10621012186334095 10668609525252096 = true := end_clear _ _ _ 448 (by decide) (two_split fc1239 fc1240)

private theorem fc1242 : twoRange 11451705876885365 11507713645215744 193 205 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1243 : twoRange 11451705876885365 11507713645215744 205 410 := wheel_test _ _ 205 410 0 2 56007768330379 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1241 : cleared 2 193 11451705876885365 11507713645215744 = true := end_clear _ _ _ 410 (by decide) (two_split fc1242 fc1243)

private theorem fc1245 : twoRange 11807717458550195 11867329696628736 199 398 := wheel_test _ _ 199 398 0 2 59612238078541 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1244 : cleared 2 199 11807717458550195 11867329696628736 = true := end_clear _ _ _ 398 (by decide) fc1245

private theorem fc1247 : twoRange 13469104839652735 13545537936556032 227 354 := two_test _ _ 227 127 (by decide +kernel)

private theorem fc1246 : cleared 2 227 13469104839652735 13545537936556032 = true := end_clear _ _ _ 354 (by decide) fc1247

private theorem fc1249 : twoRange 13825116421317565 13905153987969024 233 347 := two_test _ _ 233 114 (by decide +kernel)

private theorem fc1248 : cleared 2 233 13825116421317565 13905153987969024 = true := end_clear _ _ _ 347 (by decide) fc1249

private theorem fc1251 : twoRange 15249162747976885 15343618193620992 257 324 := two_test _ _ 257 67 (by decide +kernel)

private theorem fc1250 : cleared 2 257 15249162747976885 15343618193620992 = true := end_clear _ _ _ 324 (by decide) fc1251

private theorem fc1253 : twoRange 15605174329641715 15703234245033984 263 320 := two_test _ _ 263 57 (by decide +kernel)

private theorem fc1252 : cleared 2 263 15605174329641715 15703234245033984 = true := end_clear _ _ _ 320 (by decide) fc1253

private theorem fc1255 : twoRange 16791879601857815 16901954416410624 283 307 := two_test _ _ 283 24 (by decide +kernel)

private theorem fc1254 : cleared 2 283 16791879601857815 16901954416410624 = true := end_clear _ _ _ 307 (by decide) fc1255

private theorem fc1222 : cleared 3 97 59335263610805 59936008568832 = true := split_clear 1 97 59335263610805 59936008568832 [107, 109, 163, 167, 173, 179, 193, 199, 227, 233, 257, 263, 283] (by decide +kernel) (cons_results fc1223 (cons_results fc1226 (cons_results fc1229 (cons_results fc1232 (cons_results fc1235 (cons_results fc1238 (cons_results fc1241 (cons_results fc1244 (cons_results fc1246 (cons_results fc1248 (cons_results fc1250 (cons_results fc1252 (cons_results fc1254 nil_results)))))))))))))

private theorem fc1258 : twoRange 7134300819513595 7147369021833216 109 546 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1259 : twoRange 7134300819513595 7147369021833216 546 1093 := wheel_test _ _ 546 1093 2 4 13068202319621 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1257 : cleared 2 109 7134300819513595 7147369021833216 = true := end_clear _ _ _ 1093 (by decide) (two_split fc1258 fc1259)

private theorem fc1261 : twoRange 10668725078722165 10721053532749824 163 204 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1262 : twoRange 10668725078722165 10721053532749824 204 409 := wheel_test _ _ 204 409 0 2 52328454027659 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1260 : cleared 2 163 10668725078722165 10721053532749824 = true := end_clear _ _ _ 409 (by decide) (two_split fc1261 fc1262)

private theorem fc1264 : twoRange 10930534283107985 10985770903928832 167 198 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1265 : twoRange 10930534283107985 10985770903928832 198 397 := wheel_test _ _ 198 397 0 2 55236620820847 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1263 : cleared 2 167 10930534283107985 10985770903928832 = true := end_clear _ _ _ 397 (by decide) (two_split fc1264 fc1265)

private theorem fc1267 : twoRange 11323248089686715 11382846960697344 173 190 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1268 : twoRange 11323248089686715 11382846960697344 190 381 := wheel_test _ _ 190 381 0 2 59598871010629 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1266 : cleared 2 173 11323248089686715 11382846960697344 = true := end_clear _ _ _ 381 (by decide) (two_split fc1267 fc1268)

private theorem fc1270 : twoRange 11715961896265445 11779923017465856 179 184 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1271 : twoRange 11715961896265445 11779923017465856 184 368 := wheel_test _ _ 184 368 0 2 63961121200411 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1269 : cleared 2 179 11715961896265445 11779923017465856 = true := end_clear _ _ _ 368 (by decide) (two_split fc1270 fc1271)

private theorem fc1273 : twoRange 12632294111615815 12706433816592384 193 342 := wheel_test _ _ 193 342 0 2 74139704976569 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1272 : cleared 2 193 12632294111615815 12706433816592384 = true := end_clear _ _ _ 342 (by decide) fc1273

private theorem fc1275 : twoRange 13025007918194545 13103509873360896 199 333 := two_test _ _ 199 134 (by decide +kernel)

private theorem fc1274 : cleared 2 199 13025007918194545 13103509873360896 = true := end_clear _ _ _ 333 (by decide) fc1275

private theorem fc1277 : twoRange 14857672348895285 14956531471613952 227 302 := two_test _ _ 227 75 (by decide +kernel)

private theorem fc1276 : cleared 2 227 14857672348895285 14956531471613952 = true := end_clear _ _ _ 302 (by decide) fc1277

private theorem fc1279 : twoRange 15250386155474015 15353607528382464 233 297 := two_test _ _ 233 64 (by decide +kernel)

private theorem fc1278 : cleared 2 233 15250386155474015 15353607528382464 = true := end_clear _ _ _ 297 (by decide) fc1279

private theorem fc1281 : twoRange 16821241381788935 16941911755456512 257 280 := two_test _ _ 257 23 (by decide +kernel)

private theorem fc1280 : cleared 2 257 16821241381788935 16941911755456512 = true := end_clear _ _ _ 280 (by decide) fc1281

private theorem fc1283 : twoRange 17213955188367665 17338987812225024 263 277 := two_test _ _ 263 14 (by decide +kernel)

private theorem fc1282 : cleared 2 263 17213955188367665 17338987812225024 = true := end_clear _ _ _ 277 (by decide) fc1283

private theorem fc1256 : cleared 3 107 65452301096455 66179342794752 = true := split_clear 1 107 65452301096455 66179342794752 [109, 163, 167, 173, 179, 193, 199, 227, 233, 257, 263] (by decide +kernel) (cons_results fc1257 (cons_results fc1260 (cons_results fc1263 (cons_results fc1266 (cons_results fc1269 (cons_results fc1272 (cons_results fc1274 (cons_results fc1276 (cons_results fc1278 (cons_results fc1280 (cons_results fc1282 nil_results)))))))))))

private theorem fc1286 : twoRange 10868140500754355 10923337561669632 163 197 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1287 : twoRange 10868140500754355 10923337561669632 197 395 := wheel_test _ _ 197 395 0 2 55197060915277 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1285 : cleared 2 163 10868140500754355 10923337561669632 = true := end_clear _ _ _ 395 (by decide) (two_split fc1286 fc1287)

private theorem fc1289 : twoRange 11134843335128695 11193049600229376 167 192 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1290 : twoRange 11134843335128695 11193049600229376 192 384 := wheel_test _ _ 192 384 0 2 58206265100681 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1288 : cleared 2 167 11134843335128695 11193049600229376 = true := end_clear _ _ _ 384 (by decide) (two_split fc1289 fc1290)

private theorem fc1292 : twoRange 11534897586690205 11597617658068992 173 184 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1293 : twoRange 11534897586690205 11597617658068992 184 369 := wheel_test _ _ 184 369 0 2 62720071378787 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1291 : cleared 2 173 11534897586690205 11597617658068992 = true := end_clear _ _ _ 369 (by decide) (two_split fc1292 fc1293)

private theorem fc1295 : twoRange 11934951838251715 12002185715908608 179 357 := wheel_test _ _ 179 357 0 2 67233877656893 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1294 : cleared 2 179 11934951838251715 12002185715908608 = true := end_clear _ _ _ 357 (by decide) fc1295

private theorem fc1297 : twoRange 12868411758561905 12946177850867712 193 332 := two_test _ _ 193 139 (by decide +kernel)

private theorem fc1296 : cleared 2 193 12868411758561905 12946177850867712 = true := end_clear _ _ _ 332 (by decide) fc1297

private theorem fc1299 : twoRange 13268466010123415 13350745908707328 199 324 := two_test _ _ 199 125 (by decide +kernel)

private theorem fc1298 : cleared 2 199 13268466010123415 13350745908707328 = true := end_clear _ _ _ 324 (by decide) fc1299

private theorem fc1301 : twoRange 15135385850743795 15238730178625536 227 294 := two_test _ _ 227 67 (by decide +kernel)

private theorem fc1300 : cleared 2 227 15135385850743795 15238730178625536 = true := end_clear _ _ _ 294 (by decide) fc1301

private theorem fc1303 : twoRange 15535440102305305 15643298236465152 233 290 := two_test _ _ 233 57 (by decide +kernel)

private theorem fc1302 : cleared 2 233 15535440102305305 15643298236465152 = true := end_clear _ _ _ 290 (by decide) fc1303

private theorem fc1305 : twoRange 17135657108551345 17261570467823616 257 274 := two_test _ _ 257 17 (by decide +kernel)

private theorem fc1304 : cleared 2 257 17135657108551345 17261570467823616 = true := end_clear _ _ _ 274 (by decide) fc1305

private theorem fc1306 : cleared 2 263 17535711360112855 17666138525663232 = true := by decide +kernel

private theorem fc1284 : cleared 3 109 66675708593585 67428009639936 = true := split_clear 1 109 66675708593585 67428009639936 [163, 167, 173, 179, 193, 199, 227, 233, 257, 263] (by decide +kernel) (cons_results fc1285 (cons_results fc1288 (cons_results fc1291 (cons_results fc1294 (cons_results fc1296 (cons_results fc1298 (cons_results fc1300 (cons_results fc1302 (cons_results fc1304 (cons_results fc1306 nil_results))))))))))

private theorem fc1307 : cleared 3 163 99707711016095 101142014459904 = true := by decide +kernel

private theorem fc1308 : cleared 3 167 102154526010355 103639348150272 = true := by decide +kernel

private theorem fc1309 : cleared 3 173 105824748501745 107385348685824 = true := by decide +kernel

private theorem fc1310 : cleared 3 179 109494970993135 111131349221376 = true := by decide +kernel

private theorem fc1311 : cleared 3 193 118058823473045 119872017137664 = true := by decide +kernel

private theorem fc1156 : cleared 4 73 611703748565 624333422592 = true := split_clear 2 73 611703748565 624333422592 [83, 89, 97, 107, 109, 163, 167, 173, 179, 193] (by decide +kernel) (cons_results fc1157 (cons_results fc1194 (cons_results fc1222 (cons_results fc1256 (cons_results fc1284 (cons_results fc1307 (cons_results fc1308 (cons_results fc1309 (cons_results fc1310 (cons_results fc1311 nil_results))))))))))

private theorem fc1315 : twoRange 6004240990315295 6006919969898496 97 2242 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1316 : twoRange 6004240990315295 6006919969898496 2242 4484 := wheel_test _ _ 2242 4484 10 12 2678979583201 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1314 : cleared 2 97 6004240990315295 6006919969898496 = true := end_clear _ _ _ 4484 (by decide) (two_split fc1315 fc1316)

private theorem fc1318 : twoRange 6623234906842645 6632640800096256 107 705 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1319 : twoRange 6623234906842645 6632640800096256 705 1410 := wheel_test _ _ 705 1410 3 4 9405893253611 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1317 : cleared 2 107 6623234906842645 6632640800096256 = true := end_clear _ _ _ 1410 (by decide) (two_split fc1318 fc1319)

private theorem fc1321 : twoRange 6747033690148115 6757784966135808 109 628 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1322 : twoRange 6747033690148115 6757784966135808 628 1257 := wheel_test _ _ 628 1257 2 4 10751275987693 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1320 : cleared 2 109 6747033690148115 6757784966135808 = true := end_clear _ _ _ 1257 (by decide) (two_split fc1321 fc1322)

private theorem fc1324 : twoRange 10089600839395805 10136677449203712 163 215 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1325 : twoRange 10089600839395805 10136677449203712 215 430 := wheel_test _ _ 215 430 1 2 47076609807907 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1323 : cleared 2 163 10089600839395805 10136677449203712 = true := end_clear _ _ _ 430 (by decide) (two_split fc1324 fc1325)

private theorem fc1327 : twoRange 10708594755923155 10762398279401472 173 200 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1328 : twoRange 10708594755923155 10762398279401472 200 400 := wheel_test _ _ 200 400 0 2 53803523478317 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1326 : cleared 2 173 10708594755923155 10762398279401472 = true := end_clear _ _ _ 400 (by decide) (two_split fc1327 fc1328)

private theorem fc1330 : twoRange 11946582588977855 12013839939796992 193 357 := wheel_test _ _ 193 357 0 2 67257350819137 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1329 : cleared 2 193 11946582588977855 12013839939796992 = true := end_clear _ _ _ 357 (by decide) fc1330

private theorem fc1332 : twoRange 12317978938894265 12389272437915648 199 347 := wheel_test _ _ 199 347 0 2 71293499021383 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1331 : cleared 2 199 12317978938894265 12389272437915648 = true := end_clear _ _ _ 347 (by decide) fc1332

private theorem fc1334 : twoRange 14051161905170845 14141290762469376 227 313 := two_test _ _ 227 86 (by decide +kernel)

private theorem fc1333 : cleared 2 227 14051161905170845 14141290762469376 = true := end_clear _ _ _ 313 (by decide) fc1334

private theorem fc1336 : twoRange 14422558255087255 14516723260588032 233 308 := two_test _ _ 233 75 (by decide +kernel)

private theorem fc1335 : cleared 2 233 14422558255087255 14516723260588032 = true := end_clear _ _ _ 308 (by decide) fc1336

private theorem fc1338 : twoRange 15908143654752895 16018453253062656 257 290 := two_test _ _ 257 33 (by decide +kernel)

private theorem fc1337 : cleared 2 257 15908143654752895 16018453253062656 = true := end_clear _ _ _ 290 (by decide) fc1338

private theorem fc1340 : twoRange 16279540004669305 16393885751181312 263 286 := two_test _ _ 263 23 (by decide +kernel)

private theorem fc1339 : cleared 2 263 16279540004669305 16393885751181312 = true := end_clear _ _ _ 286 (by decide) fc1340

private theorem fc1313 : cleared 3 89 61899391652735 62572083019776 = true := split_clear 1 89 61899391652735 62572083019776 [97, 107, 109, 163, 173, 193, 199, 227, 233, 257, 263] (by decide +kernel) (cons_results fc1314 (cons_results fc1317 (cons_results fc1320 (cons_results fc1323 (cons_results fc1326 (cons_results fc1329 (cons_results fc1331 (cons_results fc1333 (cons_results fc1335 (cons_results fc1337 (cons_results fc1339 nil_results)))))))))))

private theorem fc1343 : twoRange 7218581864761085 7235608145559552 107 424 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1344 : twoRange 7218581864761085 7235608145559552 424 849 := wheel_test _ _ 424 849 2 3 17026280798467 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1342 : cleared 2 107 7218581864761085 7235608145559552 = true := end_clear _ _ _ 849 (by decide) (two_split fc1343 fc1344)

private theorem fc1346 : twoRange 7353508628588395 7372129053966336 109 395 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1347 : twoRange 7353508628588395 7372129053966336 395 791 := wheel_test _ _ 395 791 1 3 18620425377941 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1345 : cleared 2 109 7353508628588395 7372129053966336 = true := end_clear _ _ _ 791 (by decide) (two_split fc1346 fc1347)

private theorem fc1349 : twoRange 10996531251925765 11058193580949504 163 179 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1350 : twoRange 10996531251925765 11058193580949504 179 358 := wheel_test _ _ 179 358 0 2 61662329023739 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1348 : cleared 2 163 10996531251925765 11058193580949504 = true := end_clear _ _ _ 358 (by decide) (two_split fc1349 fc1350)

private theorem fc1352 : twoRange 11671165071062315 11740798122983424 173 337 := wheel_test _ _ 173 337 0 2 69633051921109 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1351 : cleared 2 173 11671165071062315 11740798122983424 = true := end_clear _ _ _ 337 (by decide) fc1352

private theorem fc1354 : twoRange 12075945362544245 12150360848203776 179 326 := wheel_test _ _ 179 326 0 2 74415485659531 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1353 : cleared 2 179 12075945362544245 12150360848203776 = true := end_clear _ _ _ 326 (by decide) fc1354

private theorem fc1356 : twoRange 13020432709335415 13106007207051264 193 306 := two_test _ _ 193 113 (by decide +kernel)

private theorem fc1355 : cleared 2 193 13020432709335415 13106007207051264 = true := end_clear _ _ _ 306 (by decide) fc1356

private theorem fc1358 : twoRange 13425213000817345 13515569932271616 199 299 := two_test _ _ 199 100 (by decide +kernel)

private theorem fc1357 : cleared 2 199 13425213000817345 13515569932271616 = true := end_clear _ _ _ 299 (by decide) fc1358

private theorem fc1360 : twoRange 15314187694399685 15426862649966592 227 273 := two_test _ _ 227 46 (by decide +kernel)

private theorem fc1359 : cleared 2 227 15314187694399685 15426862649966592 = true := end_clear _ _ _ 273 (by decide) fc1360

private theorem fc1362 : twoRange 15718967985881615 15836425375186944 233 269 := two_test _ _ 233 36 (by decide +kernel)

private theorem fc1361 : cleared 2 233 15718967985881615 15836425375186944 = true := end_clear _ _ _ 269 (by decide) fc1362

private theorem fc1341 : cleared 3 97 67463381913655 68260454203392 = true := split_clear 1 97 67463381913655 68260454203392 [107, 109, 163, 173, 179, 193, 199, 227, 233] (by decide +kernel) (cons_results fc1342 (cons_results fc1345 (cons_results fc1348 (cons_results fc1351 (cons_results fc1353 (cons_results fc1355 (cons_results fc1357 (cons_results fc1359 (cons_results fc1361 nil_results)))))))))

private theorem fc1365 : twoRange 8111602301638745 8140059163754496 109 286 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1366 : twoRange 8111602301638745 8140059163754496 286 572 := wheel_test _ _ 286 572 1 2 28456862115751 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1364 : cleared 2 109 8111602301638745 8140059163754496 = true := end_clear _ _ _ 572 (by decide) (two_split fc1365 fc1366)

private theorem fc1368 : twoRange 12130194267588215 12210088745631744 163 305 := wheel_test _ _ 163 305 0 2 79894478043529 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1367 : cleared 2 163 12130194267588215 12210088745631744 = true := end_clear _ _ _ 305 (by decide) fc1368

private theorem fc1370 : twoRange 12874377964986265 12963797927460864 173 289 := two_test _ _ 173 116 (by decide +kernel)

private theorem fc1369 : cleared 2 173 12874377964986265 12963797927460864 = true := end_clear _ _ _ 289 (by decide) fc1370

private theorem fc1372 : twoRange 13320888183425095 13416023436558336 179 282 := two_test _ _ 179 103 (by decide +kernel)

private theorem fc1371 : cleared 2 179 13320888183425095 13416023436558336 = true := end_clear _ _ _ 282 (by decide) fc1372

private theorem fc1374 : twoRange 14362745359782365 14471216291119104 193 266 := two_test _ _ 193 73 (by decide +kernel)

private theorem fc1373 : cleared 2 193 14362745359782365 14471216291119104 = true := end_clear _ _ _ 266 (by decide) fc1374

private theorem fc1376 : twoRange 14809255578221195 14923441800216576 199 261 := two_test _ _ 199 62 (by decide +kernel)

private theorem fc1375 : cleared 2 199 14809255578221195 14923441800216576 = true := end_clear _ _ _ 261 (by decide) fc1376

private theorem fc1378 : twoRange 16892969930935735 17033827509338112 227 241 := two_test _ _ 227 14 (by decide +kernel)

private theorem fc1377 : cleared 2 227 16892969930935735 17033827509338112 = true := end_clear _ _ _ 241 (by decide) fc1378

private theorem fc1379 : cleared 2 233 17339480149374565 17486053018435584 = true := by decide +kernel

private theorem fc1363 : cleared 3 107 74418369739805 75370918182912 = true := split_clear 1 107 74418369739805 75370918182912 [109, 163, 173, 179, 193, 199, 227, 233] (by decide +kernel) (cons_results fc1364 (cons_results fc1367 (cons_results fc1369 (cons_results fc1371 (cons_results fc1373 (cons_results fc1375 (cons_results fc1377 (cons_results fc1379 nil_results))))))))

private theorem fc1382 : twoRange 12356926870720705 12440467778568192 163 297 := two_test _ _ 163 134 (by decide +kernel)

private theorem fc1381 : cleared 2 163 12356926870720705 12440467778568192 = true := end_clear _ _ _ 297 (by decide) fc1382

private theorem fc1384 : twoRange 13115020543771055 13208397888356352 173 282 := two_test _ _ 173 109 (by decide +kernel)

private theorem fc1383 : cleared 2 173 13115020543771055 13208397888356352 = true := end_clear _ _ _ 282 (by decide) fc1384

private theorem fc1386 : twoRange 13569876747601265 13669155954229248 179 275 := two_test _ _ 179 96 (by decide +kernel)

private theorem fc1385 : cleared 2 179 13569876747601265 13669155954229248 = true := end_clear _ _ _ 275 (by decide) fc1386

private theorem fc1388 : twoRange 14631207889871755 14744258107932672 193 260 := two_test _ _ 193 67 (by decide +kernel)

private theorem fc1387 : cleared 2 193 14631207889871755 14744258107932672 = true := end_clear _ _ _ 260 (by decide) fc1388

private theorem fc1390 : twoRange 15086064093701965 15205016173805568 199 255 := two_test _ _ 199 56 (by decide +kernel)

private theorem fc1389 : cleared 2 199 15086064093701965 15205016173805568 = true := end_clear _ _ _ 255 (by decide) fc1390

private theorem fc1392 : twoRange 17208726378242945 17355220481212416 227 236 := two_test _ _ 227 9 (by decide +kernel)

private theorem fc1391 : cleared 2 227 17208726378242945 17355220481212416 = true := end_clear _ _ _ 236 (by decide) fc1392

private theorem fc1393 : cleared 2 233 17663582582073155 17815978547085312 = true := by decide +kernel

private theorem fc1380 : cleared 3 109 75809367305035 76793010978816 = true := split_clear 1 109 75809367305035 76793010978816 [163, 173, 179, 193, 199, 227, 233] (by decide +kernel) (cons_results fc1381 (cons_results fc1383 (cons_results fc1385 (cons_results fc1387 (cons_results fc1389 (cons_results fc1391 (cons_results fc1393 nil_results)))))))

private theorem fc1394 : cleared 3 163 113366301566245 115189516468224 = true := by decide +kernel

private theorem fc1395 : cleared 3 173 120321289392395 122299980447744 = true := by decide +kernel

private theorem fc1396 : cleared 3 179 124494282088085 126566258835456 = true := by decide +kernel

private theorem fc1312 : cleared 4 83 695498782615 711046397952 = true := split_clear 2 83 695498782615 711046397952 [89, 97, 107, 109, 163, 173, 179] (by decide +kernel) (cons_results fc1313 (cons_results fc1341 (cons_results fc1363 (cons_results fc1380 (cons_results fc1394 (cons_results fc1395 (cons_results fc1396 nil_results)))))))

private theorem fc1400 : twoRange 7740407059804055 7765042887917568 107 315 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1401 : twoRange 7740407059804055 7765042887917568 315 630 := wheel_test _ _ 315 630 1 3 24635828113513 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1399 : cleared 2 107 7740407059804055 7765042887917568 = true := end_clear _ _ _ 630 (by decide) (two_split fc1400 fc1401)

private theorem fc1403 : twoRange 7885087565594785 7911553131085824 109 298 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1404 : twoRange 7885087565594785 7911553131085824 298 597 := wheel_test _ _ 298 597 1 2 26465565491039 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1402 : cleared 2 109 7885087565594785 7911553131085824 = true := end_clear _ _ _ 597 (by decide) (two_split fc1403 fc1404)

private theorem fc1406 : twoRange 11791461221944495 11867329696628736 163 312 := wheel_test _ _ 163 312 0 2 75868474684241 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1405 : cleared 2 163 11791461221944495 11867329696628736 = true := end_clear _ _ _ 312 (by decide) fc1406

private theorem fc1408 : twoRange 12080822233525955 12160350182965248 167 305 := two_test _ _ 167 138 (by decide +kernel)

private theorem fc1407 : cleared 2 167 12080822233525955 12160350182965248 = true := end_clear _ _ _ 305 (by decide) fc1408

private theorem fc1410 : twoRange 12514863750898145 12599880912470016 173 296 := two_test _ _ 173 123 (by decide +kernel)

private theorem fc1409 : cleared 2 173 12514863750898145 12599880912470016 = true := end_clear _ _ _ 296 (by decide) fc1410

private theorem fc1412 : twoRange 13961668808805445 14064983344152576 193 272 := two_test _ _ 193 79 (by decide +kernel)

private theorem fc1411 : cleared 2 193 13961668808805445 14064983344152576 = true := end_clear _ _ _ 272 (by decide) fc1412

private theorem fc1414 : twoRange 14395710326177635 14504514073657344 199 266 := two_test _ _ 199 67 (by decide +kernel)

private theorem fc1413 : cleared 2 199 14395710326177635 14504514073657344 = true := end_clear _ _ _ 266 (by decide) fc1414

private theorem fc1416 : twoRange 16421237407247855 16555657478012928 227 246 := two_test _ _ 227 19 (by decide +kernel)

private theorem fc1415 : cleared 2 227 16421237407247855 16555657478012928 = true := end_clear _ _ _ 246 (by decide) fc1416

private theorem fc1418 : twoRange 16855278924620045 16995188207517696 233 242 := two_test _ _ 233 9 (by decide +kernel)

private theorem fc1417 : cleared 2 233 16855278924620045 16995188207517696 = true := end_clear _ _ _ 242 (by decide) fc1418

private theorem fc1398 : cleared 3 97 72340252895365 73255121584128 = true := split_clear 1 97 72340252895365 73255121584128 [107, 109, 163, 167, 173, 193, 199, 227, 233] (by decide +kernel) (cons_results fc1399 (cons_results fc1402 (cons_results fc1405 (cons_results fc1407 (cons_results fc1409 (cons_results fc1411 (cons_results fc1413 (cons_results fc1415 (cons_results fc1417 nil_results)))))))))

private theorem fc1421 : twoRange 8697983190913835 8735673248907264 109 231 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1422 : twoRange 8697983190913835 8735673248907264 231 463 := wheel_test _ _ 231 463 1 2 37690057993429 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1420 : cleared 2 109 8697983190913835 8735673248907264 = true := end_clear _ _ _ 463 (by decide) (two_split fc1421 fc1422)

private theorem fc1424 : twoRange 13007075780907845 13103509873360896 163 271 := two_test _ _ 163 108 (by decide +kernel)

private theorem fc1423 : cleared 2 163 13007075780907845 13103509873360896 = true := end_clear _ _ _ 271 (by decide) fc1424

private theorem fc1426 : twoRange 13326267824611105 13427053327024128 167 266 := two_test _ _ 167 99 (by decide +kernel)

private theorem fc1425 : cleared 2 167 13326267824611105 13427053327024128 = true := end_clear _ _ _ 266 (by decide) fc1426

private theorem fc1428 : twoRange 13805055890165995 13912368507518976 173 259 := two_test _ _ 173 86 (by decide +kernel)

private theorem fc1427 : cleared 2 173 13805055890165995 13912368507518976 = true := end_clear _ _ _ 259 (by decide) fc1428

private theorem fc1430 : twoRange 15401016108682295 15530085775835136 193 240 := two_test _ _ 193 47 (by decide +kernel)

private theorem fc1429 : cleared 2 193 15401016108682295 15530085775835136 = true := end_clear _ _ _ 240 (by decide) fc1430

private theorem fc1432 : twoRange 15879804174237185 16015400956329984 199 236 := two_test _ _ 199 37 (by decide +kernel)

private theorem fc1431 : cleared 2 199 15879804174237185 16015400956329984 = true := end_clear _ _ _ 236 (by decide) fc1432

private theorem fc1419 : cleared 3 107 79798010925815 80885863415808 = true := split_clear 1 107 79798010925815 80885863415808 [109, 163, 167, 173, 193, 199] (by decide +kernel) (cons_results fc1420 (cons_results fc1423 (cons_results fc1425 (cons_results fc1427 (cons_results fc1429 (cons_results fc1431 nil_results))))))

private theorem fc1435 : twoRange 13250198692700515 13350745908707328 163 265 := two_test _ _ 163 102 (by decide +kernel)

private theorem fc1434 : cleared 2 163 13250198692700515 13350745908707328 = true := end_clear _ _ _ 265 (by decide) fc1435

private theorem fc1437 : twoRange 13575356942828135 13680393955835904 167 260 := two_test _ _ 167 93 (by decide +kernel)

private theorem fc1436 : cleared 2 167 13575356942828135 13680393955835904 = true := end_clear _ _ _ 260 (by decide) fc1437

private theorem fc1439 : twoRange 14063094318019565 14174866026528768 173 253 := two_test _ _ 173 80 (by decide +kernel)

private theorem fc1438 : cleared 2 173 14063094318019565 14174866026528768 = true := end_clear _ _ _ 253 (by decide) fc1439

private theorem fc1441 : twoRange 15688885568657665 15823106262171648 193 235 := two_test _ _ 193 42 (by decide +kernel)

private theorem fc1440 : cleared 2 193 15688885568657665 15823106262171648 = true := end_clear _ _ _ 235 (by decide) fc1441

private theorem fc1443 : twoRange 16176622943849095 16317578332864512 199 231 := two_test _ _ 199 32 (by decide +kernel)

private theorem fc1442 : cleared 2 199 16176622943849095 16317578332864512 = true := end_clear _ _ _ 231 (by decide) fc1443

private theorem fc1433 : cleared 3 109 81289562531905 82412011782144 = true := split_clear 1 109 81289562531905 82412011782144 [163, 167, 173, 193, 199] (by decide +kernel) (cons_results fc1434 (cons_results fc1436 (cons_results fc1438 (cons_results fc1440 (cons_results fc1442 nil_results)))))

private theorem fc1444 : cleared 3 163 121561455896335 123618017673216 = true := by decide +kernel

private theorem fc1445 : cleared 3 167 124544559108515 126670314405888 = true := by decide +kernel

private theorem fc1446 : cleared 3 173 129019213926785 131248759504896 = true := by decide +kernel

private theorem fc1397 : cleared 4 89 745775803045 763074183168 = true := split_clear 2 89 745775803045 763074183168 [97, 107, 109, 163, 167, 173] (by decide +kernel) (cons_results fc1398 (cons_results fc1419 (cons_results fc1433 (cons_results fc1444 (cons_results fc1445 (cons_results fc1446 nil_results))))))

private theorem fc1450 : twoRange 9479824376613955 9529825362444288 109 190 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1451 : twoRange 9479824376613955 9529825362444288 190 381 := wheel_test _ _ 190 381 0 2 50000985830333 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1449 : cleared 2 109 9479824376613955 9529825362444288 = true := end_clear _ _ _ 381 (by decide) (two_split fc1450 fc1451)

private theorem fc1453 : twoRange 14176251132000685 14294738043666432 163 241 := two_test _ _ 163 78 (by decide +kernel)

private theorem fc1452 : cleared 2 163 14176251132000685 14294738043666432 = true := end_clear _ _ _ 241 (by decide) fc1453

private theorem fc1455 : twoRange 14524134595362665 14647694538571776 167 237 := two_test _ _ 167 70 (by decide +kernel)

private theorem fc1454 : cleared 2 167 14524134595362665 14647694538571776 = true := end_clear _ _ _ 237 (by decide) fc1455

private theorem fc1457 : twoRange 15045959790405635 15177129280929792 173 231 := two_test _ _ 173 58 (by decide +kernel)

private theorem fc1456 : cleared 2 173 15045959790405635 15177129280929792 = true := end_clear _ _ _ 231 (by decide) fc1457

private theorem fc1459 : twoRange 15567784985448605 15706564023287808 179 226 := two_test _ _ 179 47 (by decide +kernel)

private theorem fc1458 : cleared 2 179 15567784985448605 15706564023287808 = true := end_clear _ _ _ 226 (by decide) fc1459

private theorem fc1461 : twoRange 16785377107215535 16941911755456512 193 216 := two_test _ _ 193 23 (by decide +kernel)

private theorem fc1460 : cleared 2 193 16785377107215535 16941911755456512 = true := end_clear _ _ _ 216 (by decide) fc1461

private theorem fc1463 : twoRange 17307202302258505 17471346497814528 199 212 := two_test _ _ 199 13 (by decide +kernel)

private theorem fc1462 : cleared 2 199 17307202302258505 17471346497814528 = true := end_clear _ _ _ 212 (by decide) fc1463

private theorem fc1448 : cleared 3 107 86970865840495 88239123726336 = true := split_clear 1 107 86970865840495 88239123726336 [109, 163, 167, 173, 179, 193, 199] (by decide +kernel) (cons_results fc1449 (cons_results fc1452 (cons_results fc1454 (cons_results fc1456 (cons_results fc1458 (cons_results fc1460 (cons_results fc1462 nil_results)))))))

private theorem fc1464 : cleared 3 109 88596489501065 89904012853248 = true := by decide +kernel

private theorem fc1465 : cleared 3 163 132488328336455 134856019279872 = true := by decide +kernel

private theorem fc1466 : cleared 3 167 135739575657595 138185797533696 = true := by decide +kernel

private theorem fc1447 : cleared 4 97 812811830285 832444563456 = true := split_clear 2 97 812811830285 832444563456 [107, 109, 163, 167] (by decide +kernel) (cons_results fc1448 (cons_results fc1464 (cons_results fc1465 (cons_results fc1466 nil_results))))

private theorem fc1467 : cleared 4 107 896606864335 919157538816 = true := by decide +kernel

private theorem fc1468 : cleared 4 109 913365871145 936500133888 = true := by decide +kernel

private theorem fc1155 : cleared 5 67 8379503405 8671297536 = true := split_clear 3 67 8379503405 8671297536 [73, 83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc1156 (cons_results fc1312 (cons_results fc1397 (cons_results fc1447 (cons_results fc1467 (cons_results fc1468 nil_results))))))

private theorem fc1473 : twoRange 6541934213328605 6553003603525632 97 591 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1474 : twoRange 6541934213328605 6553003603525632 591 1183 := wheel_test _ _ 591 1183 2 4 11069390197027 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1472 : cleared 2 97 6541934213328605 6553003603525632 = true := end_clear _ _ _ 1183 (by decide) (two_split fc1473 fc1474)

private theorem fc1476 : twoRange 7216360420888255 7235608145559552 107 375 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1477 : twoRange 7216360420888255 7235608145559552 375 751 := wheel_test _ _ 375 751 1 3 19247724671297 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1475 : cleared 2 107 7216360420888255 7235608145559552 = true := end_clear _ _ _ 751 (by decide) (two_split fc1476 fc1477)

private theorem fc1479 : twoRange 7351245662400185 7372129053966336 109 353 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1480 : twoRange 7351245662400185 7372129053966336 353 706 := wheel_test _ _ 353 706 1 3 20883391566151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1478 : cleared 2 109 7351245662400185 7372129053966336 = true := end_clear _ _ _ 706 (by decide) (two_split fc1479 fc1480)

private theorem fc1482 : twoRange 10993147183222295 11058193580949504 163 170 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1483 : twoRange 10993147183222295 11058193580949504 170 340 := wheel_test _ _ 170 340 0 2 65046397727209 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1481 : cleared 2 163 10993147183222295 11058193580949504 = true := end_clear _ _ _ 340 (by decide) (two_split fc1482 fc1483)

private theorem fc1485 : twoRange 11667573390781945 11740798122983424 173 320 := wheel_test _ _ 173 320 0 2 73224732201479 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1484 : cleared 2 173 11667573390781945 11740798122983424 = true := end_clear _ _ _ 320 (by decide) fc1485

private theorem fc1487 : twoRange 13016425805901245 13106007207051264 193 292 := two_test _ _ 193 99 (by decide +kernel)

private theorem fc1486 : cleared 2 193 13016425805901245 13106007207051264 = true := end_clear _ _ _ 292 (by decide) fc1487

private theorem fc1489 : twoRange 13421081530437035 13515569932271616 199 286 := two_test _ _ 199 87 (by decide +kernel)

private theorem fc1488 : cleared 2 199 13421081530437035 13515569932271616 = true := end_clear _ _ _ 286 (by decide) fc1489

private theorem fc1491 : twoRange 15309474911604055 15426862649966592 227 262 := two_test _ _ 227 35 (by decide +kernel)

private theorem fc1490 : cleared 2 227 15309474911604055 15426862649966592 = true := end_clear _ _ _ 262 (by decide) fc1491

private theorem fc1493 : twoRange 15714130636139845 15836425375186944 233 258 := two_test _ _ 233 25 (by decide +kernel)

private theorem fc1492 : cleared 2 233 15714130636139845 15836425375186944 = true := end_clear _ _ _ 258 (by decide) fc1493

private theorem fc1471 : cleared 3 89 67442620755965 68260454203392 = true := split_clear 1 89 67442620755965 68260454203392 [97, 107, 109, 163, 173, 193, 199, 227, 233] (by decide +kernel) (cons_results fc1472 (cons_results fc1475 (cons_results fc1478 (cons_results fc1481 (cons_results fc1484 (cons_results fc1486 (cons_results fc1488 (cons_results fc1490 (cons_results fc1492 nil_results)))))))))

private theorem fc1496 : twoRange 7865022031754615 7893390704246784 107 278 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1497 : twoRange 7865022031754615 7893390704246784 278 556 := wheel_test _ _ 278 556 1 2 28368672492169 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1495 : cleared 2 107 7865022031754615 7893390704246784 = true := end_clear _ _ _ 556 (by decide) (two_split fc1496 fc1497)

private theorem fc1499 : twoRange 8012031789357505 8042322604326912 109 265 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1500 : twoRange 8012031789357505 8042322604326912 265 531 := wheel_test _ _ 265 531 1 2 30290814969407 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1498 : cleared 2 109 8012031789357505 8042322604326912 = true := end_clear _ _ _ 531 (by decide) (two_split fc1499 fc1500)

private theorem fc1502 : twoRange 11981295244635535 12063483906490368 163 293 := two_test _ _ 163 130 (by decide +kernel)

private theorem fc1501 : cleared 2 163 11981295244635535 12063483906490368 = true := end_clear _ _ _ 293 (by decide) fc1502

private theorem fc1504 : twoRange 12716344032649985 12808143406891008 173 279 := two_test _ _ 173 106 (by decide +kernel)

private theorem fc1503 : cleared 2 173 12716344032649985 12808143406891008 = true := end_clear _ _ _ 279 (by decide) fc1504

private theorem fc1506 : twoRange 13157373305458655 13254939107131392 179 271 := two_test _ _ 179 92 (by decide +kernel)

private theorem fc1505 : cleared 2 179 13157373305458655 13254939107131392 = true := end_clear _ _ _ 271 (by decide) fc1506

private theorem fc1508 : twoRange 14186441608678885 14297462407692288 193 257 := two_test _ _ 193 64 (by decide +kernel)

private theorem fc1507 : cleared 2 193 14186441608678885 14297462407692288 = true := end_clear _ _ _ 257 (by decide) fc1508

private theorem fc1510 : twoRange 14627470881487555 14744258107932672 199 252 := two_test _ _ 199 53 (by decide +kernel)

private theorem fc1509 : cleared 2 199 14627470881487555 14744258107932672 = true := end_clear _ _ _ 252 (by decide) fc1510

private theorem fc1511 : cleared 2 227 16685607487928015 16829304709054464 = true := by decide +kernel

private theorem fc1494 : cleared 3 97 73504878801445 74465950040064 = true := split_clear 1 97 73504878801445 74465950040064 [107, 109, 163, 173, 179, 193, 199, 227] (by decide +kernel) (cons_results fc1495 (cons_results fc1498 (cons_results fc1501 (cons_results fc1503 (cons_results fc1505 (cons_results fc1507 (cons_results fc1509 (cons_results fc1511 nil_results))))))))

private theorem fc1514 : twoRange 8838014448054155 8880064542277632 109 211 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1515 : twoRange 8838014448054155 8880064542277632 211 422 := wheel_test _ _ 211 422 1 2 42050094223477 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1513 : cleared 2 109 8838014448054155 8880064542277632 = true := end_clear _ _ _ 422 (by decide) (two_split fc1514 fc1515)

private theorem fc1517 : twoRange 13216480321402085 13320096813416448 163 257 := two_test _ _ 163 94 (by decide +kernel)

private theorem fc1516 : cleared 2 163 13216480321402085 13320096813416448 = true := end_clear _ _ _ 257 (by decide) fc1517

private theorem fc1519 : twoRange 14027307334985035 14142325011775488 173 245 := two_test _ _ 173 72 (by decide +kernel)

private theorem fc1518 : cleared 2 173 14027307334985035 14142325011775488 = true := end_clear _ _ _ 245 (by decide) fc1519

private theorem fc1521 : twoRange 14513803543134805 14635661930790912 179 240 := two_test _ _ 179 61 (by decide +kernel)

private theorem fc1520 : cleared 2 179 14513803543134805 14635661930790912 = true := end_clear _ _ _ 240 (by decide) fc1521

private theorem fc1523 : twoRange 15648961362150935 15786781408493568 193 229 := two_test _ _ 193 36 (by decide +kernel)

private theorem fc1522 : cleared 2 193 15648961362150935 15786781408493568 = true := end_clear _ _ _ 229 (by decide) fc1523

private theorem fc1525 : twoRange 16135457570300705 16280118327508992 199 225 := two_test _ _ 199 26 (by decide +kernel)

private theorem fc1524 : cleared 2 199 16135457570300705 16280118327508992 = true := end_clear _ _ _ 225 (by decide) fc1525

private theorem fc1512 : cleared 3 107 81082701358295 82222819835904 = true := split_clear 1 107 81082701358295 82222819835904 [109, 163, 173, 179, 193, 199] (by decide +kernel) (cons_results fc1513 (cons_results fc1516 (cons_results fc1518 (cons_results fc1520 (cons_results fc1522 (cons_results fc1524 nil_results))))))

private theorem fc1526 : cleared 3 109 82598265869665 83774193795072 = true := by decide +kernel

private theorem fc1527 : cleared 3 163 123518507676655 125661290692608 = true := by decide +kernel

private theorem fc1528 : cleared 3 173 131096330233505 133418160488448 = true := by decide +kernel

private theorem fc1470 : cleared 4 83 757782255685 775686979584 = true := split_clear 2 83 757782255685 775686979584 [89, 97, 107, 109, 163, 173] (by decide +kernel) (cons_results fc1471 (cons_results fc1494 (cons_results fc1512 (cons_results fc1526 (cons_results fc1527 (cons_results fc1528 nil_results))))))

private theorem fc1532 : twoRange 8433577841279045 8470955877728256 107 226 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1533 : twoRange 8433577841279045 8470955877728256 226 453 := wheel_test _ _ 226 453 1 2 37378036449211 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1531 : cleared 2 107 8433577841279045 8470955877728256 = true := end_clear _ _ _ 453 (by decide) (two_split fc1532 fc1533)

private theorem fc1535 : twoRange 8591214810274915 8630785233911808 109 218 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1536 : twoRange 8591214810274915 8630785233911808 218 436 := wheel_test _ _ 218 436 1 2 39570423636893 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1534 : cleared 2 109 8591214810274915 8630785233911808 = true := end_clear _ _ _ 436 (by decide) (two_split fc1535 fc1536)

private theorem fc1538 : twoRange 12847412973163405 12946177850867712 163 262 := two_test _ _ 163 99 (by decide +kernel)

private theorem fc1537 : cleared 2 163 12847412973163405 12946177850867712 = true := end_clear _ _ _ 262 (by decide) fc1538

private theorem fc1540 : twoRange 13162686911155145 13265836563234816 167 257 := two_test _ _ 167 90 (by decide +kernel)

private theorem fc1539 : cleared 2 167 13162686911155145 13265836563234816 = true := end_clear _ _ _ 257 (by decide) fc1540

private theorem fc1542 : twoRange 13635597818142755 13745324631785472 173 250 := two_test _ _ 173 77 (by decide +kernel)

private theorem fc1541 : cleared 2 173 13635597818142755 13745324631785472 = true := end_clear _ _ _ 250 (by decide) fc1542

private theorem fc1544 : twoRange 15211967508101455 15343618193620992 193 233 := two_test _ _ 193 40 (by decide +kernel)

private theorem fc1543 : cleared 2 193 15211967508101455 15343618193620992 = true := end_clear _ _ _ 233 (by decide) fc1544

private theorem fc1546 : twoRange 15684878415089065 15823106262171648 199 228 := two_test _ _ 199 29 (by decide +kernel)

private theorem fc1545 : cleared 2 199 15684878415089065 15823106262171648 = true := end_clear _ _ _ 228 (by decide) fc1546

private theorem fc1530 : cleared 3 97 78818484497935 79914678091776 = true := split_clear 1 97 78818484497935 79914678091776 [107, 109, 163, 167, 173, 193, 199] (by decide +kernel) (cons_results fc1531 (cons_results fc1534 (cons_results fc1537 (cons_results fc1539 (cons_results fc1541 (cons_results fc1543 (cons_results fc1545 nil_results)))))))

private theorem fc1549 : twoRange 9476907058756865 9529825362444288 109 180 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1550 : twoRange 9476907058756865 9529825362444288 180 360 := wheel_test _ _ 180 360 0 2 52918303687423 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1548 : cleared 2 109 9476907058756865 9529825362444288 = true := end_clear _ _ _ 360 (by decide) (two_split fc1549 fc1550)

private theorem fc1552 : twoRange 14171888537407055 14294738043666432 163 232 := two_test _ _ 163 69 (by decide +kernel)

private theorem fc1551 : cleared 2 163 14171888537407055 14294738043666432 = true := end_clear _ _ _ 232 (by decide) fc1552

private theorem fc1554 : twoRange 14519664943232995 14647694538571776 167 228 := two_test _ _ 167 61 (by decide +kernel)

private theorem fc1553 : cleared 2 167 14519664943232995 14647694538571776 = true := end_clear _ _ _ 228 (by decide) fc1554

private theorem fc1556 : twoRange 15041329551971905 15177129280929792 173 223 := two_test _ _ 173 50 (by decide +kernel)

private theorem fc1555 : cleared 2 173 15041329551971905 15177129280929792 = true := end_clear _ _ _ 223 (by decide) fc1556

private theorem fc1558 : twoRange 16780211581101605 16941911755456512 193 209 := two_test _ _ 193 16 (by decide +kernel)

private theorem fc1557 : cleared 2 193 16780211581101605 16941911755456512 = true := end_clear _ _ _ 209 (by decide) fc1558

private theorem fc1559 : cleared 2 199 17301876189840515 17471346497814528 = true := by decide +kernel

private theorem fc1547 : cleared 3 107 86944101456485 88239123726336 = true := split_clear 1 107 86944101456485 88239123726336 [109, 163, 167, 173, 193, 199] (by decide +kernel) (cons_results fc1548 (cons_results fc1551 (cons_results fc1553 (cons_results fc1555 (cons_results fc1557 (cons_results fc1559 nil_results))))))

private theorem fc1560 : cleared 3 109 88569224848195 89904012853248 = true := by decide +kernel

private theorem fc1561 : cleared 3 163 132447556424365 134856019279872 = true := by decide +kernel

private theorem fc1562 : cleared 3 167 135697803207785 138185797533696 = true := by decide +kernel

private theorem fc1529 : cleared 4 89 812561695855 832444563456 = true := split_clear 2 89 812561695855 832444563456 [97, 107, 109, 163, 167] (by decide +kernel) (cons_results fc1530 (cons_results fc1547 (cons_results fc1560 (cons_results fc1561 (cons_results fc1562 nil_results)))))

private theorem fc1566 : twoRange 10328763873027145 10396173122666496 109 154 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1567 : twoRange 10328763873027145 10396173122666496 154 308 := wheel_test _ _ 154 308 0 2 67409249639351 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1565 : cleared 2 109 10328763873027145 10396173122666496 = true := end_clear _ _ _ 308 (by decide) (two_split fc1566 fc1567)

private theorem fc1569 : twoRange 15445766158747015 15594259683999744 163 210 := two_test _ _ 163 47 (by decide +kernel)

private theorem fc1568 : cleared 2 163 15445766158747015 15594259683999744 = true := end_clear _ _ _ 210 (by decide) fc1569

private theorem fc1571 : twoRange 15824803365096635 15979303132987392 167 206 := two_test _ _ 167 39 (by decide +kernel)

private theorem fc1570 : cleared 2 167 15824803365096635 15979303132987392 = true := end_clear _ _ _ 206 (by decide) fc1571

private theorem fc1573 : twoRange 16393359174621065 16556868306468864 173 202 := two_test _ _ 173 29 (by decide +kernel)

private theorem fc1572 : cleared 2 173 16393359174621065 16556868306468864 = true := end_clear _ _ _ 202 (by decide) fc1573

private theorem fc1575 : twoRange 16961914984145495 17134433479950336 179 198 := two_test _ _ 179 19 (by decide +kernel)

private theorem fc1574 : cleared 2 179 16961914984145495 17134433479950336 = true := end_clear _ _ _ 198 (by decide) fc1575

private theorem fc1564 : cleared 3 107 94759301587405 96260862246912 = true := split_clear 1 107 94759301587405 96260862246912 [109, 163, 167, 173, 179] (by decide +kernel) (cons_results fc1565 (cons_results fc1568 (cons_results fc1570 (cons_results fc1572 (cons_results fc1574 nil_results)))))

private theorem fc1576 : cleared 3 109 96530503486235 98077104930816 = true := by decide +kernel

private theorem fc1563 : cleared 4 97 885600949415 908121341952 = true := split_clear 2 97 885600949415 908121341952 [107, 109] (by decide +kernel) (cons_results fc1564 (cons_results fc1576 nil_results))

private theorem fc1577 : cleared 4 107 976900016365 1002717315072 = true := by decide +kernel

private theorem fc1578 : cleared 4 109 995159829755 1021636509696 = true := by decide +kernel

private theorem fc1469 : cleared 5 73 9129906695 9459597312 = true := split_clear 3 73 9129906695 9459597312 [83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc1470 (cons_results fc1529 (cons_results fc1563 (cons_results fc1577 (cons_results fc1578 nil_results)))))

private theorem fc1583 : twoRange 9588862477070695 9647477527412736 107 164 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1584 : twoRange 9588862477070695 9647477527412736 164 329 := wheel_test _ _ 164 329 0 2 58615050342041 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1582 : cleared 2 107 9588862477070695 9647477527412736 = true := end_clear _ _ _ 329 (by decide) (two_split fc1583 fc1584)

private theorem fc1586 : twoRange 9768093551408465 9829505405288448 109 160 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1587 : twoRange 9768093551408465 9829505405288448 160 320 := wheel_test _ _ 160 320 0 2 61411853879983 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem fc1585 : cleared 2 109 9768093551408465 9829505405288448 = true := end_clear _ _ _ 320 (by decide) (two_split fc1586 fc1587)

private theorem fc1589 : twoRange 14607332558528255 14744258107932672 163 215 := two_test _ _ 163 52 (by decide +kernel)

private theorem fc1588 : cleared 2 163 14607332558528255 14744258107932672 = true := end_clear _ _ _ 215 (by decide) fc1589

private theorem fc1591 : twoRange 15503487930217105 15654397497311232 173 207 := two_test _ _ 173 34 (by decide +kernel)

private theorem fc1590 : cleared 2 173 15503487930217105 15654397497311232 = true := end_clear _ _ _ 207 (by decide) fc1591

private theorem fc1592 : cleared 2 193 17295798673594805 17474676276068352 = true := by decide +kernel

private theorem fc1581 : cleared 3 97 89615537168885 91013938937856 = true := split_clear 1 97 89615537168885 91013938937856 [107, 109, 163, 173, 193] (by decide +kernel) (cons_results fc1582 (cons_results fc1585 (cons_results fc1588 (cons_results fc1590 (cons_results fc1592 nil_results)))))

private theorem fc1593 : cleared 3 107 98854252340935 100494557577216 = true := by decide +kernel

private theorem fc1594 : cleared 3 109 100701995375345 102390681305088 = true := by decide +kernel

private theorem fc1580 : cleared 4 89 923871517205 948061863936 = true := split_clear 2 89 923871517205 948061863936 [97, 107, 109] (by decide +kernel) (cons_results fc1581 (cons_results fc1593 (cons_results fc1594 nil_results)))

private theorem fc1595 : cleared 4 97 1006916147965 1034249306112 = true := by decide +kernel

private theorem fc1596 : cleared 4 107 1110721936415 1141983608832 = true := by decide +kernel

private theorem fc1597 : cleared 4 109 1131483094105 1163530469376 = true := by decide +kernel

private theorem fc1579 : cleared 5 83 10380578845 10773430272 = true := split_clear 3 83 10380578845 10773430272 [89, 97, 107, 109] (by decide +kernel) (cons_results fc1580 (cons_results fc1595 (cons_results fc1596 (cons_results fc1597 nil_results))))

private theorem fc1599 : cleared 4 97 1079705267095 1109926084608 = true := by decide +kernel

private theorem fc1600 : cleared 4 107 1191015088445 1225543385088 = true := by decide +kernel

private theorem fc1601 : cleared 4 109 1213277052715 1248666845184 = true := by decide +kernel

private theorem fc1598 : cleared 5 89 11130982135 11561730048 = true := split_clear 3 89 11130982135 11561730048 [97, 107, 109] (by decide +kernel) (cons_results fc1599 (cons_results fc1600 (cons_results fc1601 nil_results)))

private theorem fc1602 : cleared 5 97 12131519855 12612796416 = true := by decide +kernel

private theorem fc1603 : cleared 5 107 13382192005 13926629376 = true := by decide +kernel

private theorem fc1604 : cleared 5 109 13632326435 14189395968 = true := by decide +kernel

private theorem fc150 : cleared 6 37 125067215 131383296 = true := split_clear 4 37 125067215 131383296 [59, 67, 73, 83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc151 (cons_results fc1155 (cons_results fc1469 (cons_results fc1579 (cons_results fc1598 (cons_results fc1602 (cons_results fc1603 (cons_results fc1604 nil_results))))))))

private theorem fc1610 : twoRange 7205423779684585 7258361630294016 89 137 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1611 : twoRange 7205423779684585 7258361630294016 137 274 := two_test _ _ 137 137 (by decide +kernel)

private theorem fc1609 : cleared 2 89 7205423779684585 7258361630294016 = true := end_clear _ _ _ 274 (by decide) (two_split fc1610 fc1611)

private theorem fc1613 : twoRange 7853102321678705 7918212687593472 97 121 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1614 : twoRange 7853102321678705 7918212687593472 121 243 := two_test _ _ 121 122 (by decide +kernel)

private theorem fc1612 : cleared 2 97 7853102321678705 7918212687593472 = true := end_clear _ _ _ 243 (by decide) (two_split fc1613 fc1614)

private theorem fc1616 : twoRange 8662700499171355 8743026509217792 107 108 := two_empty _ _ _ _ (by decide) (by decide)

private theorem fc1617 : twoRange 8662700499171355 8743026509217792 108 217 := two_test _ _ 108 109 (by decide +kernel)

private theorem fc1615 : cleared 2 107 8662700499171355 8743026509217792 = true := end_clear _ _ _ 217 (by decide) (two_split fc1616 fc1617)

private theorem fc1619 : twoRange 8824620134669885 8907989273542656 109 213 := two_test _ _ 109 104 (by decide +kernel)

private theorem fc1618 : cleared 2 109 8824620134669885 8907989273542656 = true := end_clear _ _ _ 213 (by decide) fc1619

private theorem fc1621 : twoRange 12063012844640485 12207244560039936 149 169 := two_test _ _ 149 20 (by decide +kernel)

private theorem fc1620 : cleared 2 149 12063012844640485 12207244560039936 = true := end_clear _ _ _ 169 (by decide) fc1621

private theorem fc1608 : cleared 3 83 80959817749265 82481382162432 = true := split_clear 1 83 80959817749265 82481382162432 [89, 97, 107, 109, 149] (by decide +kernel) (cons_results fc1609 (cons_results fc1612 (cons_results fc1615 (cons_results fc1618 (cons_results fc1620 nil_results)))))

private theorem fc1622 : cleared 3 89 86812334694995 88516605247488 = true := by decide +kernel

private theorem fc1623 : cleared 3 97 94615690622635 96563569360896 = true := by decide +kernel

private theorem fc1624 : cleared 3 107 104369885532185 106622274502656 = true := by decide +kernel

private theorem fc1625 : cleared 3 109 106320724514095 108634015531008 = true := by decide +kernel

private theorem fc1607 : cleared 4 73 975419490955 1005870514176 = true := split_clear 2 73 975419490955 1005870514176 [83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc1608 (cons_results fc1622 (cons_results fc1623 (cons_results fc1624 (cons_results fc1625 nil_results)))))

private theorem fc1627 : cleared 3 89 98704435338145 100810578198528 = true := by decide +kernel

private theorem fc1628 : cleared 3 97 107576744132585 109975176216576 = true := by decide +kernel

private theorem fc1629 : cleared 3 107 118667130125635 121430923739136 = true := by decide +kernel

private theorem fc1630 : cleared 3 109 120885207324245 123722073243648 = true := by decide +kernel

private theorem fc1626 : cleared 4 83 1109038599305 1145574752256 = true := split_clear 2 83 1109038599305 1145574752256 [89, 97, 107, 109] (by decide +kernel) (cons_results fc1627 (cons_results fc1628 (cons_results fc1629 (cons_results fc1630 nil_results))))

private theorem fc1631 : cleared 4 89 1189210064315 1229397295104 = true := by decide +kernel

private theorem fc1632 : cleared 4 97 1296105350995 1341160685568 = true := by decide +kernel

private theorem fc1633 : cleared 4 107 1429724459345 1480864923648 = true := by decide +kernel

private theorem fc1634 : cleared 4 109 1456448281015 1508805771264 = true := by decide +kernel

private theorem fc1606 : cleared 5 67 13361910835 13970423808 = true := split_clear 3 67 13361910835 13970423808 [73, 83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc1607 (cons_results fc1626 (cons_results fc1631 (cons_results fc1632 (cons_results fc1633 (cons_results fc1634 nil_results))))))

private theorem fc1637 : cleared 3 89 107543638502755 109975176216576 = true := by decide +kernel

private theorem fc1638 : cleared 3 97 117210482413115 119972919508992 = true := by decide +kernel

private theorem fc1639 : cleared 3 107 129294037301065 132470098624512 = true := by decide +kernel

private theorem fc1640 : cleared 3 109 131710748278655 134969534447616 = true := by decide +kernel

private theorem fc1636 : cleared 4 83 1208355488795 1249717911552 = true := split_clear 2 83 1208355488795 1249717911552 [89, 97, 107, 109] (by decide +kernel) (cons_results fc1637 (cons_results fc1638 (cons_results fc1639 (cons_results fc1640 nil_results))))

private theorem fc1641 : cleared 4 89 1295706487985 1341160685568 = true := by decide +kernel

private theorem fc1642 : cleared 4 97 1412174486905 1463084384256 = true := by decide +kernel

private theorem fc1643 : cleared 4 107 1557759485555 1615489007616 = true := by decide +kernel

private theorem fc1644 : cleared 4 109 1586876485285 1645969932288 = true := by decide +kernel

private theorem fc1635 : cleared 5 73 14558499865 15240462336 = true := split_clear 3 73 14558499865 15240462336 [83, 89, 97, 107, 109] (by decide +kernel) (cons_results fc1636 (cons_results fc1641 (cons_results fc1642 (cons_results fc1643 (cons_results fc1644 nil_results)))))

private theorem fc1645 : cleared 5 83 16552814915 17357193216 = true := by decide +kernel

private theorem fc1646 : cleared 5 89 17749403945 18627231744 = true := by decide +kernel

private theorem fc1647 : cleared 5 97 19344855985 20320616448 = true := by decide +kernel

private theorem fc1605 : cleared 6 59 199431505 211673088 = true := split_clear 4 59 199431505 211673088 [67, 73, 83, 89, 97] (by decide +kernel) (cons_results fc1606 (cons_results fc1635 (cons_results fc1645 (cons_results fc1646 (cons_results fc1647 nil_results)))))

private theorem fc1649 : cleared 5 73 16532533745 17342595072 = true := by decide +kernel

private theorem fc1650 : cleared 5 83 18797264395 19751288832 = true := by decide +kernel

private theorem fc1651 : cleared 5 89 20156102785 21196505088 = true := by decide +kernel

private theorem fc1652 : cleared 5 97 21967887305 23123460096 = true := by decide +kernel

private theorem fc1648 : cleared 6 67 226473065 240869376 = true := split_clear 4 67 226473065 240869376 [73, 83, 89, 97] (by decide +kernel) (cons_results fc1649 (cons_results fc1650 (cons_results fc1651 (cons_results fc1652 nil_results))))

private theorem fc1653 : cleared 6 73 246754235 262766592 = true := by decide +kernel

private theorem fc1654 : cleared 6 83 280556185 299261952 = true := by decide +kernel

private theorem fc1655 : cleared 6 89 300837355 321159168 = true := by decide +kernel

private theorem fc149 : cleared 7 23 3380195 3649536 = true := split_clear 5 23 3380195 3649536 [37, 59, 67, 73, 83, 89] (by decide +kernel) (cons_results fc150 (cons_results fc1605 (cons_results fc1648 (cons_results fc1653 (cons_results fc1654 (cons_results fc1655 nil_results))))))

private theorem fc1659 : cleared 4 67 1010276649655 1051591901184 = true := by decide +kernel

private theorem fc1660 : cleared 4 73 1100749185445 1147191164928 = true := by decide +kernel

private theorem fc1661 : cleared 4 83 1251536745095 1306523271168 = true := by decide +kernel

private theorem fc1662 : cleared 4 89 1342009280885 1402122534912 = true := by decide +kernel

private theorem fc1658 : cleared 5 59 15078755965 15933210624 = true := split_clear 3 59 15078755965 15933210624 [67, 73, 83, 89] (by decide +kernel) (cons_results fc1659 (cons_results fc1660 (cons_results fc1661 (cons_results fc1662 nil_results))))

private theorem fc1663 : cleared 5 67 17123333045 18130894848 = true := by decide +kernel

private theorem fc1664 : cleared 5 73 18656765855 19779158016 = true := by decide +kernel

private theorem fc1665 : cleared 5 83 21212487205 22526263296 = true := by decide +kernel

private theorem fc1657 : cleared 6 47 255572135 274710528 = true := split_clear 4 47 255572135 274710528 [59, 67, 73, 83] (by decide +kernel) (cons_results fc1658 (cons_results fc1663 (cons_results fc1664 (cons_results fc1665 nil_results))))

private theorem fc1666 : cleared 6 59 320824595 346374144 = true := by decide +kernel

private theorem fc1667 : cleared 6 67 364326235 394149888 = true := by decide +kernel

private theorem fc1668 : cleared 6 73 396952465 429981696 = true := by decide +kernel

private theorem fc1656 : cleared 7 37 5437705 5971968 = true := split_clear 5 37 5437705 5971968 [47, 59, 67, 73] (by decide +kernel) (cons_results fc1657 (cons_results fc1666 (cons_results fc1667 (cons_results fc1668 nil_results))))

private theorem fc1669 : cleared 7 47 6907355 7630848 = true := by decide +kernel

private theorem fc1670 : cleared 7 59 8670935 9621504 = true := by decide +kernel

private theorem fc1671 : cleared 7 67 9846655 10948608 = true := by decide +kernel

private theorem fc148 : cleared 8 19 146965 165888 = true := split_clear 6 19 146965 165888 [23, 37, 47, 59, 67] (by decide +kernel) (cons_results fc149 (cons_results fc1656 (cons_results fc1669 (cons_results fc1670 (cons_results fc1671 nil_results)))))

private theorem fc1672 : cleared 8 23 177905 202752 = true := by decide +kernel

private theorem fc1673 : cleared 8 37 286195 331776 = true := by decide +kernel

private theorem fc1674 : cleared 8 47 363545 423936 = true := by decide +kernel

private theorem fc147 : cleared 9 17 7735 9216 = true := split_clear 7 17 7735 9216 [19, 23, 37, 47] (by decide +kernel) (cons_results fc148 (cons_results fc1672 (cons_results fc1673 (cons_results fc1674 nil_results))))

private theorem fc1675 : cleared 9 19 8645 10368 = true := by decide +kernel

private theorem fc1676 : cleared 9 23 10465 12672 = true := by decide +kernel

private theorem fc1677 : cleared 9 37 16835 20736 = true := by decide +kernel

private theorem fc1678 : cleared 9 47 21385 26496 = true := by decide +kernel

private theorem fc146 : cleared 10 13 455 576 = true := split_clear 8 13 455 576 [17, 19, 23, 37, 47] (by decide +kernel) (cons_results fc147 (cons_results fc1675 (cons_results fc1676 (cons_results fc1677 (cons_results fc1678 nil_results)))))

private theorem fc1679 : cleared 10 17 595 768 = true := by decide +kernel

private theorem fc1680 : cleared 10 19 665 864 = true := by decide +kernel

private theorem fc1681 : cleared 10 23 805 1056 = true := by decide +kernel

private theorem fc1682 : cleared 10 37 1295 1728 = true := by decide +kernel

private theorem fc145 : cleared 11 7 35 48 = true := split_clear 9 7 35 48 [13, 17, 19, 23, 37] (by decide +kernel) (cons_results fc146 (cons_results fc1679 (cons_results fc1680 (cons_results fc1681 (cons_results fc1682 nil_results)))))

private theorem fc1683 : cleared 11 13 65 96 = true := by decide +kernel

private theorem fc1684 : cleared 11 17 85 128 = true := by decide +kernel

private theorem fc1685 : cleared 11 19 95 144 = true := by decide +kernel

private theorem fc1686 : cleared 11 23 115 176 = true := by decide +kernel

private theorem fc1687 : cleared 11 29 145 224 = true := by decide +kernel

private theorem fc144 : cleared 12 5 5 8 = true := split_clear 10 5 5 8 [7, 13, 17, 19, 23, 29] (by decide +kernel) (cons_results fc145 (cons_results fc1683 (cons_results fc1684 (cons_results fc1685 (cons_results fc1686 (cons_results fc1687 nil_results))))))

private theorem fc1688 : cleared 12 7 7 12 = true := by decide +kernel

private theorem fc1689 : cleared 12 11 11 20 = true := by decide +kernel

private theorem fc1690 : cleared 12 13 13 24 = true := by decide +kernel

private theorem fc1691 : cleared 12 17 17 32 = true := by decide +kernel

private theorem fc1692 : cleared 12 19 19 36 = true := by decide +kernel

private theorem fc1693 : cleared 12 23 23 44 = true := by decide +kernel

private theorem clear13 : cleared 13 3 1 2 = true := split_clear 11 3 1 2 [5, 7, 11, 13, 17, 19, 23] (by decide +kernel) (cons_results fc144 (cons_results fc1688 (cons_results fc1689 (cons_results fc1690 (cons_results fc1691 (cons_results fc1692 (cons_results fc1693 nil_results)))))))

private theorem fourteen {n : ℕ} (hn : 2 ≤ n) (np : ¬ n.Prime) (hd : n.totient ∣ n-1) : 14 ≤ n.primeFactors.card := by
  have hn4 := four_le hn np
  have h := many_factors hn4 np hd
  by_contra! fewer
  have bad := root_fails hn4 np hd (by omega)
  rcases (show n.primeFactors.card=11 ∨ n.primeFactors.card=12 ∨ n.primeFactors.card=13 by omega) with e|e|e
  · rw [e,clear11] at bad; contradiction
  · rw [e,clear12] at bad; contradiction
  · rw [e,clear13] at bad; contradiction

private theorem min_product (S B : Finset ℕ) (m : ℕ) (hm:1≤m) (hc:B.card≤S.card)
    (good : ∀ p∈S, p∉B → m≤p) (small : ∀ p∈B, p≤m) :
    B.prod id ≤ S.prod id := by
  have hd : (B \ S).prod id ≤ (S \ B).prod id := calc
    _ ≤ ∏ _p ∈ B \ S, m := Finset.prod_le_prod' fun p h => small p (Finset.mem_sdiff.mp h).1
    _ ≤ ∏ _p ∈ S \ B, m := by simp only [Finset.prod_const]; exact Nat.pow_le_pow_right hm (Finset.card_sdiff_le_card_sdiff_iff.mpr hc)
    _ ≤ _ := Finset.prod_le_prod' fun p h => good p (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2
  calc
    _ = (B ∩ S).prod id * (B \ S).prod id := (B.prod_inter_mul_prod_sdiff S id).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hd
    _ = _ := by rw [Finset.inter_comm];exact S.prod_inter_mul_prod_sdiff B id
set_option maxHeartbeats 1800000 in
private theorem large_n {n:ℕ} (hn:4≤n) (np:¬ n.Prime) (hd:n.totient∣n-1) : 2767048456145813385454<n := by
  have hc := fourteen (by omega) np hd
  have h2 : 2∉n.primeFactors := fun h => coprime_predecessor (by omega) h hd (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
  obtain ⟨k,hk,he⟩ := lehmer_index hn np hd
  have ident := ratio_identity (show 0<n by omega)
  have hpos : 0<(n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0<n by omega)
  have eqn : (n:ℝ)=(n.totient:ℝ)*k+1 := by exact_mod_cast (show n=n.totient*k+1 by omega)
  by_cases h3 : 3∈n.primeFactors
  ·
    let B : Finset ℕ := {3,5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257,263}
    have cert : ∀ i : Fin 263, i.val.Prime → (i.val≠2 ∧ ¬ 3 ∣ i.val-1) → i.val ∈ B := by decide +kernel
    have cover : ∀ p∈n.primeFactors, p∉B → 263≤p := by
      intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(no_pair (by omega) hd h3 hp)⟩)
    let A : Finset ℕ := {3,5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257}
    have ac : 30 ≤ n.primeFactors.card := by
      by_contra! hh
      have cut : ∀ i : Fin 257, i.val.Prime → (i.val≠2 ∧ ¬ 3 ∣ i.val-1) → i.val∈A := by decide +kernel
      have hbd := ratio_compare n.primeFactors A 257 (by decide) (by rw [show A.card=29 by decide]; omega) (by
        intro p hp out;by_contra! lt;exact out (cut ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(no_pair (by omega) hd h3 hp)⟩)) (by decide)
      have bound : n.primeFactors.prod ratio < 3 := hbd.trans_lt (by norm_num [A,ratio,Finset.prod_insert])
      have ht := three_index hn hd h3 hk he
      have kk : (3:ℝ) ≤ k := by exact_mod_cast ht
      nlinarith only [ident,eqn,mul_le_mul_of_nonneg_left kk hpos.le,mul_lt_mul_of_pos_left bound hpos]
    have lb := min_product n.primeFactors B 263 (by decide) (by rw [show B.card=30 by decide]; omega) cover (by decide)
    change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
    rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
    exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
  · by_cases h5 : 5∈n.primeFactors
    · by_cases h7 : 7∈n.primeFactors
      ·
        by_cases h13 : 13∈n.primeFactors
        ·
          by_cases h17 : 17∈n.primeFactors
          ·
            by_cases h19 : 19∈n.primeFactors
            ·
              by_cases h23 : 23∈n.primeFactors
              ·
                let B : Finset ℕ := {5,7,13,17,19,23,37,59,67,73,83,89,97,107}
                have cert : ∀ i : Fin 107, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 13∣i.val-1 ∧ ¬ 17∣i.val-1 ∧ ¬ 19∣i.val-1 ∧ ¬ 23∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 107≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h13 hp,no_pair (by omega) hd h17 hp,no_pair (by omega) hd h19 hp,no_pair (by omega) hd h23 hp⟩)
                have lb := min_product n.primeFactors B 107 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
              ·
                let B : Finset ℕ := {5,7,13,17,19,37,47,59,67,73,83,89,97,107}
                have cert : ∀ i : Fin 107, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠23 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 13∣i.val-1 ∧ ¬ 17∣i.val-1 ∧ ¬ 19∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 107≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h23 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h13 hp,no_pair (by omega) hd h17 hp,no_pair (by omega) hd h19 hp⟩)
                have lb := min_product n.primeFactors B 107 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
            ·
              by_cases h23 : 23∈n.primeFactors
              ·
                let B : Finset ℕ := {5,7,13,17,23,37,59,67,73,83,89,97,107,109}
                have cert : ∀ i : Fin 109, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠19 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 13∣i.val-1 ∧ ¬ 17∣i.val-1 ∧ ¬ 23∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 109≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h19 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h13 hp,no_pair (by omega) hd h17 hp,no_pair (by omega) hd h23 hp⟩)
                have lb := min_product n.primeFactors B 109 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
              ·
                let B : Finset ℕ := {5,7,13,17,37,47,59,67,73,83,89,97,107,109}
                have cert : ∀ i : Fin 109, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠19 ∧ i.val≠23 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 13∣i.val-1 ∧ ¬ 17∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 109≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h19 (e ▸ hp)),(fun e => h23 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h13 hp,no_pair (by omega) hd h17 hp⟩)
                have lb := min_product n.primeFactors B 109 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
          ·
            by_cases h19 : 19∈n.primeFactors
            ·
              by_cases h23 : 23∈n.primeFactors
              ·
                let B : Finset ℕ := {5,7,13,19,23,37,59,67,73,83,89,97,103,107}
                have cert : ∀ i : Fin 107, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠17 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 13∣i.val-1 ∧ ¬ 19∣i.val-1 ∧ ¬ 23∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 107≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h17 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h13 hp,no_pair (by omega) hd h19 hp,no_pair (by omega) hd h23 hp⟩)
                have lb := min_product n.primeFactors B 107 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
              ·
                let B : Finset ℕ := {5,7,13,19,37,47,59,67,73,83,89,97,103,107}
                have cert : ∀ i : Fin 107, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠17 ∧ i.val≠23 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 13∣i.val-1 ∧ ¬ 19∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 107≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h17 (e ▸ hp)),(fun e => h23 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h13 hp,no_pair (by omega) hd h19 hp⟩)
                have lb := min_product n.primeFactors B 107 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
            ·
              by_cases h23 : 23∈n.primeFactors
              ·
                let B : Finset ℕ := {5,7,13,23,37,59,67,73,83,89,97,103,107,109}
                have cert : ∀ i : Fin 109, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠17 ∧ i.val≠19 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 13∣i.val-1 ∧ ¬ 23∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 109≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h17 (e ▸ hp)),(fun e => h19 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h13 hp,no_pair (by omega) hd h23 hp⟩)
                have lb := min_product n.primeFactors B 109 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
              ·
                let B : Finset ℕ := {5,7,13,37,47,59,67,73,83,89,97,103,107,109}
                have cert : ∀ i : Fin 109, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠17 ∧ i.val≠19 ∧ i.val≠23 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 13∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 109≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h17 (e ▸ hp)),(fun e => h19 (e ▸ hp)),(fun e => h23 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h13 hp⟩)
                have lb := min_product n.primeFactors B 109 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
        ·
          by_cases h17 : 17∈n.primeFactors
          ·
            by_cases h19 : 19∈n.primeFactors
            ·
              by_cases h23 : 23∈n.primeFactors
              ·
                let B : Finset ℕ := {5,7,17,19,23,37,53,59,67,73,79,83,89,97}
                have cert : ∀ i : Fin 97, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠13 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 17∣i.val-1 ∧ ¬ 19∣i.val-1 ∧ ¬ 23∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 97≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h13 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h17 hp,no_pair (by omega) hd h19 hp,no_pair (by omega) hd h23 hp⟩)
                have lb := min_product n.primeFactors B 97 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
              ·
                let B : Finset ℕ := {5,7,17,19,37,47,53,59,67,73,79,83,89,97}
                have cert : ∀ i : Fin 97, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠13 ∧ i.val≠23 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 17∣i.val-1 ∧ ¬ 19∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 97≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h13 (e ▸ hp)),(fun e => h23 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h17 hp,no_pair (by omega) hd h19 hp⟩)
                have lb := min_product n.primeFactors B 97 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
            ·
              by_cases h23 : 23∈n.primeFactors
              ·
                let B : Finset ℕ := {5,7,17,23,37,53,59,67,73,79,83,89,97,107}
                have cert : ∀ i : Fin 107, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠13 ∧ i.val≠19 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 17∣i.val-1 ∧ ¬ 23∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 107≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h13 (e ▸ hp)),(fun e => h19 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h17 hp,no_pair (by omega) hd h23 hp⟩)
                have lb := min_product n.primeFactors B 107 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
              ·
                let B : Finset ℕ := {5,7,17,37,47,53,59,67,73,79,83,89,97,107}
                have cert : ∀ i : Fin 107, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠13 ∧ i.val≠19 ∧ i.val≠23 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 17∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 107≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h13 (e ▸ hp)),(fun e => h19 (e ▸ hp)),(fun e => h23 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h17 hp⟩)
                have lb := min_product n.primeFactors B 107 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
          ·
            by_cases h19 : 19∈n.primeFactors
            ·
              by_cases h23 : 23∈n.primeFactors
              ·
                let B : Finset ℕ := {5,7,19,23,37,53,59,67,73,79,83,89,97,103}
                have cert : ∀ i : Fin 103, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠13 ∧ i.val≠17 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 19∣i.val-1 ∧ ¬ 23∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 103≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h13 (e ▸ hp)),(fun e => h17 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h19 hp,no_pair (by omega) hd h23 hp⟩)
                have lb := min_product n.primeFactors B 103 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
              ·
                let B : Finset ℕ := {5,7,19,37,47,53,59,67,73,79,83,89,97,103}
                have cert : ∀ i : Fin 103, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠13 ∧ i.val≠17 ∧ i.val≠23 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 19∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 103≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h13 (e ▸ hp)),(fun e => h17 (e ▸ hp)),(fun e => h23 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h19 hp⟩)
                have lb := min_product n.primeFactors B 103 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
            ·
              by_cases h23 : 23∈n.primeFactors
              ·
                let B : Finset ℕ := {5,7,23,37,53,59,67,73,79,83,89,97,103,107}
                have cert : ∀ i : Fin 107, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠13 ∧ i.val≠17 ∧ i.val≠19 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1 ∧ ¬ 23∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 107≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h13 (e ▸ hp)),(fun e => h17 (e ▸ hp)),(fun e => h19 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp,no_pair (by omega) hd h23 hp⟩)
                have lb := min_product n.primeFactors B 107 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
              ·
                let B : Finset ℕ := {5,7,37,47,53,59,67,73,79,83,89,97,103,107}
                have cert : ∀ i : Fin 107, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠13 ∧ i.val≠17 ∧ i.val≠19 ∧ i.val≠23 ∧ ¬ 5∣i.val-1 ∧ ¬ 7∣i.val-1) → i.val∈B := by decide +kernel
                have cover : ∀ p∈n.primeFactors, p∉B → 107≤p := by
                  intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h13 (e ▸ hp)),(fun e => h17 (e ▸ hp)),(fun e => h19 (e ▸ hp)),(fun e => h23 (e ▸ hp)),no_pair (by omega) hd h5 hp,no_pair (by omega) hd h7 hp⟩)
                have lb := min_product n.primeFactors B 107 (by decide) (by rw [show B.card=14 by decide];omega) cover (by decide)
                change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
                rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
                exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
      ·
        let B : Finset ℕ := {5,13,17,19,23,29,37,43,47,53,59,67,73,79,83,89,97,103,107}
        have cert : ∀ i : Fin 107, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠7 ∧ ¬ 5 ∣ i.val-1) → i.val ∈ B := by decide +kernel
        have cover : ∀ p∈n.primeFactors, p∉B → 107≤p := by
          intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h7 (e ▸ hp)),(no_pair (by omega) hd h5 hp)⟩)
        let A : Finset ℕ := {5,13,17,19,23,29,37,43,47,53,59,67,73,79,83,89,97,103}
        have ac : 19 ≤ n.primeFactors.card := by
          by_contra! hh
          have cut : ∀ i : Fin 103, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠7 ∧ ¬ 5 ∣ i.val-1) → i.val∈A := by decide +kernel
          have hbd := ratio_compare n.primeFactors A 103 (by decide) (by rw [show A.card=18 by decide]; omega) (by
            intro p hp out;by_contra! lt;exact out (cut ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h7 (e ▸ hp)),(no_pair (by omega) hd h5 hp)⟩)) (by decide)
          have bound : n.primeFactors.prod ratio < 2 := hbd.trans_lt (by norm_num [A,ratio,Finset.prod_insert])
          have kk : (2:ℝ) ≤ k := by exact_mod_cast hk
          nlinarith only [ident,eqn,mul_le_mul_of_nonneg_left kk hpos.le,mul_lt_mul_of_pos_left bound hpos]
        have lb := min_product n.primeFactors B 107 (by decide) (by rw [show B.card=19 by decide]; omega) cover (by decide)
        change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
        rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
        exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb
    ·
      let B : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61}
      have cert : ∀ i : Fin 61, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠5) → i.val ∈ B := by decide +kernel
      have cover : ∀ p∈n.primeFactors, p∉B → 61≤p := by
        intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h5 (e ▸ hp))⟩)
      let A : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59}
      have ac : 15 ≤ n.primeFactors.card := by
        by_contra! hh
        have cut : ∀ i : Fin 59, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ i.val≠5) → i.val∈A := by decide +kernel
        have hbd := ratio_compare n.primeFactors A 59 (by decide) (by rw [show A.card=14 by decide]; omega) (by
          intro p hp out;by_contra! lt;exact out (cut ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(fun e => h5 (e ▸ hp))⟩)) (by decide)
        have bound : n.primeFactors.prod ratio < 2 := hbd.trans_lt (by norm_num [A,ratio,Finset.prod_insert])
        have kk : (2:ℝ) ≤ k := by exact_mod_cast hk
        nlinarith only [ident,eqn,mul_le_mul_of_nonneg_left kk hpos.le,mul_lt_mul_of_pos_left bound hpos]
      have lb := min_product n.primeFactors B 61 (by decide) (by rw [show B.card=15 by decide]; omega) cover (by decide)
      change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
      rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
      exact (show 2767048456145813385454 < ∏ p∈B,p by decide).trans_le lb

theorem target_bound : target_pred (2767048456145813385454/1) := by
  refine ⟨by norm_num,?_⟩
  intro n hn hb hd
  by_contra np
  have hu : n ≤ 2767048456145813385454 := by norm_num only [div_one] at hb; exact_mod_cast hb
  have := large_n (four_le hn np) np hd
  omega
end SharpBounds
#print axioms SharpBounds.target_bound
