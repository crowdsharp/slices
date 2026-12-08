import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic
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
  interval_cases n <;> norm_num at np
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
private theorem large_n {n:ℕ} (hn:4≤n) (np:¬ n.Prime) (hd:n.totient∣n-1) : 1231527235929444<n := by
  have hc := many_factors hn np hd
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
    exact (show 1231527235929444 < ∏ p∈B,p by decide).trans_le lb
  · by_cases h5 : 5∈n.primeFactors
    · by_cases h7 : 7∈n.primeFactors
      ·
        let B : Finset ℕ := {5,7,13,17,19,23,37,47,53,59,67}
        have cert : ∀ i : Fin 67, i.val.Prime → (i.val≠2 ∧ i.val≠3 ∧ ¬ 5 ∣ i.val-1 ∧ ¬ 7 ∣ i.val-1) → i.val ∈ B := by decide +kernel
        have cover : ∀ p∈n.primeFactors, p∉B → 67≤p := by
          intro p hp out; by_contra! lt;exact out (cert ⟨p,lt⟩ (Nat.prime_of_mem_primeFactors hp) ⟨(fun e => h2 (e ▸ hp)),(fun e => h3 (e ▸ hp)),(no_pair (by omega) hd h5 hp),(no_pair (by omega) hd h7 hp)⟩)
        have lb := min_product n.primeFactors B 67 (by decide) (by rw [show B.card=11 by decide]; omega) cover (by decide)
        change (∏ p∈B,p) ≤ ∏ p∈n.primeFactors,p at lb
        rw [Nat.prod_primeFactors_of_squarefree (squarefree_lehmer (by omega) hd)] at lb
        exact (show 1231527235929444 < ∏ p∈B,p by decide).trans_le lb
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
        exact (show 1231527235929444 < ∏ p∈B,p by decide).trans_le lb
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
      exact (show 1231527235929444 < ∏ p∈B,p by decide).trans_le lb

theorem target_bound : target_pred (1231527235929444/1) := by
  refine ⟨by norm_num,?_⟩
  intro n hn hb hd
  by_contra np
  have hu : n ≤ 1231527235929444 := by norm_num only [div_one] at hb; exact_mod_cast hb
  have := large_n (four_le hn np) np hd
  omega
end SharpBounds
#print axioms SharpBounds.target_bound
