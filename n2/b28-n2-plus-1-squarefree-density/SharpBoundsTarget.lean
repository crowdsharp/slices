import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Certified rational enclosure width C for the Estermann natural density of squarefree n² + 1, pinned via Filter.Tendsto. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ (c_sf : ℝ) (lo hi : ℚ),
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter (fun n => Squarefree (n ^ 2 + 1))).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds c_sf) ∧
    (lo : ℝ) ≤ c_sf ∧ c_sf ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

open Filter
open scoped Topology Polynomial

private def roots₂ (p : ℕ) : Finset ℕ :=
  (Finset.range (p^2)).filter (fun r => p^2 ∣ r^2+1)

private theorem reduction_zero {p x : ℕ} (hx : p^2 ∣ x^2+1) :
    (x : ZMod p)^2 + 1 = 0 := by
  have hpp : p ∣ p^2 := ⟨p,pow_two p⟩
  have h := (ZMod.natCast_eq_zero_iff (x^2+1) p).mpr (hpp.trans hx)
  push_cast at h
  exact h

private theorem roots_injective {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    Set.InjOn (fun x : ℕ => (x : ZMod p)) ((roots₂ p : Finset ℕ) : Set ℕ) := by
  intro x hx y hy he
  obtain ⟨hx,hrx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hry⟩ := Finset.mem_filter.mp hy
  change (x:ZMod p) = (y:ZMod p) at he
  have hxn := Finset.mem_range.mp hx
  have hyn := Finset.mem_range.mp hy
  obtain ⟨k,hk⟩ := ((ZMod.natCast_eq_natCast_iff x y p).mp he).dvd
  have hpx : (p:ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have h₁ : (p:ℤ)^2 ∣ (x:ℤ)^2+1 := by exact_mod_cast hrx
  have h₂ : (p:ℤ)^2 ∣ (y:ℤ)^2+1 := by exact_mod_cast hry
  obtain ⟨w,hw⟩ := dvd_sub h₂ h₁
  have hd : (p:ℤ)*(k*((y:ℤ)+x)) = (p:ℤ)*(p*w) := by
    calc
      _ = ((y:ℤ)-x)*((y:ℤ)+x) := by rw [hk]; ring
      _ = ((y:ℤ)^2+1)-((x:ℤ)^2+1) := by ring
      _ = _ := by rw [hw]; ring
  have h := congrArg (fun r : ℤ => (r : ZMod p)) (mul_left_cancel₀ hpx hd)
  push_cast at h
  rw [ZMod.natCast_self, zero_mul, ← he, ← two_mul] at h
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  have hxzero : (x : ZMod p) ≠ 0 := by
    intro hzero
    have hh := reduction_zero hrx
    rw [hzero] at hh
    simpa using hh
  have hkc : (k : ZMod p) = 0 :=
    (mul_eq_zero.mp h).resolve_right (mul_ne_zero htwo hxzero)
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hkc
  have hc : x ≡ y [MOD p^2] := by
    apply Nat.modEq_iff_dvd.mpr
    use t
    push_cast
    rw [hk, ht]
    ring
  rw [Nat.ModEq, Nat.mod_eq_of_lt hxn, Nat.mod_eq_of_lt hyn] at hc
  exact hc

private theorem roots_card {p : ℕ} (hp : p.Prime) : (roots₂ p).card ≤ 2 := by
  by_cases h₂ : p = 2
  · subst p
    decide
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  letI : Fact p.Prime := ⟨hp⟩
  let f : Polynomial (ZMod p) := Polynomial.X^2 + Polynomial.C 1
  have hm : f.Monic := Polynomial.monic_X_pow_add_C _ (by decide)
  have hs : (roots₂ p).image (fun n : ℕ => (n:ZMod p)) ⊆ f.roots.toFinset := by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hm.ne_zero]
    simpa [Polynomial.IsRoot, f] using reduction_zero (Finset.mem_filter.mp hn).2
  calc
    _ = ((roots₂ p).image (fun n : ℕ => (n:ZMod p))).card :=
      (Finset.card_image_of_injOn (roots_injective hp₃)).symm
    _ ≤ f.roots.toFinset.card := Finset.card_le_card hs
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := (show f.natDegree = 2 from Polynomial.natDegree_X_pow_add_C) ▸ Polynomial.card_roots' f

private def rejected (N p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => p^2 ∣ n^2+1)

private theorem rejected_card (N : ℕ) {p : ℕ} (hp : p.Prime) :
    ((rejected N p).card : ℝ) ≤ 2*((N:ℝ)/(p:ℝ)^2+1) := by
  let q := p^2
  let F (n : ℕ) := (n/q,n%q)
  have hq : 0 < q := pow_pos hp.pos _
  have hi : Set.InjOn F ((rejected N p : Finset ℕ) : Set ℕ) := by
    intro x hx y hy he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change x/q=y/q at h₁
    change x%q=y%q at h₂
    rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, h₁, h₂]
  have hs : (rejected N p).image F ⊆ Finset.range (N/q+1) ×ˢ roots₂ p := by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hN,hd⟩ := Finset.mem_filter.mp hn
    have h := Nat.div_le_div_right (c := q) (Finset.mem_Icc.mp hN).2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    have hm := ((Nat.mod_modEq n q).pow 2).add (Nat.ModEq.refl 1)
    exact Nat.dvd_iff_mod_eq_zero.mpr (hm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hc : (rejected N p).card ≤ (N/q+1)*2 := calc
    _ = ((rejected N p).image F).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ (Finset.range (N/q+1) ×ˢ roots₂ p).card := Finset.card_le_card hs
    _ ≤ _ := by
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul_left _ (roots_card hp)
  have hd : ((N/q : ℕ):ℝ) ≤ (N:ℝ)/(p:ℝ)^2 := by
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self N q
  have hc' : ((rejected N p).card:ℝ) ≤ (((N/q:ℕ):ℝ)+1)*2 := by exact_mod_cast hc
  linarith

private theorem reciprocal_tail (Y N : ℕ) (hY : 0 < Y) :
    (∑ p ∈ Finset.Ico (Y+1) (N+1), (2:ℝ)/(p:ℝ)^2) ≤ 2/(Y:ℝ) := by
  let g (p : ℕ) : ℝ := 2/((p:ℝ)-1)
  by_cases h : Y ≤ N
  · have step (p : ℕ) (hp : Y+1 ≤ p) : (2:ℝ)/(p:ℝ)^2 ≤ g p-g (p+1) := by
      have hp₁ : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      have hp₂ : 0 < (p:ℝ) := by linarith
      have a : (p:ℝ)-1 ≠ 0 := by linarith
      have hdiff : g p - g (p+1) = 2/(((p:ℝ)-1)*p) := by
        dsimp [g]
        push_cast
        rw [show (p:ℝ)+1-1=p by ring]
        field_simp [a, hp₂.ne']
        ring
      rw [hdiff]
      exact (div_le_div_iff₀ (by positivity) (mul_pos (sub_pos.mpr hp₁) hp₂)).mpr (by nlinarith)
    have htel (m : ℕ) (hm : Y+1 ≤ m) :
        (∑ p ∈ Finset.Ico (Y+1) m, (g p-g (p+1))) = g (Y+1)-g m := by
      induction m,hm using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
    calc
      _ ≤ ∑ p ∈ Finset.Ico (Y+1) (N+1), (g p-g (p+1)) :=
        Finset.sum_le_sum (fun p hp => step p (Finset.mem_Ico.mp hp).1)
      _ = _ := htel (N+1) (by omega)
      _ ≤ _ := by
        have hn : 0 ≤ g (N+1) := by
          dsimp [g]; push_cast; rw [show (N:ℝ)+1-1=N by ring]; positivity
        simpa [g] using sub_le_self (g (Y+1)) hn
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

private noncomputable def finiteSieve (Y N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∀ p ∈ Nat.primesLE Y, ¬ (p^2) ∣ n^2+1)

private def squaresFree (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => Squarefree (n^2+1))

private theorem true_subset (Y N : ℕ) : squaresFree N ⊆ finiteSieve Y N := by
  intro n hn
  obtain ⟨hN, hsq⟩ := Finset.mem_filter.mp hn
  apply Finset.mem_filter.mpr
  refine ⟨hN, fun p hp => ?_⟩
  exact (pow_two p) ▸ (Nat.squarefree_iff_prime_squarefree.mp hsq p (Nat.mem_primesLE.mp hp).2)

private theorem sieve_error (Y N : ℕ) (hY : 0 < Y) :
    ((finiteSieve Y N).card : ℝ) - (squaresFree N).card ≤
      (2/(Y:ℝ))*(N:ℝ) + 2*(Nat.primeCounting N : ℝ) := by
  classical
  let T := (Nat.primesLE N).filter (fun p => Y < p)
  have hg : finiteSieve Y N \ squaresFree N ⊆ T.biUnion (rejected N) := by
    intro n hn
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hN,hS⟩ := Finset.mem_filter.mp ha
    have he : ¬ Squarefree (n^2+1) := fun h => hb (Finset.mem_filter.mpr ⟨hN,h⟩)
    rw [Nat.squarefree_iff_prime_squarefree] at he
    push_neg at he
    obtain ⟨p,hp,hd⟩ := he
    rw [← pow_two] at hd
    have hp_le_n : p ≤ n := by
      have h₁ := Nat.le_of_dvd (by positivity : 0<n^2+1) hd
      by_contra! h₂
      have h₃ := Nat.pow_le_pow_left (show n+1 ≤ p by omega) 2
      have h₄ : n^2 + 1 < (n+1)^2 := by
        calc
          _ < n^2+(2*n+1) := by have := (Finset.mem_Icc.mp hN).1; omega
          _ = _ := by ring
      omega
    have hp_large : Y < p := by
      by_contra! h
      exact hS p (Nat.mem_primesLE.mpr ⟨h,hp⟩) hd
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hp_le_n.trans (Finset.mem_Icc.mp hN).2,hp⟩,hp_large⟩,
      Finset.mem_filter.mpr ⟨hN,hd⟩⟩
  have hs := Finset.card_le_card (true_subset Y N)
  have hD : ((finiteSieve Y N).card : ℝ) - (squaresFree N).card =
      ((finiteSieve Y N \ squaresFree N).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (true_subset Y N), Nat.cast_sub hs]
  have hcards : (T.card : ℝ) ≤ Nat.primeCounting N := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset (fun p => Y<p) (Nat.primesLE N))).trans_eq
      (Nat.primesLE_card_eq_primeCounting N)
  have sumBound : (∑ p ∈ T, (2:ℝ)/(p:ℝ)^2) ≤ (2:ℝ)/Y := by
    apply le_trans _ (reciprocal_tail Y N hY)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by positivity)
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le (Nat.mem_primesLE.mp h₁).1⟩
  rw [hD]
  calc
    _ ≤ ((T.biUnion (rejected N)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hg)
    _ ≤ ((∑ p ∈ T, (rejected N p).card : ℕ) : ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
    _ = ∑ p ∈ T, ((rejected N p).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ p ∈ T, ((2/(p:ℝ)^2)*(N:ℝ)+2) := by
      apply Finset.sum_le_sum
      intro p hp
      have hh := rejected_card N (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      convert hh using 1 <;> ring
    _ = (∑ p ∈ T, (2:ℝ)/(p:ℝ)^2)*(N:ℝ) + (T.card:ℝ)*2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_right sumBound (Nat.cast_nonneg N)
      linarith

private def residueCount (P : ℕ → Prop) [DecidablePred P] (M N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => P (n%M))).card

private theorem blocks (P : ℕ → Prop) [DecidablePred P] (M q : ℕ) :
    residueCount P M (q*M) = q * residueCount P M M := by
  have hcount (n : ℕ) : residueCount P M n = ∑ k ∈ Finset.range n, (if P (k%M) then 1 else 0) := by
    unfold residueCount
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hcount]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp [Nat.add_mod, Nat.add_mul]

private theorem periodic_tendsto (P : ℕ → Prop) [DecidablePred P] {M : ℕ} (hM : 0 < M) :
    Tendsto (fun N : ℕ => (residueCount P M N:ℝ)/(N:ℝ)) atTop
      (𝓝 ((residueCount P M M:ℝ)/(M:ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt ((M:ℝ)/ε)
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hNpos : 0 < N := (le_max_left _ _).trans hN
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hNpos
  have hMr : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hN₀r : (M:ℝ)/ε < N := hN₀.trans_le (by exact_mod_cast (le_max_right 1 N₀).trans hN)
  have hεN : (M:ℝ)/(N:ℝ) < ε :=
    (div_lt_iff₀ hNr).mpr (by nlinarith [(div_lt_iff₀ hε).mp hN₀r])
  let q := N/M
  let c := residueCount P M M
  have hmono : Monotone (residueCount P M) := by
    intro a b hab
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.range_mono hab)
  have hA := hmono (Nat.div_mul_le_self N M)
  have hB := hmono ((Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self q)).le
  change residueCount P M (q*M) ≤ residueCount P M N at hA
  change residueCount P M N ≤ residueCount P M ((q+1)*M) at hB
  rw [blocks] at hB
  rw [blocks] at hA
  have hA' : (q:ℝ)*(c:ℝ) ≤ (residueCount P M N:ℝ) := by exact_mod_cast hA
  have hB' : (residueCount P M N:ℝ) ≤ ((q:ℝ)+1)*(c:ℝ) := by exact_mod_cast hB
  have hc : (c:ℝ) ≤ M := by
    exact_mod_cast ((Finset.card_le_card (Finset.filter_subset (fun n => P (n%M)) (Finset.range M))).trans_eq (Finset.card_range M))
  have hc₀ : 0 ≤ (c:ℝ) := Nat.cast_nonneg c
  have hNm : (q:ℝ)*(M:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N M
  have hNn : (N:ℝ) ≤ ((q:ℝ)+1)*(M:ℝ) := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self q)).le
  change dist ((residueCount P M N:ℝ)/(N:ℝ)) ((c:ℝ)/(M:ℝ)) < ε
  rw [Real.dist_eq]
  apply (abs_lt).mpr
  constructor
  · have hC : (c:ℝ)/(M:ℝ) - (residueCount P M N:ℝ)/(N:ℝ) ≤ (M:ℝ)/(N:ℝ) := by
      have hh : (c:ℝ)/M ≤ ((residueCount P M N:ℝ)+M)/N := by
        apply (div_le_div_iff₀ hMr hNr).mpr
        nlinarith [mul_le_mul_of_nonneg_right hNn hc₀, mul_le_mul_of_nonneg_right hA' hMr.le,
          mul_le_mul_of_nonneg_right hc hMr.le]
      rw [add_div] at hh
      linarith
    linarith
  · have hC : (residueCount P M N:ℝ)/(N:ℝ) - (c:ℝ)/(M:ℝ) ≤ (M:ℝ)/(N:ℝ) := by
      have hh : ((residueCount P M N:ℝ)-M)/N ≤ (c:ℝ)/M := by
        apply (div_le_div_iff₀ hNr hMr).mpr
        nlinarith [mul_le_mul_of_nonneg_right hB' hMr.le, mul_le_mul_of_nonneg_right hNm hc₀,
          mul_le_mul_of_nonneg_right hc hMr.le]
      rw [sub_div] at hh
      linarith
    linarith

private theorem sieve_tendsto (Y : ℕ) :
    ∃ c : ℝ, Tendsto (fun N : ℕ => ((finiteSieve Y N).card : ℝ)/(N:ℝ)) atTop (𝓝 c) := by
  classical
  let M : ℕ := ∏ p ∈ Nat.primesLE Y, p^2
  have hM : 0 < M := Finset.prod_pos (fun p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _)
  let P (n : ℕ) := ∀ p ∈ Nat.primesLE Y, ¬ (p^2) ∣ (n+1)^2+1
  have periodic (n : ℕ) : P (n%M) ↔ P n := by
    unfold P
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    have hd : p^2 ∣ M := Finset.dvd_prod_of_mem (fun p => p^2) hp
    have hm := (Nat.mod_modEq n M).of_dvd hd
    have hh := (((hm.add (Nat.ModEq.refl 1)).pow 2).add (Nat.ModEq.refl 1))
    exact not_congr (hh.dvd_iff dvd_rfl)
  have count_eq (N : ℕ) : (finiteSieve Y N).card = residueCount P M N := by
    have he : finiteSieve Y N = ((Finset.range N).filter (fun n => P (n%M))).image (fun n => n+1) := by
      ext n
      constructor
      · intro hn
        obtain ⟨hr, hP⟩ := Finset.mem_filter.mp hn
        obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hr
        have e : n-1+1=n := by omega
        refine Finset.mem_image.mpr ⟨n-1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), (periodic _).mpr ?_⟩, e⟩
        simpa [P, e] using hP
      · intro hn
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hr,hP⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hr
          omega⟩, (periodic _).mp hP⟩
    rw [he, Finset.card_image_of_injOn (fun a ha b hb h => Nat.add_right_cancel h)]
    rfl
  refine ⟨(residueCount P M M:ℝ)/M, ?_⟩
  simp_rw [count_eq]
  exact periodic_tendsto P hM

private theorem prime_ratio_zero :
    Tendsto (fun N : ℕ => (Nat.primeCounting N:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have ht : Tendsto (fun x : ℝ => (Real.log 4+1)/Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlog.const_mul (Real.log 4+1)
  have he : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊:ℝ)/x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      positivity
    · filter_upwards [Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1),
        eventually_gt_atTop (1:ℝ)] with x hp hx
      apply (div_le_iff₀ (show 0<x by linarith)).mpr
      convert hp using 1 <;> ring
  have hh := he.comp (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop)
  change Tendsto (fun N : ℕ => (Nat.primeCounting ⌊(N:ℝ)⌋₊:ℝ)/(N:ℝ)) atTop (𝓝 0) at hh
  simpa only [Nat.floor_natCast] using hh

private noncomputable def fractionFree (N : ℕ) := ((squaresFree N).card : ℝ)/(N:ℝ)

private theorem fraction_limit : ∃ c : ℝ, Tendsto fractionFree atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨Y, hY⟩ := exists_nat_gt ((16:ℝ)/ε)
  have hYr : 0 < (Y:ℝ) := (by positivity : 0 < (16:ℝ)/ε).trans hY
  have hY₀ : 0 < Y := Nat.cast_pos.mp hYr
  have hYε : (2:ℝ)/Y < ε/8 := (div_lt_iff₀ hYr).mpr (by nlinarith [(div_lt_iff₀ hε).mp hY])
  obtain ⟨c,hc⟩ := sieve_tendsto Y
  obtain ⟨A,hA⟩ := Metric.tendsto_atTop.mp hc (ε/8) (by linarith)
  obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp prime_ratio_zero (ε/16) (by linarith)
  let N₀ := max 1 (max A B)
  have one (N : ℕ) (hN : N₀ ≤ N) : dist (fractionFree N) c < ε/2 := by
    have hN₀ : 0 < N := (le_max_left _ _).trans hN
    have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN₀
    have hcN := hA N ((le_max_left A B).trans ((le_max_right 1 (max A B)).trans hN))
    have hpN := hB N ((le_max_right A B).trans ((le_max_right 1 (max A B)).trans hN))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hpN
    have he := sieve_error Y N hY₀
    have hs : ((squaresFree N).card : ℝ) ≤ (finiteSieve Y N).card :=
      Nat.cast_le.mpr (Finset.card_le_card (true_subset Y N))
    have hgap : dist (fractionFree N) (((finiteSieve Y N).card:ℝ)/(N:ℝ)) < ε/4 := by
      rw [Real.dist_eq, fractionFree, abs_sub_comm, ← sub_div, abs_div,
        abs_of_nonneg (sub_nonneg.mpr hs), abs_of_pos hNr]
      apply (div_lt_iff₀ hNr).mpr
      have h' := (div_lt_iff₀ hNr).mp hpN
      nlinarith [mul_lt_mul_of_pos_right hYε hNr]
    exact (dist_triangle (fractionFree N) (((finiteSieve Y N).card:ℝ)/(N:ℝ)) c).trans_lt
      (by linarith [hgap, hcN])
  refine ⟨N₀, fun m hm n hn => ?_⟩
  have h₁ := one m hm
  have h₂ := one n hn
  exact (dist_triangle_right _ _ _).trans_lt (by linarith)

theorem target_bound : target_pred (1 / 1000000) := by
  obtain ⟨c, hc⟩ := fraction_limit
  obtain ⟨lo,hlo₁,hlo₂⟩ := exists_rat_btwn (show c-1/2000000 < c by linarith)
  obtain ⟨hi,hhi₁,hhi₂⟩ := exists_rat_btwn (show c < c+1/2000000 by linarith)
  exact ⟨by norm_num,c,lo,hi,hc,hlo₂.le,hhi₁.le,by linarith⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
