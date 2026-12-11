import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (θ : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/b30-fermat-cubic-rational-count-b/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Height exponent `θ` for nontrivial integer solutions to `x³ + y³ = z³ + w³` in `[-B, B]⁴`. -/
def target_pred (θ : ℝ) : Prop :=
  1 ≤ θ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B →
    (((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ
       Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      (fun t => t.1 ^ 3 + t.2.1 ^ 3 = t.2.2.1 ^ 3 + t.2.2.2 ^ 3 ∧
        t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧ t.1 + t.2.1 ≠ 0)).card : ℝ) ≤
      C * (B : ℝ) ^ (θ + ε)

open Filter

private theorem finite_prod_rpow {α : Type*} (S : Finset α) (f : α → ℝ)
    (h₀ : ∀ i ∈ S,0≤f i) (η : ℝ) :
    (∏ i ∈ S, f i^η)=(∏ i ∈ S, f i)^η := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Real.one_rpow]
  | @insert a s ha ih =>
    have h₁ : 0≤f a := h₀ _ (Finset.mem_insert_self _ _)
    have h₂ : ∀ i∈s,0≤f i := fun i hi => h₀ _ (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha,Finset.prod_insert ha,ih h₂,
      Real.mul_rpow h₁ (Finset.prod_nonneg h₂)]

private theorem divisor_subpower (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0<K ∧ ∀ n : ℕ, n≠0 → (n.divisors.card:ℝ)≤K*(n:ℝ)^η := by
  classical
  let q := ((2:ℝ)^η)⁻¹
  have hq : 0<q := inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hq₁ : q<1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hη)
  let K₀ := (1-q)⁻¹
  have hK : 1≤K₀ := by
    unfold K₀
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by linarith only [hq₁])).mpr
    linarith only [hq]
  have hs := summable_geometric_of_lt_one hq.le hq₁
  have hbase (e : ℕ) : (e:ℝ)+1≤K₀*((2:ℝ)^η)^e := by
    have hsum := hs.sum_le_tsum (Finset.range (e+1)) (fun i _ => pow_nonneg hq.le i)
    rw [tsum_geometric_of_lt_one hq.le hq₁] at hsum
    have hmul : ((e:ℝ)+1)*q^e ≤ ∑ i ∈ Finset.range (e+1),q^i := by
      have hrow : (∑ i ∈ Finset.range (e+1),q^e) ≤ ∑ i ∈ Finset.range (e+1),q^i := by
        apply Finset.sum_le_sum
        intro i hi
        exact pow_le_pow_of_le_one hq.le hq₁.le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using hrow
    have hmul' : ((e:ℝ)+1)*q^e≤K₀ := hmul.trans hsum
    have hp : 0<((2:ℝ)^η)^e := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
    rw [show q^e = (((2:ℝ)^η)^e)⁻¹ by unfold q; rw [inv_pow],← div_eq_mul_inv] at hmul'
    exact (div_le_iff₀ hp).mp hmul'
  have hAt : Tendsto (fun n : ℕ => (n:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := (eventually_atTop.1 (hAt (eventually_ge_atTop (2:ℝ))))
  let A (p : ℕ) : ℝ := if p<M then K₀ else 1
  have hA (p : ℕ) : 1≤A p := by unfold A; split; exact hK; rfl
  have hfactor (p e : ℕ) (hp : p.Prime) : (e:ℝ)+1≤A p * ((p:ℝ)^η)^e := by
    unfold A
    split
    · have hpp : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hx := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤2) hpp hη.le
      exact (hbase e).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (zero_le_one.trans hK))
    · rename_i hn
      have hpp := hM p (le_of_not_gt hn)
      have h2 (e : ℕ) : (e:ℝ)+1≤(2:ℝ)^e := by
        induction e with
        | zero => norm_num
        | succ e ih =>
          rw [Nat.cast_succ,pow_succ]
          linarith only [ih,show (0:ℝ)≤e from Nat.cast_nonneg _]
      rw [one_mul]
      exact (h2 e).trans (pow_le_pow_left₀ (by norm_num) hpp _)
  refine ⟨K₀^M,pow_pos (zero_lt_one.trans_le hK) _,?_⟩
  intro n hn
  let S := n.primeFactors
  let a := n.factorization
  let T := S ∪ Finset.range M
  have hAprod : (∏ p ∈ S, A p) ≤ K₀^M := by
    have hT : (∏ p ∈ Finset.range M, A p) = ∏ p ∈ T,A p := by
      apply Finset.prod_subset Finset.subset_union_right
      intro p _ hp
      exact ite_eq_right (fun h => hp (Finset.mem_range.mpr h))
    have hR : (∏ p ∈ Finset.range M,A p)=K₀^M := by
      calc
        _ = ∏ p ∈ Finset.range M,K₀ :=
          Finset.prod_congr rfl (fun p hp => ite_eq_left (Finset.mem_range.mp hp))
        _ = _ := by rw [Finset.prod_const,Finset.card_range]
    rw [← hR,hT]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
      (fun p _ => zero_le_one.trans (hA p)) (fun p _ _ => hA p)
  have hprod : (n:ℝ) = ∏ p ∈ S, (p:ℝ)^a p := by
    have h := congrArg (fun v : ℕ => (v:ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
    push_cast at h
    exact h
  rw [Nat.card_divisors hn,Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  change (∏ p∈S, ((a p:ℝ)+1))≤_
  calc
    _ ≤ ∏ p ∈ S, A p * ((p:ℝ)^η)^a p :=
      Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => hfactor p _ (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ S,A p)*(n:ℝ)^η := by
      rw [Finset.prod_mul_distrib,hprod]
      congr 1
      rw [← finite_prod_rpow S _ (fun p _ => by positivity)]
      apply Finset.prod_congr rfl
      intro p _
      rw [← Real.rpow_natCast ((p:ℝ)^η),← Real.rpow_natCast (p:ℝ),← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity),mul_comm η]
    _ ≤ _ := mul_le_mul_of_nonneg_right hAprod (by positivity)
private def cubeBox (B : ℕ) : Finset ℤ := Finset.Icc (-(B:ℤ)) (B:ℤ)

private def cubeFiber (B : ℕ) (s : ℤ) : Finset (ℤ × ℤ) :=
  (cubeBox B ×ˢ cubeBox B).filter (fun p => p.1^3+p.2^3=s)

private theorem cubeFactor (a b : ℤ) : a^3+b^3=(a+b)*((a+b)^2-3*a*b) := by ring

private def cubeKey (p : ℤ × ℤ) : ℕ × Bool × Bool :=
  ((p.1+p.2).natAbs, decide (0≤p.1+p.2), decide (p.1≤p.2))

private theorem cubeKey_inj (B : ℕ) {s : ℤ} (hs : s≠0) :
    Set.InjOn cubeKey (cubeFiber B s : Set (ℤ × ℤ)) := by
  intro p hp q hq he
  have hpS := (Finset.mem_filter.mp hp).2
  have hqS := (Finset.mem_filter.mp hq).2
  have hA := congrArg (fun r : ℕ × Bool × Bool => r.1) he
  have hSign := congrArg (fun r : ℕ × Bool × Bool => r.2.1) he
  have hOrder := congrArg (fun r : ℕ × Bool × Bool => r.2.2) he
  change (p.1+p.2).natAbs=(q.1+q.2).natAbs at hA
  change decide (0≤p.1+p.2)=decide (0≤q.1+q.2) at hSign
  change decide (p.1≤p.2)=decide (q.1≤q.2) at hOrder
  have hsum : p.1+p.2=q.1+q.2 := by
    by_cases hp₀ : 0≤p.1+p.2
    · have hq₀ : 0≤q.1+q.2 := of_decide_eq_true (hSign.symm.trans (decide_eq_true hp₀))
      exact (Int.natAbs_inj_of_nonneg_of_nonneg hp₀ hq₀).mp hA
    · have hq₀ : ¬0≤q.1+q.2 := of_decide_eq_false (hSign.symm.trans (decide_eq_false hp₀))
      exact (Int.natAbs_inj_of_nonpos_of_nonpos (le_of_not_ge hp₀) (le_of_not_ge hq₀)).mp hA
  have hp₀ : p.1+p.2 ≠ 0 := by
    intro h
    rw [cubeFactor,h,zero_mul] at hpS
    exact hs hpS.symm
  have heq := hpS.trans hqS.symm
  rw [cubeFactor,cubeFactor,← hsum] at heq
  have hprod : p.1*p.2=q.1*q.2 := by
    have h := mul_left_cancel₀ hp₀ heq
    nlinarith only [h]
  have hroot : (p.1-q.1)*(p.1-q.2)=0 := by
    linear_combination p.1*hsum-hprod
  rcases mul_eq_zero.mp hroot with h|h
  · apply Prod.ext <;> omega
  · have hpq : p.1=q.2 := sub_eq_zero.mp h
    have hqp : p.2=q.1 := by omega
    rw [hpq,hqp] at hOrder
    by_cases ht : q.1≤q.2
    · have hh : q.2≤q.1 := of_decide_eq_true (hOrder.trans (decide_eq_true ht))
      apply Prod.ext <;> omega
    · have hh : ¬q.2≤q.1 := of_decide_eq_false (hOrder.trans (decide_eq_false ht))
      omega

private theorem cubeFiber_bound (B : ℕ) {s : ℤ} (hs : s≠0) :
    (cubeFiber B s).card ≤ 4*s.natAbs.divisors.card := by
  let T := s.natAbs.divisors ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
  have hT : (cubeFiber B s).image cubeKey ⊆ T := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have he := (Finset.mem_filter.mp hp).2
    rw [cubeFactor] at he
    have hd : p.1+p.2∣s := ⟨(p.1+p.2)^2-3*p.1*p.2,he.symm⟩
    refine Finset.mem_product.mpr ⟨?_,Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩
    exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd,Int.natAbs_ne_zero.mpr hs⟩
  have hc := Finset.card_le_card hT
  rw [Finset.card_image_of_injOn (cubeKey_inj B hs)] at hc
  simp only [T,Finset.card_product,Finset.card_univ,Fintype.card_bool] at hc
  omega

private theorem cubeSum_ne_zero {x y : ℤ} (h : x+y≠0) : x^3+y^3≠0 := by
  rw [cubeFactor]
  apply mul_ne_zero h
  have hpos : 0 < (x+y)^2-3*x*y := by
    have hs := sq_pos_of_ne_zero h
    nlinarith only [hs,sq_nonneg (x-y)]
  exact hpos.ne'

private theorem cubeSum_abs (B : ℕ) {x y : ℤ} (hx : x∈cubeBox B) (hy : y∈cubeBox B) :
    ((x^3+y^3).natAbs:ℝ) ≤ 2*(B:ℝ)^3 := by
  have hX : |x|≤(B:ℤ) := abs_le.mpr (Finset.mem_Icc.mp hx)
  have hY : |y|≤(B:ℤ) := abs_le.mpr (Finset.mem_Icc.mp hy)
  have hx' : |x^3|≤(B:ℤ)^3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hX _
  have hy' : |y^3|≤(B:ℤ)^3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hY _
  have hc := (abs_add_le (x^3) (y^3)).trans (add_le_add hx' hy')
  rw [← Int.natCast_natAbs] at hc
  have hh : (((x^3+y^3).natAbs):ℤ) ≤ 2*(B:ℤ)^3 := by linarith only [hc]
  exact_mod_cast hh

private theorem cube_count (B : ℕ) (hB : 2≤B) {η K : ℝ} (hη : 0<η) (hK : 0<K)
    (hdiv : ∀ n : ℕ, n≠0 → (n.divisors.card:ℝ) ≤ K*(n:ℝ)^η) :
    ((((cubeBox B ×ˢ (cubeBox B ×ˢ (cubeBox B ×ˢ cubeBox B))).filter
      (fun t => t.1 ^ 3 + t.2.1 ^ 3 = t.2.2.1 ^ 3 + t.2.2.2 ^ 3 ∧
        t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧ t.1 + t.2.1 ≠ 0)).card:ℝ)) ≤
    (36*K*(2:ℝ)^η)*(B:ℝ)^(2+3*η) := by
  let S := cubeBox B
  let M := 4*K*(2*(B:ℝ)^3)^η
  let P (x y : ℤ) (z : ℤ × ℤ) :=
    x^3+y^3=z.1^3+z.2^3 ∧ x≠z.1 ∧ x≠z.2 ∧ x+y≠0
  have hM : 0≤M := by unfold M; positivity
  have hrow (x y : ℤ) (hx : x∈S) (hy : y∈S) :
      (((S ×ˢ S).filter (P x y)).card:ℝ)≤M := by
    by_cases hzero : x+y=0
    · have he : ((S ×ˢ S).filter (P x y))=∅ := by
        ext z
        simp only [P,hzero,ne_self_iff_false,and_false,Finset.mem_filter,Finset.notMem_empty]
      rw [he,Finset.card_empty,Nat.cast_zero]
      exact hM
    · let s := x^3+y^3
      have hs : s≠0 := cubeSum_ne_zero hzero
      have hsub : ((S ×ˢ S).filter (P x y))⊆cubeFiber B s := by
        intro z hz
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.1.symm⟩
      have hb : ((cubeFiber B s).card:ℝ) ≤ 4*(s.natAbs.divisors.card:ℝ) := by
        exact_mod_cast cubeFiber_bound B hs
      have hD := hdiv s.natAbs (Int.natAbs_ne_zero.mpr hs)
      have hpow := Real.rpow_le_rpow (by positivity) (cubeSum_abs B hx hy) hη.le
      have hcard : (((S ×ˢ S).filter (P x y)).card:ℝ)≤(cubeFiber B s).card := by
        exact_mod_cast Finset.card_le_card hsub
      unfold M
      calc
        _ ≤ 4*(s.natAbs.divisors.card:ℝ) := hcard.trans hb
        _ ≤ 4*(K*(s.natAbs:ℝ)^η) := mul_le_mul_of_nonneg_left hD (by norm_num)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hpow (by positivity : 0≤(4:ℝ)*K)
          simpa only [mul_assoc] using hh
  have htot :
      ((((S ×ˢ (S ×ˢ (S ×ˢ S))).filter
        (fun t => P t.1 t.2.1 (t.2.2.1,t.2.2.2))).card:ℝ)) ≤
      ((S.card:ℝ)*(S.card:ℝ))*M := by
    have he :
        ((S ×ˢ (S ×ˢ (S ×ˢ S))).filter (fun t => P t.1 t.2.1 (t.2.2.1,t.2.2.2))).card =
        ∑ x ∈ S, ∑ y ∈ S, ((S ×ˢ S).filter (P x y)).card := by
      rw [Finset.card_filter,Finset.sum_product,Finset.sum_congr rfl]
      intro x _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.card_filter]
    rw [he]
    push_cast
    calc
      _ ≤ ∑ x ∈ S, ∑ y ∈ S, M :=
        Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hrow x y hx hy))
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
  have hcard : (S.card:ℝ)=2*(B:ℝ)+1 := by
    show ((cubeBox B).card:ℝ)=_
    unfold cubeBox
    rw [Int.card_Icc]
    have he : (B:ℤ)+1-(-(B:ℤ)) = ((2*B+1:ℕ):ℤ) := by push_cast; ring
    rw [he,Int.toNat_natCast]
    push_cast
    rfl
  have hB₀ : 0≤(B:ℝ) := by positivity
  have hB₁ : (1:ℝ)≤B := by exact_mod_cast (show 1≤B by omega)
  have hpow : (S.card:ℝ)*(S.card:ℝ) ≤ 9*(B:ℝ)^2 := by
    rw [hcard]
    have h : 2*(B:ℝ)+1 ≤ 3*(B:ℝ) := by linarith only [hB₁]
    nlinarith only [pow_le_pow_left₀ (by positivity : (0:ℝ)≤2*(B:ℝ)+1) h 2]
  refine htot.trans ((mul_le_mul_of_nonneg_right hpow hM).trans ?_)
  unfold M
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast (B:ℝ) 3,← Real.rpow_mul hB₀,
    ← Real.rpow_natCast (B:ℝ) 2,
    Real.rpow_add (zero_lt_one.trans_le hB₁),Nat.cast_ofNat,Nat.cast_ofNat]
  ring_nf <;> exact le_rfl

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num,?_⟩
  intro ε hε
  let η := ε/3
  have hη : 0<η := by unfold η; positivity
  obtain ⟨K,hK,hdiv⟩ := divisor_subpower η hη
  refine ⟨36*K*(2:ℝ)^η,by positivity,?_⟩
  intro B hB
  have h := cube_count B hB hη hK hdiv
  rw [show (2:ℝ)+3*η=2+ε by unfold η; ring] at h
  exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
