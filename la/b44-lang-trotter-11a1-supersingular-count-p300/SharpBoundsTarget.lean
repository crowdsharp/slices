import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.NatFactorial

namespace SharpBounds

/-- Supersingular Prime Count π_{E,0}(300) ≤ C on Minimal Conductor Curve E_{11a1} : y² + y = x³ − x² − 10x − 20 (`|{2 <= p <= 300 prime, p != 11 : #E_{11a1}^{aff}(F_p) = p}| <= C  (6 -> sharp 3: {19, 29, 199})`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 2 300).filter (fun p => Nat.Prime p ∧ p ≠ 11 ∧ ((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % p = (xy.1 ^ 3 + 20 * p ^ 2 - xy.1 ^ 2 - 10 * xy.1 - 20) % p)).card = p)).card : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

private theorem sum_range_list (f : ℕ → ℕ) (n : ℕ) :
    (∑ x ∈ Finset.range n, f x) = ((List.range n).map f).sum := by
  change ((Multiset.range n).map f).sum = _
  rfl

private def countResidues (p : ℕ) (f g h : ℕ → ℕ) : ℕ :=
  let vals := (List.range p).map (fun y => g y % p)
  ((List.range p).map (fun x => vals.count ((h x + p - (f x % p)) % p))).sum

private theorem list_count_as_sum (s : List ℕ) (t : ℕ) :
    s.count t = (s.map (fun a => if a = t then (1 : ℕ) else 0)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases ha : a = t
    · subst a
      simp [ih, Nat.add_comm]
    · simp [ha, Ne.symm ha, ih]

private theorem count_eq (p : ℕ) (hp : 0 < p) (f g h : ℕ → ℕ) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun xy => (g xy.2 + f xy.1) % p = h xy.1 % p)).card = countResidues p f g h := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  unfold countResidues
  rw [← sum_range_list]
  apply Finset.sum_congr rfl
  intro x hx
  rw [list_count_as_sum, List.map_map, ← sum_range_list]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Function.comp_apply]
  have ha := Nat.mod_lt (f x) hp
  have he : h x + p - f x % p + f x % p = h x + p := by omega
  have hmod : (g y + f x) % p = h x % p ↔
      g y % p = (h x + p - f x % p) % p := by
    have hm : Nat.ModEq p (f x % p) (f x) := Nat.mod_modEq _ _
    have hn : Nat.ModEq p ((h x + p - f x % p) + f x % p) (h x) := by simp [he, Nat.ModEq]
    change Nat.ModEq p (g y + f x) (h x) ↔ Nat.ModEq p (g y) (h x+p-f x%p)
    exact ⟨fun h' => hm.symm.add_right_cancel (h'.trans hn.symm),
      fun h' => (h'.add hm.symm).trans hn⟩
  simp only [hmod]

private def rootCount (p t : ℕ) : ℕ :=
  if t % p = 0 then 1 else if (t % p) ^ (p / 2) % p = 1 then 2 else 0

private theorem eq_rootCount (p t : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (Finset.univ.filter (fun z : ZMod p => z ^ 2 = (t : ZMod p))).card = rootCount p t := by
  have hc := legendreSym.card_sqrts (p := p) hp (t : ℤ)
  rw [Set.toFinset_ofPred] at hc
  simp only [Int.cast_natCast] at hc
  have p₁ : 1 < p := (Fact.out : p.Prime).one_lt
  have hz : (t : ZMod p) = 0 ↔ t % p = 0 := by
    simpa using ZMod.natCast_eq_natCast_iff' t 0 p
  have hpow : (t : ZMod p) ^ (p / 2) = 1 ↔ (t % p) ^ (p / 2) % p = 1 := by
    suffices ((t % p : ℕ) : ZMod p) ^ (p / 2) = 1 ↔ (t % p) ^ (p / 2) % p = 1 by
      simpa only [ZMod.natCast_mod] using this
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt p₁] using
      ZMod.natCast_eq_natCast_iff' ((t % p) ^ (p / 2)) 1 p
  unfold rootCount
  split
  · next ht =>
      have h := (legendreSym.eq_zero_iff p (t : ℤ)).mpr (by simpa using hz.mpr ht)
      rw [h] at hc
      omega
  · next ht =>
      have ht' : (t : ZMod p) ≠ 0 := mt hz.mp ht
      have hh := (legendreSym.eq_one_iff' (p := p) ht').trans (ZMod.euler_criterion p ht')
      split
      · next ht₁ =>
          rw [hh.mpr (hpow.mpr ht₁)] at hc
          omega
      · next ht₁ =>
          have h := (legendreSym.eq_neg_one_iff_not_one (p := p) (by simpa using ht')).mpr
            (mt hh.mp (mt hpow.mp ht₁))
          rw [h] at hc
          omega

private theorem sum_mod {A : Type} [AddCommMonoid A] (p : ℕ) [NeZero p] (f : ZMod p → A) :
    (∑ y ∈ Finset.range p, f (y : ZMod p)) = ∑ y : ZMod p, f y := by
  apply Finset.sum_bij (fun (y : ℕ) _ => (y : ZMod p))
  · simp
  · intro a ha b hb h
    simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val h
  · intro y hy
    exact ⟨y.val, Finset.mem_range.mpr y.val_lt, ZMod.natCast_zmod_val y⟩
  · simp

private theorem count_y (p d t : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (∑ y ∈ Finset.range p, if (y^2 + d*y) % p = t % p then (1 : ℕ) else 0) =
      rootCount p (4*t + d^2) := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod p) ≠ 0
    intro hzero
    have h : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact hp (le_antisymm (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp hzero)) h)
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun y => 2*y+d
      invFun := fun z => (z-d)/2
      left_inv := fun y => by dsimp; field_simp <;> ring
      right_inv := fun z => by dsimp; field_simp <;> ring }
  have he (y : ZMod p) : y^2 + (d : ZMod p)*y = (t : ZMod p) ↔
      (e y)^2 = ((4*t+d^2 : ℕ) : ZMod p) := by
    change y^2 + (d : ZMod p)*y = (t : ZMod p) ↔
      (2*y+d)^2 = ((4*t+d^2 : ℕ) : ZMod p)
    push_cast
    have h₄ : (4 : ZMod p) ≠ 0 := by
      have h := mul_ne_zero h₂ h₂
      convert h using 1 <;> ring
    rw [show (2*y+(d : ZMod p))^2 = 4*(y^2+d*y)+d^2 by ring]
    rw [add_left_inj, mul_right_inj' h₄]
  calc
    _ = ∑ y ∈ Finset.range p, (if (y : ZMod p)^2 + d*y = t then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hh := (ZMod.natCast_eq_natCast_iff' (y^2+d*y) t p).symm
      push_cast at hh
      simp only [hh]
    _ = ∑ y : ZMod p, (if y^2 + d*y = t then (1 : ℕ) else 0) :=
      sum_mod p (fun y : ZMod p => if y^2+d*y=t then (1 : ℕ) else 0)
    _ = ∑ z : ZMod p, (if z^2 = ((4*t+d^2 : ℕ) : ZMod p) then (1 : ℕ) else 0) := by
      apply Fintype.sum_equiv e
      intro y
      simp only [he y]
    _ = _ := by rw [Finset.sum_boole, eq_rootCount p (4*t+d^2) hp]; rfl

private def countEuler (p d : ℕ) (f h : ℕ → ℕ) : ℕ :=
  ((List.range p).map (fun x => rootCount p (4*(h x+p-f x%p)+d^2))).sum

private theorem countResidues_eq_euler (p d : ℕ) (f h : ℕ → ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    countResidues p f (fun y => y^2+d*y) h = countEuler p d f h := by
  unfold countResidues countEuler
  rw [← sum_range_list, ← sum_range_list]
  apply Finset.sum_congr rfl
  intro x hx
  rw [list_count_as_sum, List.map_map, ← sum_range_list, ← count_y p d _ hp]
  rfl

private theorem count_eq_300 (p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 0 (p-1) ×ˢ Finset.Icc 0 (p-1)).filter
      (fun xy => (xy.2 ^ 2 + xy.2) % p = (xy.1 ^ 3 + 20*p^2 - xy.1^2 - 10*xy.1 - 20) % p)).card =
        countResidues p (fun _ => 0) (fun y => y^2+y)
          (fun x => x^3 + 20*p^2 - x^2 - 10*x - 20) := by
  have hr : Finset.Icc 0 (p-1) = Finset.range p := by
    ext x
    simp
    omega
  rw [hr]
  simpa using count_eq p hp (fun _ => 0) (fun y => y^2+y)
    (fun x => x^3 + 20*p^2 - x^2 - 10*x - 20)

private def fastPointCount (p : ℕ) := countEuler p 1 (fun _ => 0) (fun x => x^3+20*p^2-x^2-10*x-20)

private theorem point_count (p : ℕ) (hprime : p.Prime) (hp : p ≠ 2) :
    ((Finset.Icc 0 (p-1) ×ˢ Finset.Icc 0 (p-1)).filter (fun xy => (xy.2^2+xy.2)%p=(xy.1^3+20*p^2-xy.1^2-10*xy.1-20)%p)).card = fastPointCount p := by
  letI : Fact p.Prime := ⟨hprime⟩
  rw [count_eq_300 p hprime.pos]
  simpa only [Nat.one_mul, fastPointCount] using countResidues_eq_euler p 1 (fun _ => 0) (fun x => x^3+20*p^2-x^2-10*x-20) hp


private def candidatePrimes0 : List ℕ := [3, 5, 7, 13, 17, 19, 23]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked0 :
    candidatePrimes0.filter (fun p => decide (fastPointCount p = p)) = [19] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes0 (p : ℕ) (hprime : p.Prime) (hlo : 3 ≤ p) (hhi : p ≤ 27) (h11 : p ≠ 11) :
    p ∈ candidatePrimes0 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes1 : List ℕ := [29, 31, 37, 41, 43, 47]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked1 :
    candidatePrimes1.filter (fun p => decide (fastPointCount p = p)) = [29] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes1 (p : ℕ) (hprime : p.Prime) (hlo : 28 ≤ p) (hhi : p ≤ 52) (h11 : p ≠ 11) :
    p ∈ candidatePrimes1 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes2 : List ℕ := [53, 59, 61, 67, 71, 73]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked2 :
    candidatePrimes2.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes2 (p : ℕ) (hprime : p.Prime) (hlo : 53 ≤ p) (hhi : p ≤ 77) (h11 : p ≠ 11) :
    p ∈ candidatePrimes2 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes3 : List ℕ := [79, 83, 89, 97, 101]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked3 :
    candidatePrimes3.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes3 (p : ℕ) (hprime : p.Prime) (hlo : 78 ≤ p) (hhi : p ≤ 102) (h11 : p ≠ 11) :
    p ∈ candidatePrimes3 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes4 : List ℕ := [103, 107, 109, 113, 127]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked4 :
    candidatePrimes4.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes4 (p : ℕ) (hprime : p.Prime) (hlo : 103 ≤ p) (hhi : p ≤ 127) (h11 : p ≠ 11) :
    p ∈ candidatePrimes4 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes5 : List ℕ := [131, 137, 139, 149, 151]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked5 :
    candidatePrimes5.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes5 (p : ℕ) (hprime : p.Prime) (hlo : 128 ≤ p) (hhi : p ≤ 152) (h11 : p ≠ 11) :
    p ∈ candidatePrimes5 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes6 : List ℕ := [157, 163, 167, 173]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked6 :
    candidatePrimes6.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes6 (p : ℕ) (hprime : p.Prime) (hlo : 153 ≤ p) (hhi : p ≤ 177) (h11 : p ≠ 11) :
    p ∈ candidatePrimes6 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes7 : List ℕ := [179, 181, 191, 193, 197, 199]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked7 :
    candidatePrimes7.filter (fun p => decide (fastPointCount p = p)) = [199] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes7 (p : ℕ) (hprime : p.Prime) (hlo : 178 ≤ p) (hhi : p ≤ 202) (h11 : p ≠ 11) :
    p ∈ candidatePrimes7 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes8 : List ℕ := [211, 223, 227]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked8 :
    candidatePrimes8.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes8 (p : ℕ) (hprime : p.Prime) (hlo : 203 ≤ p) (hhi : p ≤ 227) (h11 : p ≠ 11) :
    p ∈ candidatePrimes8 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes9 : List ℕ := [229, 233, 239, 241, 251]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked9 :
    candidatePrimes9.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes9 (p : ℕ) (hprime : p.Prime) (hlo : 228 ≤ p) (hhi : p ≤ 252) (h11 : p ≠ 11) :
    p ∈ candidatePrimes9 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes10 : List ℕ := [257, 263, 269, 271, 277]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked10 :
    candidatePrimes10.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes10 (p : ℕ) (hprime : p.Prime) (hlo : 253 ≤ p) (hhi : p ≤ 277) (h11 : p ≠ 11) :
    p ∈ candidatePrimes10 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes11 : List ℕ := [281, 283, 293]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked11 :
    candidatePrimes11.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes11 (p : ℕ) (hprime : p.Prime) (hlo : 278 ≤ p) (hhi : p ≤ 300) (h11 : p ≠ 11) :
    p ∈ candidatePrimes11 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidates := candidatePrimes0 ++ (candidatePrimes1 ++ (candidatePrimes2 ++ (candidatePrimes3 ++ (candidatePrimes4 ++ (candidatePrimes5 ++ (candidatePrimes6 ++ (candidatePrimes7 ++ (candidatePrimes8 ++ (candidatePrimes9 ++ (candidatePrimes10 ++ (candidatePrimes11)))))))))))

private theorem in_primes (p : ℕ) (hprime : p.Prime) (hlo : 3 ≤ p) (hhi : p ≤ 300) (h11 : p ≠ 11) :
    p ∈ candidates := by
  simp only [candidates, List.mem_append]
  by_cases h0 : p ≤ 27
  · exact Or.inl (primes0 p hprime (by omega) (by omega) h11)
  right
  by_cases h1 : p ≤ 52
  · exact Or.inl (primes1 p hprime (by omega) (by omega) h11)
  right
  by_cases h2 : p ≤ 77
  · exact Or.inl (primes2 p hprime (by omega) (by omega) h11)
  right
  by_cases h3 : p ≤ 102
  · exact Or.inl (primes3 p hprime (by omega) (by omega) h11)
  right
  by_cases h4 : p ≤ 127
  · exact Or.inl (primes4 p hprime (by omega) (by omega) h11)
  right
  by_cases h5 : p ≤ 152
  · exact Or.inl (primes5 p hprime (by omega) (by omega) h11)
  right
  by_cases h6 : p ≤ 177
  · exact Or.inl (primes6 p hprime (by omega) (by omega) h11)
  right
  by_cases h7 : p ≤ 202
  · exact Or.inl (primes7 p hprime (by omega) (by omega) h11)
  right
  by_cases h8 : p ≤ 227
  · exact Or.inl (primes8 p hprime (by omega) (by omega) h11)
  right
  by_cases h9 : p ≤ 252
  · exact Or.inl (primes9 p hprime (by omega) (by omega) h11)
  right
  by_cases h10 : p ≤ 277
  · exact Or.inl (primes10 p hprime (by omega) (by omega) h11)
  right
  exact primes11 p hprime (by omega) (by omega) h11

private theorem test_candidates (p : ℕ) (hp : p ∈ candidates) (h : fastPointCount p = p) :
    p ∈ [19, 29, 199] := by
  have hm : p ∈ candidates.filter (fun q => decide (fastPointCount q = q)) :=
    List.mem_filter.mpr ⟨hp, by simp [h]⟩
  simpa only [candidates, List.filter_append, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, List.nil_append, List.cons_append] using hm

theorem target_bound : target_pred (3) := by
  unfold target_pred
  apply Nat.cast_le.mpr
  apply Finset.card_le_card (t := ({19,29,199} : Finset ℕ))
  intro p hp
  obtain ⟨hi, hprime, h11, hcount⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  by_cases h₂ : p = 2
  · subst p
    have ht : ((Finset.Icc 0 (2-1) ×ˢ Finset.Icc 0 (2-1)).filter (fun xy =>
        (xy.2^2+xy.2)%2=(xy.1^3+20*2^2-xy.1^2-10*xy.1-20)%2)).card ≠ 2 := by decide
    exact (ht hcount).elim
  · rw [point_count p hprime h₂] at hcount
    have hm := test_candidates p (in_primes p hprime (by omega) hhi h11) hcount
    simpa using hm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
