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

open Classical

namespace SharpBounds

/-- Normalized Lang–Trotter Supersingular Ratio π_{E,0}(500) · log(500) / √500 ≤ C on E : y² = x³ − x + 1 (`pi_{E, 0}(500) * log(500) / sqrt(500) <= C  (5 * log(500) / sqrt(500) = 1.389629...)`). -/
def target_pred (C : ℝ) : Prop :=
  (((((Finset.Icc 5 500).filter (fun p => Nat.Prime p ∧ (((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2 ^ 2 + xy.1) % p = (xy.1 ^ 3 + 1) % p)).card) = p)).card : ℕ) : ℝ) * Real.log 500) ≤ C * Real.sqrt 500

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

private theorem count_eq_500 (p : ℕ) (hp : 0 < p) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun xy => (xy.2 ^ 2 + xy.1) % p = (xy.1 ^ 3 + 1) % p)).card =
        countResidues p id (fun y => y^2) (fun x => x^3+1) :=
  count_eq p hp id (fun y => y^2) (fun x => x^3+1)

private def fastPointCount (p : ℕ) := countEuler p 0 id (fun x => x^3+1)

private theorem point_count (p : ℕ) (hprime : p.Prime) (hp : p ≠ 2) :
    ((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2^2+xy.1)%p=(xy.1^3+1)%p)).card = fastPointCount p := by
  letI : Fact p.Prime := ⟨hprime⟩
  rw [count_eq_500 p hprime.pos]
  simpa only [Nat.zero_mul, add_zero, fastPointCount] using countResidues_eq_euler p 0 id (fun x => x^3+1) hp


private def candidatePrimes0 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked0 :
    candidatePrimes0.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes0 (p : ℕ) (hprime : p.Prime) (hlo : 5 ≤ p) (hhi : p ≤ 29) :
    p ∈ candidatePrimes0 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes1 : List ℕ := [31, 37, 41, 43, 47, 53]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked1 :
    candidatePrimes1.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes1 (p : ℕ) (hprime : p.Prime) (hlo : 30 ≤ p) (hhi : p ≤ 54) :
    p ∈ candidatePrimes1 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes2 : List ℕ := [59, 61, 67, 71, 73, 79]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked2 :
    candidatePrimes2.filter (fun p => decide (fastPointCount p = p)) = [59] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes2 (p : ℕ) (hprime : p.Prime) (hlo : 55 ≤ p) (hhi : p ≤ 79) :
    p ∈ candidatePrimes2 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes3 : List ℕ := [83, 89, 97, 101, 103]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked3 :
    candidatePrimes3.filter (fun p => decide (fastPointCount p = p)) = [97] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes3 (p : ℕ) (hprime : p.Prime) (hlo : 80 ≤ p) (hhi : p ≤ 104) :
    p ∈ candidatePrimes3 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes4 : List ℕ := [107, 109, 113, 127]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked4 :
    candidatePrimes4.filter (fun p => decide (fastPointCount p = p)) = [109] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes4 (p : ℕ) (hprime : p.Prime) (hlo : 105 ≤ p) (hhi : p ≤ 129) :
    p ∈ candidatePrimes4 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes5 : List ℕ := [131, 137, 139, 149, 151]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked5 :
    candidatePrimes5.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes5 (p : ℕ) (hprime : p.Prime) (hlo : 130 ≤ p) (hhi : p ≤ 154) :
    p ∈ candidatePrimes5 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes6 : List ℕ := [157, 163, 167, 173, 179]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked6 :
    candidatePrimes6.filter (fun p => decide (fastPointCount p = p)) = [157] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes6 (p : ℕ) (hprime : p.Prime) (hlo : 155 ≤ p) (hhi : p ≤ 179) :
    p ∈ candidatePrimes6 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes7 : List ℕ := [181, 191, 193, 197, 199]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked7 :
    candidatePrimes7.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes7 (p : ℕ) (hprime : p.Prime) (hlo : 180 ≤ p) (hhi : p ≤ 204) :
    p ∈ candidatePrimes7 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes8 : List ℕ := [211, 223, 227, 229]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked8 :
    candidatePrimes8.filter (fun p => decide (fastPointCount p = p)) = [227] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes8 (p : ℕ) (hprime : p.Prime) (hlo : 205 ≤ p) (hhi : p ≤ 229) :
    p ∈ candidatePrimes8 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes9 : List ℕ := [233, 239, 241, 251]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked9 :
    candidatePrimes9.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes9 (p : ℕ) (hprime : p.Prime) (hlo : 230 ≤ p) (hhi : p ≤ 254) :
    p ∈ candidatePrimes9 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes10 : List ℕ := [257, 263, 269, 271, 277]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked10 :
    candidatePrimes10.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes10 (p : ℕ) (hprime : p.Prime) (hlo : 255 ≤ p) (hhi : p ≤ 279) :
    p ∈ candidatePrimes10 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes11 : List ℕ := [281, 283, 293]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked11 :
    candidatePrimes11.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes11 (p : ℕ) (hprime : p.Prime) (hlo : 280 ≤ p) (hhi : p ≤ 304) :
    p ∈ candidatePrimes11 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes12 : List ℕ := [307, 311, 313, 317]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked12 :
    candidatePrimes12.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes12 (p : ℕ) (hprime : p.Prime) (hlo : 305 ≤ p) (hhi : p ≤ 329) :
    p ∈ candidatePrimes12 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes13 : List ℕ := [331, 337, 347, 349, 353]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked13 :
    candidatePrimes13.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes13 (p : ℕ) (hprime : p.Prime) (hlo : 330 ≤ p) (hhi : p ≤ 354) :
    p ∈ candidatePrimes13 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes14 : List ℕ := [359, 367, 373, 379]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked14 :
    candidatePrimes14.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes14 (p : ℕ) (hprime : p.Prime) (hlo : 355 ≤ p) (hhi : p ≤ 379) :
    p ∈ candidatePrimes14 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes15 : List ℕ := [383, 389, 397, 401]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked15 :
    candidatePrimes15.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes15 (p : ℕ) (hprime : p.Prime) (hlo : 380 ≤ p) (hhi : p ≤ 404) :
    p ∈ candidatePrimes15 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes16 : List ℕ := [409, 419, 421]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked16 :
    candidatePrimes16.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes16 (p : ℕ) (hprime : p.Prime) (hlo : 405 ≤ p) (hhi : p ≤ 429) :
    p ∈ candidatePrimes16 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes17 : List ℕ := [431, 433, 439, 443, 449]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked17 :
    candidatePrimes17.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes17 (p : ℕ) (hprime : p.Prime) (hlo : 430 ≤ p) (hhi : p ≤ 454) :
    p ∈ candidatePrimes17 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes18 : List ℕ := [457, 461, 463, 467, 479]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked18 :
    candidatePrimes18.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes18 (p : ℕ) (hprime : p.Prime) (hlo : 455 ≤ p) (hhi : p ≤ 479) :
    p ∈ candidatePrimes18 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidatePrimes19 : List ℕ := [487, 491, 499]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked19 :
    candidatePrimes19.filter (fun p => decide (fastPointCount p = p)) = [] := by rfl

set_option maxHeartbeats 400000 in
private theorem primes19 (p : ℕ) (hprime : p.Prime) (hlo : 480 ≤ p) (hhi : p ≤ 500) :
    p ∈ candidatePrimes19 := by
  interval_cases p <;> first | exact of_decide_eq_true rfl | (exfalso; first | omega | norm_num at hprime)

private def candidates := candidatePrimes0 ++ (candidatePrimes1 ++ (candidatePrimes2 ++ (candidatePrimes3 ++ (candidatePrimes4 ++ (candidatePrimes5 ++ (candidatePrimes6 ++ (candidatePrimes7 ++ (candidatePrimes8 ++ (candidatePrimes9 ++ (candidatePrimes10 ++ (candidatePrimes11 ++ (candidatePrimes12 ++ (candidatePrimes13 ++ (candidatePrimes14 ++ (candidatePrimes15 ++ (candidatePrimes16 ++ (candidatePrimes17 ++ (candidatePrimes18 ++ (candidatePrimes19)))))))))))))))))))

private theorem in_primes (p : ℕ) (hprime : p.Prime) (hlo : 5 ≤ p) (hhi : p ≤ 500) :
    p ∈ candidates := by
  simp only [candidates, List.mem_append]
  by_cases h0 : p ≤ 29
  · exact Or.inl (primes0 p hprime (by omega) (by omega))
  right
  by_cases h1 : p ≤ 54
  · exact Or.inl (primes1 p hprime (by omega) (by omega))
  right
  by_cases h2 : p ≤ 79
  · exact Or.inl (primes2 p hprime (by omega) (by omega))
  right
  by_cases h3 : p ≤ 104
  · exact Or.inl (primes3 p hprime (by omega) (by omega))
  right
  by_cases h4 : p ≤ 129
  · exact Or.inl (primes4 p hprime (by omega) (by omega))
  right
  by_cases h5 : p ≤ 154
  · exact Or.inl (primes5 p hprime (by omega) (by omega))
  right
  by_cases h6 : p ≤ 179
  · exact Or.inl (primes6 p hprime (by omega) (by omega))
  right
  by_cases h7 : p ≤ 204
  · exact Or.inl (primes7 p hprime (by omega) (by omega))
  right
  by_cases h8 : p ≤ 229
  · exact Or.inl (primes8 p hprime (by omega) (by omega))
  right
  by_cases h9 : p ≤ 254
  · exact Or.inl (primes9 p hprime (by omega) (by omega))
  right
  by_cases h10 : p ≤ 279
  · exact Or.inl (primes10 p hprime (by omega) (by omega))
  right
  by_cases h11 : p ≤ 304
  · exact Or.inl (primes11 p hprime (by omega) (by omega))
  right
  by_cases h12 : p ≤ 329
  · exact Or.inl (primes12 p hprime (by omega) (by omega))
  right
  by_cases h13 : p ≤ 354
  · exact Or.inl (primes13 p hprime (by omega) (by omega))
  right
  by_cases h14 : p ≤ 379
  · exact Or.inl (primes14 p hprime (by omega) (by omega))
  right
  by_cases h15 : p ≤ 404
  · exact Or.inl (primes15 p hprime (by omega) (by omega))
  right
  by_cases h16 : p ≤ 429
  · exact Or.inl (primes16 p hprime (by omega) (by omega))
  right
  by_cases h17 : p ≤ 454
  · exact Or.inl (primes17 p hprime (by omega) (by omega))
  right
  by_cases h18 : p ≤ 479
  · exact Or.inl (primes18 p hprime (by omega) (by omega))
  right
  exact primes19 p hprime (by omega) (by omega)

private theorem test_candidates (p : ℕ) (hp : p ∈ candidates) (h : fastPointCount p = p) :
    p ∈ [59, 97, 109, 157, 227] := by
  have hm : p ∈ candidates.filter (fun q => decide (fastPointCount q = q)) :=
    List.mem_filter.mpr ⟨hp, by simp [h]⟩
  simpa only [candidates, List.filter_append, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, List.nil_append, List.cons_append] using hm

theorem target_bound : target_pred (1389629 / 1000000) := by
  unfold target_pred
  have hc : ((Finset.Icc 5 500).filter (fun p => Nat.Prime p ∧
      ((Finset.range p ×ˢ Finset.range p).filter
        (fun xy => (xy.2^2+xy.1)%p=(xy.1^3+1)%p)).card = p)).card ≤ 5 := by
    apply Finset.card_le_card (t := ({59,97,109,157,227} : Finset ℕ))
    intro p hp
    obtain ⟨hi, hprime, hcount⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    rw [point_count p hprime (by omega)] at hcount
    have hm := test_candidates p (in_primes p hprime hlo hhi) hcount
    simpa using hm
  have hlog : Real.log 500 < (31073041 : ℝ) / 5000000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (31073041 : ℝ) / 5000000) 24)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsqrt : (223606797 : ℝ) / 10000000 < Real.sqrt 500 := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  calc
    _ ≤ 5 * Real.log 500 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Real.log_nonneg (by norm_num))
    _ ≤ 5 * ((31073041 : ℝ)/5000000) := by linarith
    _ ≤ ((1389629 : ℝ)/1000000) * ((223606797 : ℝ)/10000000) := by norm_num
    _ ≤ _ := by linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
