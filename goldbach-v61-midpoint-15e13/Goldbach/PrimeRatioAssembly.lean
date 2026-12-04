import Goldbach.PrimeRatioData

/-! Assemble the certified ratios in source order and replace the original
ratio calls in the coefficient loop without changing its integer output. -/
namespace Goldbach
namespace RankinSeries
namespace CoefficientData
open FixedPoint Logarithm PrimeTable Evaluation

def ratioPrefix : ℕ → List (ℕ × Interval)
  | 0 => []
  | n+1 => ratioPrefix n ++ ratioBlock n

theorem ratioPrefix_eq {n : ℕ} (hn : n ≤ 200) :
    ratioPrefix n = (blockPrefix sourceBlock n).map (fun p => (p,ratioKernel p)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ratioPrefix,blockPrefix,List.map_append,ih (by omega),ratio_block_certificate n (by omega)]

def ratioRows : List (ℕ × Interval) := ratioPrefix 200

theorem ratioRows_eq : ratioRows = sourcePrimes.map (fun p => (p,primeRatio p)) := by
  rw [ratioRows,ratioPrefix_eq (by omega)]
  change sourcePrimes.map _ = sourcePrimes.map _
  apply List.map_congr_left
  intro p hp
  rw [ratioKernel_eq (mem_sourcePrimes.mp hp).2.1 (mem_sourcePrimes.mp hp).1.le]

theorem ratioRows_keys : ratioRows.map Prod.fst = sourcePrimes := by
  simp [ratioRows_eq,List.map_map,Function.comp_def]

theorem ratioRows_sound {p : ℕ} {I : Interval} (h : (p,I) ∈ ratioRows) :
    Contains (10^15) I (Cutoff.ratio 20000 p) := by
  rw [ratioRows_eq] at h
  obtain ⟨q,hq,he⟩ := List.mem_map.mp h
  have hp : q = p := congrArg Prod.fst he
  subst q
  have hI : primeRatio p = I := congrArg Prod.snd he
  rw [← hI]
  exact primeRatio_sound (mem_sourcePrimes.mp hq).2.2.pos

def rowCoefficient (L : List (ℕ × Interval)) (k : ℕ) : Interval :=
  sub (sumList L (fun t =>
    divCode (10^15) (mulCode (10^15) (exact (10^15) 2) (power (10^15) t.2 k))
      (exact (10^15) t.1)))
    (divCode (10^15) (exact (10^15) 2) (exact (10^15) k))

theorem rowCoefficient_map_eq (L : List ℕ) (Y : ℕ → Interval) (k : ℕ) :
    rowCoefficient (L.map (fun p => (p,Y p))) k = cachedCoefficient (10^15) L Y k := by
  simp only [rowCoefficient,cachedCoefficient,cachedPowers_eq,sumList_map]

theorem rowCoefficient_eq (k : ℕ) : rowCoefficient ratioRows k = tableCoefficient k := by
  rw [ratioRows_eq,rowCoefficient_map_eq]
  rfl

theorem sumList_append {ι : Type*} (L M : List ι) (f : ι → Interval) :
    sumList (L++M) f = add (sumList L f) (sumList M f) := by
  simp only [sumList_endpoints,List.map_append,List.sum_append,add]

def rowTerm (k : ℕ) (t : ℕ × Interval) : Interval :=
  divCode (10^15) (mulCode (10^15) (exact (10^15) 2) (power (10^15) t.2 k))
    (exact (10^15) t.1)

def blockMassPrefix (k : ℕ) : ℕ → Interval
  | 0 => point 0
  | n+1 => add (blockMassPrefix k n) (sumList (ratioBlock n) (rowTerm k))

theorem blockMassPrefix_eq (k n : ℕ) :
    blockMassPrefix k n = sumList (ratioPrefix n) (rowTerm k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [blockMassPrefix,ratioPrefix,sumList_append,ih]

def blockCoefficient (k : ℕ) : Interval :=
  sub (blockMassPrefix k 200) (divCode (10^15) (exact (10^15) 2) (exact (10^15) k))

theorem blockCoefficient_eq (k : ℕ) : blockCoefficient k = rowCoefficient ratioRows k := by
  rw [blockCoefficient,blockMassPrefix_eq]
  rfl

def lowerPower (a : ℤ) : ℕ → ℤ
  | 0 => 10^15
  | n+1 => lowerPower a n*a/(10^15)

def upperPower (a : ℤ) : ℕ → ℤ
  | 0 => 10^15
  | n+1 => ceilDiv (upperPower a n*a) (10^15)

theorem lowerPower_nonneg {a : ℤ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ lowerPower a n := by
  induction n with
  | zero => norm_num [lowerPower]
  | succ n ih => exact Int.ediv_nonneg (mul_nonneg ih ha) (by norm_num)

theorem power_endpoints {I : Interval} (hI : 0 ≤ I.lo) (k : ℕ) :
    power (10^15) I k = ⟨lowerPower I.lo k,upperPower I.hi k⟩ := by
  induction k with
  | zero => simp [power,lowerPower,upperPower,exact]
  | succ k ih => simp only [power,ih,mulCode,lowerPower,upperPower,
      lowerPower_nonneg hI,hI,and_self,if_true]

def fastRowTerm (k : ℕ) (t : ℕ × Interval) : Interval :=
  divCode (10^15) (mulCode (10^15) (exact (10^15) 2)
    ⟨lowerPower t.2.lo k,upperPower t.2.hi k⟩) (exact (10^15) t.1)

theorem fastRowTerm_eq {t : ℕ × Interval} (ht : 0 ≤ t.2.lo) (k : ℕ) :
    fastRowTerm k t = rowTerm k t := by
  simp only [fastRowTerm,rowTerm,power_endpoints ht]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem ratioBlocks_nonneg_certificate : ∀ b : Fin 200,
    (ratioBlock b.val).all (fun t => decide (0 ≤ t.2.lo)) = true := by decide

theorem ratioBlock_nonneg {b : ℕ} (hb : b < 200) {t : ℕ × Interval}
    (ht : t ∈ ratioBlock b) : 0 ≤ t.2.lo := by
  have h := List.all_eq_true.mp (ratioBlocks_nonneg_certificate ⟨b,hb⟩) t ht
  exact of_decide_eq_true h

def fastBlockMassPrefix (k : ℕ) : ℕ → Interval
  | 0 => point 0
  | n+1 => add (fastBlockMassPrefix k n) (sumList (ratioBlock n) (fastRowTerm k))

theorem fastBlockMassPrefix_eq (k : ℕ) {n : ℕ} (hn : n ≤ 200) :
    fastBlockMassPrefix k n = blockMassPrefix k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fastBlockMassPrefix,blockMassPrefix,ih (by omega)]
    congr 1
    apply sumList_congr
    intro t ht
    exact fastRowTerm_eq (ratioBlock_nonneg (by omega) ht) k

def fastCoefficient (k : ℕ) : Interval :=
  sub (fastBlockMassPrefix k 200) (divCode (10^15) (exact (10^15) 2) (exact (10^15) k))

theorem fastCoefficient_eq (k : ℕ) : fastCoefficient k = rowCoefficient ratioRows k := by
  rw [fastCoefficient,fastBlockMassPrefix_eq k (by omega)]
  exact blockCoefficient_eq k

end CoefficientData
end RankinSeries
end Goldbach
