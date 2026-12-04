import Pass69Arithmetic

namespace TwinBrunSieve.Certificate69
open scoped BigOperators

/-- For n ≤ 2002, one of the divisors 2 through 44 detects every composite n ≥ 2. -/
def primeFlag (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 43).all (fun k => decide (k+2 = n ∨ n % (k+2) ≠ 0))

theorem primeFlag_iff {n : ℕ} (hn : n ≤ 2002) : primeFlag n = true ↔ n.Prime := by
  simp only [primeFlag, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hn2,h⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hn2,?_⟩
    intro d hd hds hdiv
    have hs : n.sqrt < 45 := Nat.sqrt_lt.mpr (by omega)
    have hdn := Nat.lt_of_le_of_lt hds (Nat.sqrt_lt_self hn2)
    obtain he | he := h (d-2) (by omega)
    · omega
    · rw [Nat.sub_add_cancel hd, Nat.mod_eq_zero_of_dvd hdiv] at he
      contradiction
  · intro hp
    refine ⟨hp.two_le, fun k _ => ?_⟩
    by_cases he : k+2 = n
    · exact Or.inl he
    · refine Or.inr fun hz => ?_
      obtain h | h := hp.eq_one_or_self_of_dvd (k+2) (Nat.dvd_of_mod_eq_zero hz)
      · omega
      · exact he h

/-- Trial factors provide witnesses. The later finite checks validate each product and the
primality of each factor, so correctness is independent of the choice of search depth. -/
def trialFactors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, n =>
    if n ≤ 1 then [] else
      let d := (((List.range 43).find? (fun k => n % (k+2) == 0)).map (·+2)).getD n
      d :: trialFactors fuel (n/d)

def validFactors (q : ℕ) : Bool :=
  let fs := trialFactors 12 q
  decide (fs.prod = q) && fs.all fun p => decide (p ≤ 2002) && primeFlag p

def trialWeight (q : ℕ) : ℚ :=
  let fs := trialFactors 12 q
  if q.Coprime 6 ∧ fs.Nodup then ∏ p ∈ fs.toFinset, (2/((p : ℚ)-2)) else 0

def trialCredit (q : ℕ) : ℕ := ⌊10000000 * trialWeight q / normalizedCost q⌋₊
def trialTwin (q : ℕ) : ℕ := if primeFlag q && primeFlag (q+2) then 1 else 0

theorem trialCredit_eq {q : ℕ} (hq : q ≠ 0) (hv : validFactors q = true) :
    trialCredit q = credit q := by
  simp only [validFactors, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  have hf := Certificate52.fiveRoughSieve_of_factor_list hq hv.1
    (fun p hp => (primeFlag_iff (hv.2 p hp).1).mp (hv.2 p hp).2)
  have h : trialWeight q = weight q := by
    rw [weight_eq hq, hf]
    simp only [trialWeight, and_comm]
  simp only [trialCredit, credit, h]

theorem trialTwin_eq {q : ℕ} (hq : q ≤ 2000) : trialTwin q = twinIndicator q := by
  simp only [trialTwin, twinIndicator, Bool.and_eq_true, primeFlag_iff (by omega : q ≤ 2002),
    primeFlag_iff (by omega : q+2 ≤ 2002)]

/-- A row whose factor witnesses fail validation contributes zero. -/
def checkedCredit (q : ℕ) : ℕ := if validFactors q then trialCredit q else 0

theorem checkedCredit_le {q : ℕ} (hq : q ≠ 0) : checkedCredit q ≤ credit q := by
  unfold checkedCredit
  split
  · rename_i hv
    exact (trialCredit_eq hq hv).le
  · exact Nat.zero_le _

theorem blockSum_add (f : ℕ → ℕ) (lo a b : ℕ) :
    blockSum f lo (a+b) = blockSum f lo a + blockSum f (lo+a) b := by
  induction b with
  | zero => simp [blockSum]
  | succ b ih =>
    change blockSum f lo (a+b) + f (lo+(a+b)) =
      blockSum f lo a + (blockSum f (lo+a) b + f ((lo+a)+b))
    rw [ih, Nat.add_assoc, Nat.add_assoc lo]

end TwinBrunSieve.Certificate69
