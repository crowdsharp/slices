import BrunTitchmarsh.Squarefree210

/-! Linear prefix certificates for squarefree coprime counts. The executable
predicate uses the fixed certified divisor cap 150 below 22500 and a square-root cap otherwise. -/
namespace BrunTitchmarsh
open Finset

/-- A compact Boolean loop avoids constructing a bounded universal quantifier
inside each numerical certificate. -/
def squarefreeDivisorLoop (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (¬(k+2)*(k+2) ∣ n) && squarefreeDivisorLoop n k

theorem squarefreeDivisorLoop_iff (n k : ℕ) :
    squarefreeDivisorLoop n k = true ↔
      ∀ d : ℕ, 2 ≤ d → d ≤ k+1 → ¬d*d ∣ n := by
  induction k with
  | zero => simp only [squarefreeDivisorLoop, true_iff]; intro d hd hle; omega
  | succ k ih =>
    rw [squarefreeDivisorLoop, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hnew,hold⟩ d hd hle
      by_cases he : d = k+2
      · simpa only [he] using hnew
      · exact hold d hd (by omega)
    · intro h
      exact ⟨h (k+2) (by omega) (by omega), fun d hd hle => h d hd (by omega)⟩

def squarefreeSqrtTest (n : ℕ) : Prop :=
  n ≠ 0 ∧ squarefreeDivisorLoop n (if n ≤ 22500 then 149 else n.sqrt-1) = true
instance (n : ℕ) : Decidable (squarefreeSqrtTest n) := by
  unfold squarefreeSqrtTest
  infer_instance

theorem squarefreeSqrtTest_iff (n : ℕ) : squarefreeSqrtTest n ↔ Squarefree n := by
  constructor
  · intro h d hd
    have hdle : d*d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) hd
    have hdroot : d ≤ n.sqrt := Nat.le_sqrt.mpr hdle
    by_cases hd1 : d = 1
    · simp [hd1]
    have hd0 : d ≠ 0 := by
      intro hz
      subst d
      exact h.1 (by simpa using hd)
    have hdlim : d ≤ (if n ≤ 22500 then 149 else n.sqrt-1)+1 := by
      by_cases hn : n ≤ 22500
      · rw [if_pos hn]
        by_contra hgt
        have h151 : 151 ≤ d := by omega
        have hsq := Nat.mul_self_le_mul_self h151
        omega
      · rw [if_neg hn]
        omega
    exact False.elim ((squarefreeDivisorLoop_iff n _).mp h.2 d
      (by omega) hdlim hd)
  · intro h
    refine ⟨h.ne_zero, (squarefreeDivisorLoop_iff n _).mpr ?_⟩
    intro d hd _ hdiv
    have hunit := Nat.isUnit_iff.mp (h d hdiv)
    omega

def squarefreeUnit (M n : ℕ) : ℕ :=
  if n.Coprime M ∧ squarefreeSqrtTest n then 1 else 0

theorem sieveSupport_card_succ (M n : ℕ) :
    (sieveSupport M (n+1)).card = (sieveSupport M n).card + squarefreeUnit M (n+1) := by
  classical
  have hnot : n+1 ∉ (range (n+1)).filter (fun k => Squarefree k ∧ k.Coprime M) := by simp
  simp only [sieveSupport, range_succ (n := n+1), filter_insert, squarefreeUnit, squarefreeSqrtTest_iff]
  by_cases h : Squarefree (n+1) ∧ (n+1).Coprime M
  · rw [if_pos h, if_pos ⟨h.2,h.1⟩, card_insert_of_not_mem hnot]
  · have h' : ¬((n+1).Coprime M ∧ Squarefree (n+1)) := by tauto
    simp only [if_neg h, if_neg h', Nat.add_zero]

def squarefreeJumpCell (S l u n c : ℕ) : Prop :=
  ((S : ℤ)*c-l*n)^2 ≤ ((S : ℤ)-l)^2*n ∧
  ((S : ℤ)*c-l*(n+1))^2 ≤ ((S : ℤ)-l)^2*(n+1) ∧
  ((S : ℤ)*c-u*n)^2 ≤ ((S : ℤ)-u)^2*n ∧
  ((S : ℤ)*c-u*(n+1))^2 ≤ ((S : ℤ)-u)^2*(n+1)
instance (S l u n c : ℕ) : Decidable (squarefreeJumpCell S l u n c) := by
  unfold squarefreeJumpCell
  infer_instance

def squarefreeJumpScan (M S l u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, c => decide (squarefreeJumpCell S l u n c) &&
      squarefreeJumpScan M S l u k (n+1) (c+squarefreeUnit M (n+1))

theorem squarefreeJumpScan_sound {M S l u k n c : ℕ}
    (hc : (sieveSupport M n).card = c)
    (hs : squarefreeJumpScan M S l u k n c = true) :
    ∀ i < k, squarefreeJumpCell S l u (n+i) (sieveSupport M (n+i)).card := by
  induction k generalizing n c with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [squarefreeJumpScan, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero, hc] using hs.1
    | succ i =>
      have hc' : (sieveSupport M (n+1)).card = c+squarefreeUnit M (n+1) := by
        rw [sieveSupport_card_succ, hc]
      have h := ih hc' hs.2 i (by omega)
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 i] using h

/-- Advance an exact prefix count without retaining the intermediate proof state. -/
def squarefreePrefixAdvance (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | k+1, n, c => squarefreePrefixAdvance M k (n+1) (c+squarefreeUnit M (n+1))

theorem squarefreeJumpScan_append (M S l u k j n c : ℕ) :
    squarefreeJumpScan M S l u (k+j) n c =
      (squarefreeJumpScan M S l u k n c &&
       squarefreeJumpScan M S l u j (n+k) (squarefreePrefixAdvance M k n c)) := by
  induction k generalizing n c with
  | zero => simp [squarefreeJumpScan,squarefreePrefixAdvance]
  | succ k ih =>
    rw [Nat.succ_add, squarefreeJumpScan, squarefreeJumpScan, squarefreePrefixAdvance, ih]
    simp only [Bool.and_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Assemble separately checked blocks without repeating their reductions. -/
theorem squarefreeJumpScan_append_true {M S l u k j n c c' : ℕ}
    (hfirst : squarefreeJumpScan M S l u k n c = true)
    (hcount : squarefreePrefixAdvance M k n c = c')
    (hrest : squarefreeJumpScan M S l u j (n+k) c' = true) :
    squarefreeJumpScan M S l u (k+j) n c = true := by
  rw [squarefreeJumpScan_append,hfirst,hcount,hrest]
  rfl

/-- Literal successive states keep the kernel certificate linear in its input size. -/
def squarefreeStateScan (M S l u : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | n, c, (n',c')::xs =>
      decide (n' = n+1 ∧ c' = c+squarefreeUnit M n' ∧ squarefreeJumpCell S l u n c) &&
        squarefreeStateScan M S l u n' c' xs

theorem squarefreeStateScan_sound {M S l u n c : ℕ} {xs : List (ℕ × ℕ)}
    (h : squarefreeStateScan M S l u n c xs = true) :
    squarefreeJumpScan M S l u xs.length n c = true ∧
    squarefreePrefixAdvance M xs.length n c = (xs.getLastD (n,c)).2 := by
  induction xs generalizing n c with
  | nil => simp [squarefreeJumpScan, squarefreePrefixAdvance, List.getLastD]
  | cons p xs ih =>
    rcases p with ⟨n',c'⟩
    simp only [squarefreeStateScan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn,hc,hcell⟩ := h.1
    have hh := ih h.2
    constructor
    · simp only [List.length_cons, squarefreeJumpScan, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hcell, ?_⟩
      rw [← hn, ← hc]
      exact hh.1
    · simp only [List.length_cons, squarefreePrefixAdvance]
      rw [← hn, ← hc, hh.2]
      cases xs <;> rfl

/-- Explicit length and final-count equalities prevent definitional reduction
of the original accumulating scan while checking a block theorem's type. -/
theorem squarefreeStateScan_certificate {M S l u n c k c' : ℕ}
    (xs : List (ℕ × ℕ)) (hlen : xs.length = k)
    (hlast : (xs.getLastD (n,c)).2 = c')
    (h : squarefreeStateScan M S l u n c xs = true) :
    squarefreeJumpScan M S l u k n c = true ∧
    squarefreePrefixAdvance M k n c = c' := by
  have hs := squarefreeStateScan_sound h
  rw [hlen, hlast] at hs
  exact hs

/-- Four exact integer inequalities at rational density endpoints imply the
corresponding squared endpoint inequalities at the actual density. -/
theorem squarefreeJumpCell_bounds {M S l u n : ℕ} (hS : 0 < S)
    (hn : 1 ≤ n) (hlu : l < u) {A : ℝ}
    (hl : (l : ℝ)/S ≤ A) (hu : A ≤ (u : ℝ)/S)
    (hc : squarefreeJumpCell S l u n (sieveSupport M n).card) :
    (((sieveSupport M n).card : ℝ)-A*n)^2 ≤ (1-A)^2*n ∧
    (((sieveSupport M n).card : ℝ)-A*(n+1))^2 ≤ (1-A)^2*(n+1) := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hlohi : (l : ℝ)/S < (u : ℝ)/S := (div_lt_div_iff_of_pos_right hS0).mpr (by exact_mod_cast hlu)
  have h1 : ((S : ℝ)*(sieveSupport M n).card-l*n)^2 ≤ ((S : ℝ)-l)^2*n := by exact_mod_cast hc.1
  have h2 : ((S : ℝ)*(sieveSupport M n).card-l*(n+1))^2 ≤ ((S : ℝ)-l)^2*(n+1) := by exact_mod_cast hc.2.1
  have h3 : ((S : ℝ)*(sieveSupport M n).card-u*n)^2 ≤ ((S : ℝ)-u)^2*n := by exact_mod_cast hc.2.2.1
  have h4 : ((S : ℝ)*(sieveSupport M n).card-u*(n+1))^2 ≤ ((S : ℝ)-u)^2*(n+1) := by exact_mod_cast hc.2.2.2
  have hdivide (c x v : ℝ) (h : ((S : ℝ)*c-v*x)^2 ≤ ((S : ℝ)-v)^2*x) :
      (c-(v/S)*x)^2 ≤ (1-v/S)^2*x := by
    apply (mul_le_mul_right (sq_pos_of_pos hS0)).mp
    convert h using 1 <;> field_simp <;> ring
  constructor
  · exact squared_error_coefficient_interpolation (by exact_mod_cast hn) hl hu hlohi
      (hdivide _ _ _ h1) (hdivide _ _ _ h3)
  · exact squared_error_coefficient_interpolation (by exact_mod_cast (show 1 ≤ n+1 by omega)) hl hu hlohi
      (hdivide _ _ _ h2) (hdivide _ _ _ h4)

end BrunTitchmarsh
