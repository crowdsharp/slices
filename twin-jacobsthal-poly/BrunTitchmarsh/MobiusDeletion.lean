import BrunTitchmarsh.WheelSieve
import BrunTitchmarsh.PrimeCounting

/-! The revised manuscript's real-interval prime-deletion identity.
No Q7 or Q10 discrepancy table is assumed. A Q6 base certificate is still needed
to instantiate the new transition route numerically.
-/
namespace BrunTitchmarsh
open Finset

theorem wheelInterval_delete_prime {Q p : ℕ} (hp : p.Prime)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    wheelInterval (Q * p) α β = (wheelInterval Q α β).filter (fun n => ¬p ∣ n) := by
  ext n
  rw [mem_filter, mem_wheelInterval hα hβ, mem_wheelInterval hα hβ]
  have hcp : n.Coprime p ↔ ¬p ∣ n := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  simp only [Nat.coprime_mul_iff_right, hcp]
  tauto

theorem realCount_delete_prime {Q p : ℕ} (hp : p.Prime) (hcop : ¬p ∣ Q)
    {X : ℝ} (hX : 0 ≤ X) :
    realCount (Q * p) X = realCount Q X - realCount Q (X / p) := by
  have hc := filter_card_add_filter_neg_card_eq_card
    (s := wheelInterval Q 0 X) (fun n => p ∣ n)
  rw [← wheelInterval_delete_prime hp (by norm_num) hX] at hc
  have hc' : (multipleCount (wheelInterval Q 0 X) p : ℝ) +
      ((wheelInterval (Q * p) 0 X).card : ℝ) = ((wheelInterval Q 0 X).card : ℝ) := by
    exact_mod_cast hc
  rw [wheel_multipleCount_eq hp.pos (hp.coprime_iff_not_dvd.mpr hcop)
    (by norm_num) hX hX, wheelInterval_card hX, wheelInterval_card hX] at hc'
  simp only [zero_div, realCount, Nat.floor_zero, prefix_zero, Int.cast_zero, sub_zero] at hc'
  unfold realCount
  linarith

theorem density_delete_prime {Q p : ℕ} (hQ : 0 < Q) (hp : p.Prime) (hcop : ¬p ∣ Q) :
    density (Q * p) = density Q * (1 - 1 / (p : ℝ)) := by
  have hc : Q.Coprime p := (hp.coprime_iff_not_dvd.mpr hcop).symm
  simp only [density_eq_totient, Nat.totient_mul hc, Nat.totient_prime hp,
    Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hq : (Q : ℝ) ≠ 0 := by positivity
  have hpp : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp

theorem intervalError_delete_prime {Q p : ℕ} (hQ : 0 < Q) (hp : p.Prime) (hcop : ¬p ∣ Q)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    intervalError (Q * p) α β = intervalError Q α β - intervalError Q (α / p) (β / p) := by
  simp only [intervalError, realCount_delete_prime hp hcop hα,
    realCount_delete_prime hp hcop hβ, density_delete_prime hQ hp hcop]
  ring

def WheelErrorBound (Q : ℕ) (B : ℝ) : Prop :=
  ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → |intervalError Q α β| < B

theorem WheelErrorBound.delete_prime {Q p : ℕ} {B : ℝ}
    (hB : WheelErrorBound Q B) (hQ : 0 < Q) (hp : p.Prime) (hcop : ¬p ∣ Q) :
    WheelErrorBound (Q * p) (2 * B) := by
  intro α β hα hβ
  rw [intervalError_delete_prime hQ hp hcop hα hβ]
  calc
    _ ≤ |intervalError Q α β| + |intervalError Q (α / p) (β / p)| := abs_sub _ _
    _ < B + B := add_lt_add (hB α β hα hβ)
      (hB _ _ (div_nonneg hα (Nat.cast_nonneg p)) (div_nonneg hβ (Nat.cast_nonneg p)))
    _ = 2 * B := by ring

def PrimeDeletionChain : ℕ → List ℕ → Prop
  | _, [] => True
  | Q, p :: ps => p.Prime ∧ ¬p ∣ Q ∧ PrimeDeletionChain (Q * p) ps

theorem iterated_deletion_bound {Q : ℕ} {ps : List ℕ} {B : ℝ}
    (hQ : 0 < Q) (hchain : PrimeDeletionChain Q ps) (hB : WheelErrorBound Q B) :
    WheelErrorBound (Q * ps.prod) ((2 : ℝ) ^ ps.length * B) := by
  induction ps generalizing Q B with
  | nil => simpa using hB
  | cons p ps ih =>
    obtain ⟨hp, hcop, htail⟩ := hchain
    have h := ih (Nat.mul_pos hQ hp.pos) htail (hB.delete_prime hQ hp hcop)
    simpa only [List.prod_cons, List.length_cons, Nat.mul_assoc, pow_succ, mul_assoc] using h

theorem iterated_deletion_density {Q : ℕ} {ps : List ℕ}
    (hQ : 0 < Q) (hchain : PrimeDeletionChain Q ps) :
    density (Q * ps.prod) = density Q * (ps.map (fun p : ℕ => 1 - 1 / (p : ℝ))).prod := by
  induction ps generalizing Q with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hcop, htail⟩ := hchain
    rw [List.prod_cons, ← Nat.mul_assoc, ih (Nat.mul_pos hQ hp.pos) htail,
      density_delete_prime hQ hp hcop]
    simp only [List.map_cons, List.prod_cons, mul_assoc]

theorem transition_prime_chain : PrimeDeletionChain 30030 [17, 19, 23, 29, 31, 37] := by
  norm_num [PrimeDeletionChain]
  decide

/-- A strict wheel-error bound gives the linear prime-counting lines used by the transition audit. -/
theorem primeInterval_lt_density_add {Q r : ℕ} {B x y : ℝ}
    (hB : WheelErrorBound Q B) (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r)
    (hx : (r : ℝ) ≤ x) (hy : 0 ≤ y) :
    ((primeInterval x y).card : ℝ) < density Q * y + B := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg r).trans hx
  have hxy : x ≤ x + y := by linarith
  have hs : primeInterval x y ⊆ wheelInterval Q x (x + y) := by
    intro p hp
    obtain ⟨hprime, hl, hu⟩ := mem_primeInterval.mp hp
    have hpr : r < p := by exact_mod_cast lt_of_le_of_lt hx hl
    rw [mem_wheelInterval hx0 (hx0.trans hxy)]
    exact ⟨hl, hu, prime_coprime_of_factors_le hprime hfactors hpr⟩
  have hc : ((primeInterval x y).card : ℝ) ≤ ((wheelInterval Q x (x + y)).card : ℝ) := by
    exact_mod_cast card_le_card hs
  rw [wheelInterval_card hxy] at hc
  have hb := (lt_of_le_of_lt (le_abs_self _) (hB x (x + y) hx0 (hx0.trans hxy)))
  simp only [intervalError, add_sub_cancel_left] at hb
  linarith

end BrunTitchmarsh
