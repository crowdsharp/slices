import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `M`, there exists `t ≥ M` appearing at least `K`
    distinct times as `Nat.choose n k` (Singmaster's 1975 Fibonacci identity gives `K = 6`!). -/
def B23SingmasterLindFibonacciInf6Bound (K : ℝ) : Prop :=
  ∀ M : ℕ, ∃ (t : ℕ) (S : Finset (ℕ × ℕ)), M ≤ t ∧
    (∀ p ∈ S, Nat.choose p.1 p.2 = t) ∧ K ≤ (S.card : ℝ)

end SharpBounds

namespace SharpBounds

/- The neighboring-row equalities of Lind and Singmaster.
   The affine recurrence below preserves a(a+1) = (a+b)b.
   Reference: https://www.fq.math.ca/Scanned/13-4/singmaster.pdf -/
private theorem unbounded_pairs (M : ℕ) :
    ∃ a b : ℕ, M+9 ≤ a ∧ 6 ≤ b ∧ b+3 ≤ a ∧ a*(a+1)=(a+b)*b := by
  induction M with
  | zero => exact ⟨9,6,by decide,by decide,by decide,by decide⟩
  | succ M ih =>
    obtain ⟨a,b,ha,hb,hab,he⟩ := ih
    let A := 5*a+3*b+1
    let B := 3*a+2*b+1
    refine ⟨A,B,by dsimp [A]; omega,by dsimp [B]; omega,by dsimp [A,B]; omega,?_⟩
    have h : A*(A+1)+(a+b)*b = (A+B)*B+a*(a+1) := by dsimp [A,B]; ring
    rw [he] at h
    exact Nat.add_right_cancel h

private theorem neighboring {n a b : ℕ} (hn : n+1=a+b) (ha : 0<a) (hb : 0<b)
    (he : a*(a+1)=(a+b)*b) : Nat.choose n b = Nat.choose (n+1) (b-1) := by
  have hb' : b-1+1=b := by omega
  have h₁ := Nat.choose_succ_right_eq n (b-1)
  rw [hb', show n-(b-1)=a by omega] at h₁
  have h₂ := Nat.choose_mul_succ_eq n (b-1)
  rw [show n+1-(b-1)=a+1 by omega] at h₂
  have he' : b*(n+1)=a*(a+1) := by rw [hn,mul_comm b,he]
  apply Nat.eq_of_mul_eq_mul_right (show 0<a*(a+1) by positivity)
  calc
    _ = (Nat.choose n b*b)*(n+1) := by rw [← he', mul_assoc]
    _ = (Nat.choose n (b-1)*(n+1))*a := by rw [h₁]; ac_rfl
    _ = _ := by rw [h₂]; ac_rfl

private theorem lower_column {n b : ℕ} (hb : 2 ≤ b) (hn : 2*b ≤ n) :
    Nat.choose n 2 ≤ Nat.choose n b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : b+1=2
    · simpa [h]
    · exact (ih (by omega) (by omega)).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem target_bound : B23SingmasterLindFibonacciInf6Bound (6 : ℝ) := by
  intro M
  obtain ⟨a,b,ha,hb,hab,he⟩ := unbounded_pairs M
  let n := a+b-1
  have hn : n+1=a+b := by dsimp [n]; omega
  let t := Nat.choose n b
  have hchoose : Nat.choose (n+1) (b-1) = t := (neighboring hn (by omega) (by omega) he).symm
  have hsize : n+2 ≤ t := by
    have h := lower_column (show 2 ≤ b by omega) (show 2*b ≤ n by omega)
    have ht : n+2 ≤ Nat.choose n 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0<2)]
      have hm := Nat.mul_le_mul_left n (show 4 ≤ n-1 by omega)
      omega
    exact ht.trans h
  let S : Finset (ℕ × ℕ) :=
    {(n,b), (n,n-b), (n+1,b-1), (n+1,n+1-(b-1)), (t,1), (t,t-1)}
  have hcard : S.card = 6 := by
    have hn₀ : n ≠ n+1 := by omega
    have hn₁ : n ≠ t := by omega
    have hn₂ : n+1 ≠ t := by omega
    have hk₀ : b ≠ n-b := by omega
    have hk₁ : b-1 ≠ n+1-(b-1) := by omega
    have hk₂ : 1 ≠ t-1 := by omega
    simp [S, Finset.card_insert_of_notMem, Finset.card_pair, Prod.mk.injEq,
      hn₀, hn₁, hn₂, hk₀, hk₁, hk₂]
  refine ⟨t, S, by omega, ?_, by rw [hcard]; norm_num⟩
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact Nat.choose_symm (by omega)
  · exact hchoose
  · exact (Nat.choose_symm (by omega)).trans hchoose
  · exact Nat.choose_one_right t
  · exact (Nat.choose_symm (by omega)).trans (Nat.choose_one_right t)

end SharpBounds

#print axioms SharpBounds.target_bound
