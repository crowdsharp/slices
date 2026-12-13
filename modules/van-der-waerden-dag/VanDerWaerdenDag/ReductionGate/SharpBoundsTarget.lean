import VanDerWaerdenDag.Specs
import Mathlib.Algebra.BigOperators.Fin

open VanDerWaerdenDag.Specs

namespace VanDerWaerdenDag.ReductionGate

private theorem eval_one (c : (Fin 1 → ℕ) → ℝ) :
    evalHomogR 1 c (fun _ => 1) = c (fun _ => 1) := by
  classical
  have hslice : monomialSlice 1 1 = {fun _ => 1} := by
    ext α
    simp only [monomialSlice, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Fin.sum_univ_one, Finset.mem_singleton]
    constructor
    · intro ⟨_, h⟩
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa only [hi] using h
    · rintro rfl
      exact ⟨fun _ => show (1 : ℕ) < 1 + 1 from Nat.lt_succ_self 1, rfl⟩
  simp [evalHomogR, hslice]

theorem reduction_gate_ok : ReductionGateSpec := by
  classical
  intro hInit hStep hTel
  let factor (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (k + 1)
  have hcoef (n : ℕ) (hn : 1 ≤ n) (C : ℝ) (c : (Fin n → ℕ) → ℝ)
      (hC : 0 < C) (hStable : IsHStableHomog n c)
      (hBound : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
        C * (∏ i, x i) ≤ evalHomogR n c x) :
      C * (∏ k ∈ Finset.range (n - 1), factor k) ≤ c (fun _ => 1) := by
    induction n generalizing C with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst m
        have h := hBound (fun _ => 1) (fun _ => zero_lt_one)
        simpa [eval_one] using h
      · have hmpos : 1 ≤ m := by omega
        let scale : ℝ := (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m)
        have hscale : 0 < scale :=
          pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (Nat.cast_pos.mpr (Nat.succ_pos m))) m
        obtain ⟨hst, hb⟩ := hStep m C c hmpos hC hStable hBound
        have h := ih hmpos (C * scale) (derivAtZeroSlice m c) (mul_pos hC hscale) hst hb
        have hArg : (fun i : Fin (m + 1) => if h : i.val < m then (1 : ℕ) else 1) =
            (fun _ => 1) := by funext i; simp
        have hCoeff : derivAtZeroSlice m c (fun _ => 1) = c (fun _ => 1) := by
          unfold derivAtZeroSlice
          rw [hArg]
        have hRange : m + 1 - 1 = (m - 1) + 1 := by omega
        have hFactor : factor (m - 1) = scale := by
          have hIndex : m - 1 + 1 = m := by omega
          have hIndex' : m - 1 + 2 = m + 1 := by omega
          simp only [factor, hIndex, hIndex', scale]
        rw [hCoeff, mul_right_comm] at h
        change C * (∏ k ∈ Finset.range (m + 1 - 1), factor k) ≤ c (fun _ => 1)
        rw [hRange, Finset.prod_range_succ, hFactor, ← mul_assoc]
        exact h
  intro n M hn hnonneg hRow hCol
  obtain ⟨c, hStable, hBound, hc⟩ := hInit n M hn ⟨hnonneg, hRow, hCol⟩
  have h := hcoef n hn 1 c zero_lt_one hStable (by simpa using hBound)
  rw [one_mul, hc] at h
  exact (hTel n hn).ge.trans h

#print axioms reduction_gate_ok

end VanDerWaerdenDag.ReductionGate
