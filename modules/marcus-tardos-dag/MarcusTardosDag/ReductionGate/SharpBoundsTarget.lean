import MarcusTardosDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open MarcusTardosDag.Specs

namespace MarcusTardosDag.ReductionGate

theorem reduction_gate_ok : ReductionGateSpec := by
  classical
  intro hContract hWideTall hNarrow k hk π
  by_cases hk1 : k = 1
  · subst k
    intro n A hav
    have hzero (p : Fin n × Fin n) : A p.1 p.2 ≠ true := by
      intro hp
      apply hav
      exact ⟨fun _ => p.1, fun _ => p.2,
        fun i j hij => (hij.ne (Subsingleton.elim i j)).elim,
        fun i j hij => (hij.ne (Subsingleton.elim i j)).elim, fun _ => hp⟩
    simp [hzero]
  have hk2 : 2 ≤ k := by omega
  let b := k ^ 2
  let B := Nat.choose b k
  let C := 2 * b ^ 2 * B
  have hkb : k ≤ b := by
    dsimp [b]
    rw [pow_two]
    simpa using Nat.mul_le_mul_left k hk
  have hb2 : 2 ≤ b := hk2.trans hkb
  have hb : 0 < b := by omega
  have hB : 1 ≤ B := Nat.choose_pos hkb
  have hC : b * b ≤ C := by
    dsimp [C]
    rw [pow_two]
    calc
      b * b = (b * b) * 1 := by simp
      _ ≤ (b * b) * (2 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hcoef : ∀ n (A : Fin n → Fin n → Bool), avoidsPerm A π → onesCount A ≤ C * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hav
      by_cases hsmall : n ≤ C
      · calc
          onesCount A ≤ n * n := by
            unfold onesCount
            simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n × Fin n)))
              (p := fun p => A p.1 p.2 = true)
          _ ≤ C * n := Nat.mul_le_mul_right n hsmall
      let m := n / b + 1
      have hcover : n ≤ m * b := by
        have h := Nat.mod_add_div n b
        have hr := Nat.mod_lt n hb
        dsimp [m]
        rw [Nat.add_mul, one_mul, Nat.mul_comm (n / b) b]
        omega
      have hdiv : b ≤ n / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
      have hfloor : (n / b) * b ≤ n := Nat.div_mul_le_self _ _
      have hmt : m < n := by
        have h2 := Nat.mul_le_mul_left (n / b) hb2
        rw [Nat.mul_two] at h2
        dsimp [m]
        omega
      have hbalance : (b - k) * m ≤ n := by
        have hbm : b ≤ k * m := by
          have hm : b ≤ m := by dsimp [m]; omega
          exact hm.trans (by simpa using Nat.mul_le_mul_right m hk)
        have hsum : (b - k) * m + k * m = b * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hkb]
        have hexpand : b * m = (n / b) * b + b := by
          dsimp [m]
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b (n / b)]
        omega
      have hcontract := ih m hmt (contractBlocks m b A) (hContract n m b k π A hb hav)
      obtain ⟨hc, hr⟩ := hWideTall n m b k π A hk hb hav
      have hWide : (∑ J : Fin m, wideBlocksInCol m b k A J) ≤ m * ((k - 1) * B) := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
          (g := fun _ => (k - 1) * B) (fun j _ => hc j)
      have hTall : (∑ I : Fin m, tallBlocksInRow m b k A I) ≤ m * ((k - 1) * B) := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
          (g := fun _ => (k - 1) * B) (fun i _ => hr i)
      have hid : (k - 1) ^ 2 + (k - 1) = b - k := by
        have hh : k - 1 + 1 = k := by omega
        have hcalc : (k - 1) ^ 2 + (k - 1) + k = b := calc
          _ = (k - 1) ^ 2 + (k - 1) + (k - 1 + 1) := congrArg (_ + ·) hh.symm
          _ = (k - 1 + 1) ^ 2 := by ring
          _ = b := by rw [hh]
        omega
      calc
        onesCount A ≤ _ := hNarrow n m b k A hk hb hcover
        _ ≤ (k - 1) ^ 2 * (C * m) + b ^ 2 * (m * ((k - 1) * B) + m * ((k - 1) * B)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hcontract)
            (Nat.mul_le_mul_left _ (Nat.add_le_add hWide hTall))
        _ = C * (((k - 1) ^ 2 + (k - 1)) * m) := by dsimp [C]; ring
        _ ≤ C * n := by rw [hid]; exact Nat.mul_le_mul_left _ hbalance
  intro n A hav
  have h := hcoef n A hav
  unfold onesCount at h
  have hb4 : b ^ 2 = k ^ 4 := by dsimp [b]; rw [← pow_mul]
  simpa only [C, B, hb4, b] using h

#print axioms reduction_gate_ok

end MarcusTardosDag.ReductionGate
