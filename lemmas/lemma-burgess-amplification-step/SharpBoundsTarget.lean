import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-burgess-amplification-step/ -/



namespace CrowdSharp.Lemmas

/-- Explicit Burgess shift-averaging amplification inequality for any Dirichlet character χ mod q. -/
def burgess_amplification_spec : Prop :=
  ∀ (q M N A B : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    1 < q → 1 ≤ A → 1 ≤ B → A * B ≤ N →
    ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod q)‖ ≤
      (1 / ((A * B : ℕ) : ℝ)) *
        ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
          ‖∑ n ∈ Finset.Ioc M (M + N), χ ((n + a * b : ℕ) : ZMod q)‖ +
      2 * ((A * B : ℕ) : ℝ)

theorem target_lemma : burgess_amplification_spec := by
  intro q M N A B _ χ _ hA hB hAB
  let F (n : ℕ) := χ (n : ZMod q)
  let S := ∑ n ∈ Finset.Ioc M (M + N), F n
  let T (t : ℕ) := ∑ n ∈ Finset.Ioc M (M + N), F (n + t)
  have hpos : 0 < (↑(A * B) : ℝ) := by positivity
  have hnorm (a b : ℕ) (hab : a ≤ b) :
      ‖∑ n ∈ Finset.Ioc a b, F n‖ ≤ ((b - a : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ n ∈ Finset.Ioc a b, ‖F n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ioc a b, (1 : ℝ) :=
        Finset.sum_le_sum (fun n _ => DirichletCharacter.norm_le_one χ (n : ZMod q))
      _ = _ := by simp
  have hshift (t : ℕ) (ht : t ≤ N) : ‖S‖ ≤ ‖T t‖ + 2 * (t : ℝ) := by
    let L := ∑ n ∈ Finset.Ioc M (M + t), F n
    let R := ∑ n ∈ Finset.Ioc (M + N) (M + N + t), F n
    have hT : T t = ∑ n ∈ Finset.Ioc (M + t) (M + N + t), F n := by
      unfold T
      apply Finset.sum_nbij' (fun n => n + t) (fun n => n - t)
      · intro n hn
        simp only [Finset.mem_Ioc] at *
        omega
      · intro n hn
        simp only [Finset.mem_Ioc] at *
        omega
      · intro n _
        omega
      · intro n hn
        simp only [Finset.mem_Ioc] at hn
        omega
      · intro n _
        rfl
    have hL : ‖L‖ ≤ (t : ℝ) := by
      simpa only [Nat.add_sub_cancel_left] using hnorm M (M + t) (by omega)
    have hR : ‖R‖ ≤ (t : ℝ) := by
      simpa only [Nat.add_sub_cancel_left] using hnorm (M + N) (M + N + t) (by omega)
    have he : S + R = L + T t := by
      change (∑ n ∈ Finset.Ioc M (M + N), F n) + R = L + _
      rw [hT]
      unfold L R
      rw [Finset.sum_Ioc_consecutive _ (by omega) (by omega),
        Finset.sum_Ioc_consecutive _ (by omega) (by omega)]
    rw [eq_sub_of_add_eq he]
    calc
      ‖L + T t - R‖ ≤ ‖L + T t‖ + ‖R‖ := norm_sub_le _ _
      _ ≤ (‖L‖ + ‖T t‖) + ‖R‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by linarith only [hL, hR]
  have hterm (a : ℕ) (ha : a ∈ Finset.Icc 1 A) (b : ℕ) (hb : b ∈ Finset.Icc 1 B) :
      ‖S‖ - 2 * (↑(A * B) : ℝ) ≤ ‖T (a * b)‖ := by
    have ht := Nat.mul_le_mul (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2
    have ht' : (↑(a * b) : ℝ) ≤ (↑(A * B) : ℝ) := by exact_mod_cast ht
    linarith only [hshift (a * b) (ht.trans hAB), ht']
  have htotal := Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (hterm a ha))
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at htotal
  have hmul : (↑(A * B) : ℝ) * (‖S‖ - 2 * (↑(A * B) : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B, ‖T (a * b)‖ := by
    rw [Nat.cast_mul, mul_assoc]
    simpa only [Nat.cast_mul] using htotal
  have hdiv := (le_div_iff₀ hpos).mpr (by simpa only [mul_comm _ (↑(A * B) : ℝ)] using hmul)
  change ‖S‖ ≤ 1 / (↑(A * B) : ℝ) *
    (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B, ‖T (a * b)‖) + 2 * (↑(A * B) : ℝ)
  rw [one_div, inv_mul_eq_div]
  linarith only [hdiv]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
