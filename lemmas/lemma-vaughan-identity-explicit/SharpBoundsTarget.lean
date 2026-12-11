import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-vaughan-identity-explicit/ -/



namespace CrowdSharp.Lemmas

/-- Exact finite Vaughan identity decomposing Λ(n) for all n > max U V. -/
def vaughan_identity_spec : Prop :=
  ∀ (n U V : ℕ),
    1 ≤ U → 1 ≤ V → max U V < n →
    ArithmeticFunction.vonMangoldt n =
      (∑ b ∈ n.divisors.filter (fun b => b ≤ U),
        (ArithmeticFunction.moebius b : ℝ) * Real.log ((n / b : ℕ) : ℝ)) -
      (∑ d ∈ n.divisors,
        ∑ b ∈ d.divisors.filter (fun b => b ≤ U ∧ d / b ≤ V),
          (ArithmeticFunction.moebius b : ℝ) * ArithmeticFunction.vonMangoldt (d / b)) +
      (∑ d ∈ n.divisors,
        ∑ b ∈ d.divisors.filter (fun b => U < b ∧ V < d / b),
          (ArithmeticFunction.moebius b : ℝ) * ArithmeticFunction.vonMangoldt (d / b))

theorem target_lemma : vaughan_identity_spec := by
  intro n U V hU hV hn
  let L := ArithmeticFunction.vonMangoldt
  let B : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  let Z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
  let cut (f : ArithmeticFunction ℝ) (u : ℕ) : ArithmeticFunction ℝ :=
    ⟨fun k => if k ≤ u then f k else 0, by
      simp only [Nat.zero_le, ite_true, ArithmeticFunction.map_zero]⟩
  have hcut (f : ArithmeticFunction ℝ) (u k : ℕ) :
      cut f u k = if k ≤ u then f k else 0 := rfl
  have hsub (f g : ArithmeticFunction ℝ) (k : ℕ) :
      (f-g) k = f k-g k := rfl
  have hzeta (f : ArithmeticFunction ℝ) (k : ℕ) :
      (f*Z) k = ∑ i ∈ k.divisors, f i := ArithmeticFunction.coe_mul_zeta_apply
  have hL : L * Z = ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
  have hB : B * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have heq : (cut B U * ArithmeticFunction.log) - (cut B U * cut L V) * Z +
      ((B-cut B U) * (L-cut L V)) * Z + cut L V = L := by
    calc
      _ = (B * Z) * (L-cut L V) + cut L V := by rw [←hL]; ring
      _ = L := by rw [hB, one_mul]; ring
  have hz : cut L V n = 0 :=
    ite_eq_right (not_le.mpr ((le_max_right U V).trans_lt hn))
  have hconv (f g : ArithmeticFunction ℝ) (d : ℕ) :
      (f*g) d = ∑ b ∈ d.divisors, f b * g (d / b) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun b c => f b * g c)]
  have firstTerm : (cut B U * ArithmeticFunction.log) n =
      ∑ b ∈ n.divisors.filter (fun b => b ≤ U),
        (ArithmeticFunction.moebius b : ℝ) * Real.log ((n / b : ℕ) : ℝ) := by
    rw [hconv, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ≤ U <;> simp only [hcut, B, ArithmeticFunction.log_apply,
      ArithmeticFunction.intCoe_apply, hb, ite_true, ite_false, zero_mul]
  have secondTerm (d : ℕ) : (cut B U * cut L V) d =
      ∑ b ∈ d.divisors.filter (fun b => b ≤ U ∧ d / b ≤ V),
        (ArithmeticFunction.moebius b : ℝ) * L (d / b) := by
    rw [hconv, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ≤ U <;> by_cases hc : d/b ≤ V <;>
      simp only [hcut, B, ArithmeticFunction.intCoe_apply, hb, hc, ite_true,
        ite_false, true_and, false_and, zero_mul, mul_zero]
  have thirdTerm (d : ℕ) : ((B-cut B U)*(L-cut L V)) d =
      ∑ b ∈ d.divisors.filter (fun b => U < b ∧ V < d / b),
        (ArithmeticFunction.moebius b : ℝ) * L (d / b) := by
    rw [hconv, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ≤ U <;> by_cases hc : d/b ≤ V <;>
      simp only [hsub, hcut, B, ArithmeticFunction.intCoe_apply,
        ← not_le, hb, hc, not_true_eq_false, not_false_eq_true, ite_true,
        ite_false, true_and, false_and, sub_self, sub_zero, zero_mul, mul_zero]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) heq
  change (_ + cut L V) n = _ at h
  simp only [ArithmeticFunction.add_apply, hsub, hz, add_zero,
    firstTerm, hzeta, secondTerm, thirdTerm] at h
  exact h.symm

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
