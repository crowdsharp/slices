import Mathlib.Algebra.Polynomial.DenomsClearable
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Explicit Liouville lower bound for a root α of an integer polynomial P of degree d with P(p/q) ≠ 0. -/
def liouville_inequality_spec : Prop :=
  ∀ (P : Polynomial ℤ) (α M : ℝ) (p : ℤ) (q : ℕ),
    1 ≤ q → 0 < M →
    Polynomial.aeval α P = 0 →
    (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i) ≠ 0 →
    (∀ t : ℝ, |t - α| ≤ 1 → |Polynomial.aeval t P.derivative| ≤ M) →
    |α - (p : ℝ) / (q : ℝ)| ≥ min 1 (1 / (M * (q : ℝ) ^ P.natDegree))

theorem target_lemma : liouville_inequality_spec := by
  intro P a M p q hq hM hz hnonzero hd
  let f := P.map (algebraMap ℤ ℝ)
  let b := (p:ℝ)/(q:ℝ)
  have ev (x : ℝ) : f.eval x = Polynomial.aeval x P := Polynomial.eval_map_algebraMap P x
  have hn : f.eval b ≠ 0 := by
    rw [ev,Polynomial.aeval_eq_sum_range]
    simpa only [Algebra.smul_def,Int.coe_castRingHom,eq_intCast] using hnonzero
  have hqR : (0:ℝ)<q := Nat.cast_pos.mpr (by omega)
  have hb := one_le_pow_mul_abs_eval_div (K:=ℝ) (f:=P) (a:=p) (b:=(q:ℤ))
    (by exact_mod_cast (show 0<q by omega)) (by simpa only [Int.cast_natCast] using hn)
  change min 1 (1/(M*(q:ℝ)^P.natDegree)) ≤ |a-b|
  rcases le_total 1 |a-b| with hfar|hnear
  · exact (min_le_left _ _).trans hfar
  apply (min_le_right _ _).trans
  apply (div_le_iff₀ (mul_pos hM (pow_pos hqR _))).2
  have hg : ∀ x ∈ Set.Icc (a-1) (a+1), ‖deriv (fun t => f.eval t) x‖ ≤ M := by
    intro x hx
    rw [f.deriv,Real.norm_eq_abs]
    simpa only [f,Polynomial.derivative_map,Polynomial.eval_map_algebraMap] using
      (hd x (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩))
  have hnear' : b ∈ Set.Icc (a-1) (a+1) := by
    obtain ⟨hl,hr⟩ := abs_le.mp hnear
    constructor <;> linarith
  have ha : a ∈ Set.Icc (a-1) (a+1) := ⟨by linarith,by linarith⟩
  have lip := Convex.norm_image_sub_le_of_norm_deriv_le (fun _ _ => f.differentiableAt) hg (convex_Icc _ _) hnear' ha
  simp only [Real.norm_eq_abs,ev a,hz,sub_zero,zero_sub,abs_neg] at lip
  simp only [Int.cast_natCast] at hb
  change 1 ≤ (q:ℝ)^P.natDegree * |f.eval b| at hb
  nlinarith only [hb,mul_le_mul_of_nonneg_left lip (pow_pos hqR P.natDegree).le]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
