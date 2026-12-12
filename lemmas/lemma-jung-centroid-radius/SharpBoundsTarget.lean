import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp


namespace CrowdSharp.Lemmas

/-- Centroid Covering Bound: min_c max_i ‖P_i - c‖² ≤ ((n-1)/(2n)) diam(P)² -/
noncomputable def lemma_jung_centroid_radius_spec : Prop :=
  ∀ (d n : ℕ) (P : Fin n → Fin d → ℝ),
    1 ≤ n →
    let bar : Fin d → ℝ := fun k => (∑ i : Fin n, P i k) / (n : ℝ)
    2 * (n : ℝ) * (∑ i : Fin n, ∑ k : Fin d, (P i k - bar k) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, (P i k - P j k) ^ 2

theorem target_lemma : lemma_jung_centroid_radius_spec := by
  intro d n P hn
  let bar (k : Fin d) : ℝ := (∑ i : Fin n,P i k) / (n:ℝ)
  change 2*(n:ℝ)*(∑ i : Fin n, ∑ k : Fin d, (P i k - bar k)^2) =
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, (P i k - P j k)^2
  have hpair (x : Fin n → ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, (x i-x j)^2) =
        2*((n:ℝ)*(∑ i : Fin n,(x i)^2)-(∑ i : Fin n,x i)^2) := by
    have h (u : Fin n) :
        (∑ j : Fin n, (x u-x j)^2) =
          (n:ℝ)*(x u)^2 - 2*x u*(∑ j : Fin n, x j) + ∑ j : Fin n, (x j)^2 := by
      calc
        _ = ∑ j : Fin n, ((x u)^2 - 2*x u*x j + (x j)^2) := by
          exact Finset.sum_congr rfl (fun j _ => sub_sq (x u) (x j))
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hmul : (∑ u : Fin n, 2 * x u * (∑ j : Fin n, x j)) =
        (2 * (∑ u : Fin n, x u)) * (∑ j : Fin n, x j) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hmul]
    ring
  have hvar (x : Fin n → ℝ) (a : ℝ) :
      (∑ i : Fin n, (x i-a)^2) =
        (∑ i : Fin n,(x i)^2) - 2*a*(∑ i : Fin n,x i) + (n:ℝ)*a^2 := by
    calc
      _ = ∑ i : Fin n, ((x i)^2 - (2*a)*x i + a^2) := by
        exact Finset.sum_congr rfl (fun i _ => by
          simpa only [mul_right_comm (2 : ℝ)] using sub_sq (x i) a)
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  calc
    _ = ∑ k : Fin d, 2*(n:ℝ)*(∑ i : Fin n,(P i k-bar k)^2) := by
      rw [Finset.sum_comm,Finset.mul_sum]
    _ = ∑ k : Fin d, ∑ i : Fin n, ∑ j : Fin n, (P i k-P j k)^2 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hvar,hpair]
      unfold bar
      field_simp
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
