import BrunTitchmarsh.SharpWheelDiscrepancy

/-! Attainment, limiting lower endpoints, and optimality of the strict interval constant. -/
namespace BrunTitchmarsh

theorem realError_nat_add_fraction {Q : ℕ} (hQ : 0 < Q) (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    realError Q ((n : ℝ) + t) = (scaledError Q n : ℝ) / Q - density Q * t := by
  have hx : 0 ≤ (n : ℝ) + t := by positivity
  have hf : ⌊(n : ℝ) + t⌋₊ = n := (Nat.floor_eq_iff hx).mpr (by constructor <;> linarith)
  unfold realError realCount density scaledError
  rw [hf]
  push_cast
  field_simp
  ring

theorem realError_lower_approach {Q : ℕ} (hQ : 2 ≤ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 0 ≤ X ∧ X < Q ∧ realError Q X < -wheelRhoReal Q / 2 + ε := by
  have hd : 0 < density Q := density_pos (by omega)
  let δ : ℝ := min (1/2) (ε / (2 * density Q))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδh : δ ≤ 1/2 := min_le_left _ _
  have hδε : δ * (2 * density Q) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨a, ha, he⟩ := minScaledPrefix_attained hQ
  have ht0 : 0 ≤ 1-δ := by linarith
  refine ⟨(a : ℝ) + (1-δ), add_nonneg (Nat.cast_nonneg a) ht0, ?_, ?_⟩
  · have ha' : (a : ℝ) + 1 ≤ Q := by exact_mod_cast ha
    linarith
  · rw [realError_nat_add_fraction (by omega) a (by linarith) (by linarith), he,
      wheelRhoReal_eq hQ]
    have hi : ((mass Q - (maxScaledPrefix Q : ℤ) : ℤ) : ℝ) / Q - density Q * (1-δ) =
        -(2 * (maxScaledPrefix Q : ℝ) / Q) / 2 + density Q * δ := by
      unfold density
      push_cast
      ring
    rw [hi]
    nlinarith

theorem realError_upper_isGreatest {Q : ℕ} (hQ : 2 ≤ Q) :
    IsGreatest {v : ℝ | ∃ X ≥ 0, v = realError Q X} (wheelRhoReal Q / 2) := by
  obtain ⟨n, _, he⟩ := realError_upper_attained hQ
  refine ⟨⟨n, by positivity, he.symm⟩, ?_⟩
  rintro v ⟨X, hX, rfl⟩
  exact (realError_sharp_bounds hQ hX).2

theorem realError_lower_isGLB {Q : ℕ} (hQ : 2 ≤ Q) :
    IsGLB {v : ℝ | ∃ X ≥ 0, v = realError Q X} (-wheelRhoReal Q / 2) := by
  refine ⟨?_, ?_⟩
  · rintro v ⟨X, hX, rfl⟩
    exact (realError_sharp_bounds hQ hX).1.le
  · intro B hB
    by_contra hn
    have hp : 0 < B + wheelRhoReal Q / 2 := by linarith
    obtain ⟨X, hX, _, he⟩ := realError_lower_approach hQ (half_pos hp)
    have hb := hB (show realError Q X ∈ {v : ℝ | ∃ X ≥ 0, v = realError Q X} from ⟨X,hX,rfl⟩)
    linarith

theorem intervalError_near_rho {Q : ℕ} (hQ : 2 ≤ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ wheelRhoReal Q - ε < intervalError Q α β := by
  obtain ⟨α, hα, hαQ, he⟩ := realError_lower_approach hQ hε
  obtain ⟨b, hb, hmax⟩ := maxScaledPrefix_attained (by omega : 0 < Q)
  refine ⟨α, (b+Q : ℕ), hα, ?_, ?_⟩
  · have hq : (Q : ℝ) ≤ (b+Q : ℕ) := by exact_mod_cast Nat.le_add_left Q b
    linarith
  · have hβ : realError Q (b+Q : ℕ) = wheelRhoReal Q / 2 := by
      rw [realError_nat (by omega), scaledError_period, hmax, wheelRhoReal_eq hQ]
      push_cast
      ring
    rw [intervalError_eq_sub, hβ]
    linarith

theorem intervalError_rho_le_of_bound {Q : ℕ} (hQ : 2 ≤ Q) {B : ℝ}
    (hB : ∀ α β : ℝ, 0 ≤ α → α ≤ β → |intervalError Q α β| ≤ B) :
    wheelRhoReal Q ≤ B := by
  by_contra hn
  have hp : 0 < wheelRhoReal Q - B := by linarith
  obtain ⟨α, β, hα, hab, he⟩ := intervalError_near_rho hQ (half_pos hp)
  have hb := hB α β hα hab
  have ha := le_abs_self (intervalError Q α β)
  linarith

theorem intervalError_abs_isLUB {Q : ℕ} (hQ : 2 ≤ Q) :
    IsLUB {v : ℝ | ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ v = |intervalError Q α β|}
      (wheelRhoReal Q) := by
  refine ⟨?_, ?_⟩
  · rintro v ⟨α,β,hα,hab,rfl⟩
    exact (intervalError_sharp_abs_lt hQ hα (hα.trans hab)).le
  · intro B hB
    apply intervalError_rho_le_of_bound hQ
    intro α β hα hab
    exact hB ⟨α,β,hα,hab,rfl⟩

theorem intervalError_uniform_strict_iff {Q : ℕ} (hQ : 2 ≤ Q) (B : ℝ) :
    (∀ α β : ℝ, 0 ≤ α → α ≤ β → |intervalError Q α β| < B) ↔ wheelRhoReal Q ≤ B := by
  constructor
  · intro h
    exact intervalError_rho_le_of_bound hQ (fun α β ha hab => (h α β ha hab).le)
  · intro h α β ha hab
    exact (intervalError_sharp_abs_lt hQ ha (ha.trans hab)).trans_le h

theorem intervalError_rho_isLeast {Q : ℕ} (hQ : 2 ≤ Q) :
    IsLeast {B : ℝ | ∀ α β : ℝ, 0 ≤ α → α ≤ β → |intervalError Q α β| < B}
      (wheelRhoReal Q) := by
  refine ⟨(intervalError_uniform_strict_iff hQ _).mpr le_rfl, ?_⟩
  intro B hB
  exact (intervalError_uniform_strict_iff hQ B).mp hB

end BrunTitchmarsh
