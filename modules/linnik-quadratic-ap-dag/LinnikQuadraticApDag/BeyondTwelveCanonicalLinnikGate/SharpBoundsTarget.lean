import LinnikQuadraticApDag.Specs

namespace LinnikQuadraticApDag.BeyondTwelveCanonicalLinnikGate

theorem beyond_twelve_linnik_gate_ok : Specs.BeyondTwelveCanonicalLinnikGateSpec := by
  intro normalize small wheel ⟨C, hC, tail⟩
  refine ⟨max 2 C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro q a hq ha
  obtain ⟨hr, hrq, hg, hmod⟩ := normalize q a hq ha
  have promote (p : ℕ) (D : ℝ) (hD : D ≤ max 2 C) (hp : (p : ℝ) ≤ D * (q : ℝ)^2) :
      (p : ℝ) ≤ max 2 C * (q : ℝ)^2 :=
    hp.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  by_cases hsmall : q ≤ 12
  · obtain ⟨p, hp, hpmod, hpbound⟩ := small q (a % q) hq hsmall hr hrq hg
    exact ⟨p, hp, hpmod.trans hmod, promote p 2 (le_max_left _ _) hpbound⟩
  by_cases hwheel : q = 16 ∨ q = 24 ∨ q = 30
  · obtain ⟨p, hp, hpmod, hpbound⟩ := wheel q (a % q) hwheel hr hrq hg
    exact ⟨p, hp, hpmod.trans hmod, promote p 2 (le_max_left _ _) hpbound⟩
  · obtain ⟨p, hp, hpmod, hpbound⟩ := tail q (a % q) (lt_of_not_ge hsmall) hr hrq hg
    exact ⟨p, hp, hpmod, promote p C (le_max_right _ _) hpbound⟩

end LinnikQuadraticApDag.BeyondTwelveCanonicalLinnikGate
