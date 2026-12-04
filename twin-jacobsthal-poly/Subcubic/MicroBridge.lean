import Subcubic.PowerIntervals
import Mathlib.Tactic.NormNum.Prime

/-! Table 2: each rational cell is proved for every real x in the cell.
The generator only transcribes data; Lean checks primality and both large powers. -/
namespace Subcubic
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

theorem micro_row_1 {x : ℝ} (hlo : (1/1 : ℝ) ≤ x) (hhi : x ≤ (31/20 : ℝ)) :
    InPowerInterval (247/100) x (3 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (1/1 : ℝ)) (v := (31/20 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_2 {x : ℝ} (hlo : (31/20 : ℝ) ≤ x) (hhi : x ≤ (43/20 : ℝ)) :
    InPowerInterval (247/100) x (7 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (31/20 : ℝ)) (v := (43/20 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_3 {x : ℝ} (hlo : (43/20 : ℝ) ≤ x) (hhi : x ≤ (14/5 : ℝ)) :
    InPowerInterval (247/100) x (13 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (43/20 : ℝ)) (v := (14/5 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_4 {x : ℝ} (hlo : (14/5 : ℝ) ≤ x) (hhi : x ≤ (71/20 : ℝ)) :
    InPowerInterval (247/100) x (23 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (14/5 : ℝ)) (v := (71/20 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_5 {x : ℝ} (hlo : (71/20 : ℝ) ≤ x) (hhi : x ≤ (89/20 : ℝ)) :
    InPowerInterval (247/100) x (41 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (71/20 : ℝ)) (v := (89/20 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_6 {x : ℝ} (hlo : (89/20 : ℝ) ≤ x) (hhi : x ≤ (21/4 : ℝ)) :
    InPowerInterval (247/100) x (61 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (89/20 : ℝ)) (v := (21/4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_7 {x : ℝ} (hlo : (21/4 : ℝ) ≤ x) (hhi : x ≤ (123/20 : ℝ)) :
    InPowerInterval (247/100) x (89 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (21/4 : ℝ)) (v := (123/20 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_8 {x : ℝ} (hlo : (123/20 : ℝ) ≤ x) (hhi : x ≤ (71/10 : ℝ)) :
    InPowerInterval (247/100) x (127 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (123/20 : ℝ)) (v := (71/10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_9 {x : ℝ} (hlo : (71/10 : ℝ) ≤ x) (hhi : x ≤ (161/20 : ℝ)) :
    InPowerInterval (247/100) x (173 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (71/10 : ℝ)) (v := (161/20 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_10 {x : ℝ} (hlo : (161/20 : ℝ) ≤ x) (hhi : x ≤ (9/1 : ℝ)) :
    InPowerInterval (247/100) x (229 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (161/20 : ℝ)) (v := (9/1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_11 {x : ℝ} (hlo : (9/1 : ℝ) ≤ x) (hhi : x ≤ (199/20 : ℝ)) :
    InPowerInterval (247/100) x (293 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (9/1 : ℝ)) (v := (199/20 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_12 {x : ℝ} (hlo : (199/20 : ℝ) ≤ x) (hhi : x ≤ (109/10 : ℝ)) :
    InPowerInterval (247/100) x (367 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (199/20 : ℝ)) (v := (109/10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_13 {x : ℝ} (hlo : (109/10 : ℝ) ≤ x) (hhi : x ≤ (237/20 : ℝ)) :
    InPowerInterval (247/100) x (449 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (109/10 : ℝ)) (v := (237/20 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_row_14 {x : ℝ} (hlo : (237/20 : ℝ) ≤ x) (hhi : x ≤ (12/1 : ℝ)) :
    InPowerInterval (247/100) x (547 : ℕ) := by
  apply micro_bridge_cell (m := 247) (n := 100) (u := (237/20 : ℝ)) (v := (12/1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hlo hhi <;> norm_num

theorem micro_bridge_primary {x : ℝ} (hx : 1 ≤ x) (hxhi : x ≤ 12) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ 547 ∧ InPowerInterval (247/100) x p := by
  by_cases h1 : x ≤ (31/20 : ℝ)
  · refine ⟨3, by norm_num, by decide, by norm_num, micro_row_1 ?_ h1⟩
    linarith
  by_cases h2 : x ≤ (43/20 : ℝ)
  · refine ⟨7, by norm_num, by decide, by norm_num, micro_row_2 ?_ h2⟩
    linarith
  by_cases h3 : x ≤ (14/5 : ℝ)
  · refine ⟨13, by norm_num, by decide, by norm_num, micro_row_3 ?_ h3⟩
    linarith
  by_cases h4 : x ≤ (71/20 : ℝ)
  · refine ⟨23, by norm_num, by decide, by norm_num, micro_row_4 ?_ h4⟩
    linarith
  by_cases h5 : x ≤ (89/20 : ℝ)
  · refine ⟨41, by norm_num, by decide, by norm_num, micro_row_5 ?_ h5⟩
    linarith
  by_cases h6 : x ≤ (21/4 : ℝ)
  · refine ⟨61, by norm_num, by decide, by norm_num, micro_row_6 ?_ h6⟩
    linarith
  by_cases h7 : x ≤ (123/20 : ℝ)
  · refine ⟨89, by norm_num, by decide, by norm_num, micro_row_7 ?_ h7⟩
    linarith
  by_cases h8 : x ≤ (71/10 : ℝ)
  · refine ⟨127, by norm_num, by decide, by norm_num, micro_row_8 ?_ h8⟩
    linarith
  by_cases h9 : x ≤ (161/20 : ℝ)
  · refine ⟨173, by norm_num, by decide, by norm_num, micro_row_9 ?_ h9⟩
    linarith
  by_cases h10 : x ≤ (9/1 : ℝ)
  · refine ⟨229, by norm_num, by decide, by norm_num, micro_row_10 ?_ h10⟩
    linarith
  by_cases h11 : x ≤ (199/20 : ℝ)
  · refine ⟨293, by norm_num, by decide, by norm_num, micro_row_11 ?_ h11⟩
    linarith
  by_cases h12 : x ≤ (109/10 : ℝ)
  · refine ⟨367, by norm_num, by decide, by norm_num, micro_row_12 ?_ h12⟩
    linarith
  by_cases h13 : x ≤ (237/20 : ℝ)
  · refine ⟨449, by norm_num, by decide, by norm_num, micro_row_13 ?_ h13⟩
    linarith
  refine ⟨547, by norm_num, by decide, by norm_num, micro_row_14 ?_ (by simpa using hxhi)⟩
  linarith

theorem odd_prime_is_odd_squarefree_almost_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    OddSquarefreeAlmostPrime 2 p := by
  refine ⟨hodd, ?_, ?_⟩
  · exact hp.squarefree
  · rw [Oppermann.omega_prime hp]
    norm_num

theorem micro_bridge_primary_squarefree {x : ℝ} (hx : 1 ≤ x) (hxhi : x ≤ 12) :
    ∃ a : ℕ, InPowerInterval (247/100) x a ∧ OddSquarefreeAlmostPrime 2 a := by
  obtain ⟨p,hp,hodd,_,hmem⟩ := micro_bridge_primary hx hxhi
  exact ⟨p,hmem,odd_prime_is_odd_squarefree_almost_prime hp hodd⟩

/-- The rescaled coordinate must remain in the certified micro-bridge range.
For unrestricted x, use exponent transfer after proving the whole base theorem. -/
theorem micro_bridge_exponent_transfer {x β : ℝ} (hx : 1 ≤ x)
    (hβ : (247/100 : ℝ) ≤ β) (hscaled : x^(β/(247/100)) ≤ 12) :
    ∃ a : ℕ, InPowerInterval β x a ∧ OddSquarefreeAlmostPrime 2 a := by
  obtain ⟨a,ha,hgood⟩ := micro_bridge_primary_squarefree
    (rescaled_base_one_le hx (by norm_num : (0 : ℝ) < 247/100) hβ) hscaled
  exact ⟨a,reverse_minkowski_inclusion hx (by norm_num) hβ ha,hgood⟩

end Subcubic
