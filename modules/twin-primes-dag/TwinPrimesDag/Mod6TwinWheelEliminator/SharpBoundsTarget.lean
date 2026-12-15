import TwinPrimesDag.Specs

namespace TwinPrimesDag.Mod6TwinWheelEliminator

theorem mod6_twin_wheel_ok : TwinPrimesDag.Specs.Mod6TwinWheelEliminatorSpec := by
  intro p hp h
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.dvd_prime h.1).mp hd
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.dvd_prime h.1).mp hd
    omega
  have h3' : ¬ 3 ∣ p + 2 := by
    intro hd
    have := (Nat.dvd_prime h.2).mp hd
    omega
  have h : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> omega

end TwinPrimesDag.Mod6TwinWheelEliminator
