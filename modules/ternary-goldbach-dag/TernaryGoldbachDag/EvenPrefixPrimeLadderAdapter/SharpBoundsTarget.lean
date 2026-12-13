import TernaryGoldbachDag.Specs
namespace TernaryGoldbachDag.EvenPrefixPrimeLadderAdapter
open TernaryGoldbachDag.Specs
theorem even_prefix_prime_ladder_ok : EvenPrefixPrimeLadderAdapterSpec := by
  intro M N r hprefix hr hle hlo hhi heven
  obtain ⟨p, q, hp, hq, heq⟩ := hprefix (N - r) hlo hhi heven
  exact ⟨p, q, r, hp, hq, hr, by omega⟩
#print axioms even_prefix_prime_ladder_ok
end TernaryGoldbachDag.EvenPrefixPrimeLadderAdapter
