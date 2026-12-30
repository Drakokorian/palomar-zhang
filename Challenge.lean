module

public import Std

@[expose] public section

namespace Zhang
/-- A normalized distinct covering system of 278 congruences, minimum modulus 11 and exact LCM 1663200, expressed by its universal divisibility property. -/
def Explicit (s : List (Nat × Int)) : Prop :=
  s.length = 278 ∧ (∀ c ∈ s, 0 < c.1) ∧ (s.map Prod.fst).Nodup ∧
  (∀ c ∈ s, 2 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < (c.1 : Int)) ∧
  (11 ∈ s.map Prod.fst ∧ ∀ c ∈ s, 11 ≤ c.1) ∧
  (∀ x : Int, ∃ c ∈ s, ∃ k : Int, x = c.2 + (c.1 : Int) * k) ∧
  (∀ n : Nat, 1663200 ∣ n ↔ ∀ c ∈ s, c.1 ∣ n)


/-- Two distinct witnesses, each with half the proposed minimum LCM. -/
theorem smaller_lcm :
    (∃ A B : List (Nat × Int), Explicit A ∧ Explicit B ∧ A ≠ B) ∧
    1663200 < (3326400 : Nat) := by sorry
end Zhang
