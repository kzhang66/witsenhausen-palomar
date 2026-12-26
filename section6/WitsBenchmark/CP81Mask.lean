/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhasePackFrame

@[expose] public section

namespace Wits.Gaussian.V14.Phase.Masked
set_option autoImplicit false

/-- `take7`, computed with a mask in place of a remainder by a power of two. -/
def take (a j : Nat) : Nat := Nat.land a (Nat.sub (slide7 1 j) 1)

theorem take_eq (a j : Nat) : take a j = take7 a j := by
  show a &&& ((1 <<< (slot*j)) - 1) = a % (1 <<< (slot*j))
  rw [Nat.one_shiftLeft]; exact Nat.and_two_pow_sub_one_eq_mod a _

end Wits.Gaussian.V14.Phase.Masked
