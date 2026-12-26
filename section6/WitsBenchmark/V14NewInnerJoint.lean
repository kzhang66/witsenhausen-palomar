/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerPaidBoth
public import WitsBenchmark.V14RayFastReady

@[expose] public section

/-! The complete integer verification required by Fast.local_of_fast. -/
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option Elab.async false

theorem integer_tests : Ready ∧ Paid := ⟨ready, paid_both⟩

theorem cached_and_priced (i : Bool) :
    (∀ d < 8200, bellOK d = true) ∧
    (∀ j < 600, highOK i j = true) ∧
    (∀ j < 7500, lowOK i j = true) ∧
    (∀ n, 311 ≤ n → n < 480 → lowCheck i n = true) ∧
    (∀ m ≤ 9, ∀ k < 201, highCheck i m k = true) :=
  ⟨fun d hd => ready.1 d (Nat.zero_le _) hd,
   fun j hj => (ready.2 i).1 j (Nat.zero_le _) hj,
   fun j hj => (ready.2 i).2 j (Nat.zero_le _) hj,
   (paid_both i).1,
   fun m hm k hk => (paid_both i).2 m hm k (Nat.zero_le _) hk⟩

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
