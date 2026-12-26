/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingPurePolyData

@[expose] public section

/-! ### V14SavingPurePolyCommon -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem extendRange {F : Nat → Prop} {n : Nat} (hx : ∀ i < n, F i) (hy : F n) :
    ∀ i < n+1, F i := by
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
  · exact e.symm ▸ hy
  exact hx i lt

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/-! ### V14SavingPurePolyU00 -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_0 : costs 0 := by decide +kernel
theorem price_1 : costs 1 := by decide +kernel
theorem price_2 : costs 2 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/-! ### V14SavingPurePolyW00 -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem weight_0 : rightWeights 0 := by decide +kernel
theorem cost_0 : ∀ j : Fin 66, chargeTest 0 j := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end
