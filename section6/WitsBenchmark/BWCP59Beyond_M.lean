/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee1
public import WitsBenchmark.V14CP59Dense

@[expose] public section

/-! ### BWCP59Beyond -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
set_option maxHeartbeats 105000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem dense7x5 : Dense 7 102 102 5 10527 8800 34 := by score_decide [Dense]
theorem dense7x7 : Dense 7 102 102 7 15592 8800 34 := by score_decide [Dense]
theorem dense7x10 : Dense 7 102 102 10 23838 8800 34 := by score_decide [Dense]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
end

/-! ### BWCP59Near -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
set_option maxHeartbeats 105000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem dense0x5 : Dense 0 102 103 5 7715 6800 25 := by score_decide [Dense]
theorem dense0x7 : Dense 0 102 103 7 10950 6800 25 := by score_decide [Dense]
theorem dense0x10 : Dense 0 102 103 10 15903 6800 25 := by score_decide [Dense]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
end
