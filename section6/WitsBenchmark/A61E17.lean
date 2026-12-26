/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.A61Inputs
public import WitsBenchmark.N17Ends

@[expose] public section

/-! The statement used from Proposition E.17, from its columns, risk tables and certificate. `Open17` is `True`, hence nothing is assumed. -/
namespace Wits.Gaussian.V14.Split
abbrev Open17 : Prop := True
theorem close17 (_ : Open17) : E17Reads := Inward.Reach.Joint.CutData.Sweep.Light.Fast.certified_reads
end Wits.Gaussian.V14.Split
