/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.A61Inputs
public import WitsBenchmark.W10E19

@[expose] public section

/-! The statement used from Proposition E.19, from its ten windows, without any premise. -/
namespace Wits.Gaussian.V14.Split
abbrev Open19 : Prop := True
theorem close19 (_ : Open19) : E19Windows := W10.e19
end Wits.Gaussian.V14.Split
