/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWPock
public import WitsBenchmark.PracPocketRaw_M

@[expose] public section

/-! ### BWPocketBill450_450_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg450_450_0 : Spec := ⟨450,4200,405,900⟩

theorem bill450_450_0 : receipt cfg450_450_0 238560 = true :=
  BW.Pock.bill_of (R := 450) (G := 4200) (M := 405) (B := 900) (A := 238560) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill450_450_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg450_450_1 : Spec := ⟨450,5540,30000,900⟩

theorem bill450_450_1 : receipt cfg450_450_1 8149 = true :=
  BW.Pock.bill_of (R := 450) (G := 5540) (M := 30000) (B := 900) (A := 8149) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_125_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_125_0 : Spec := ⟨500,4475,405,625⟩

theorem bill500_125_0 : receipt cfg500_125_0 32113 = true :=
  BW.Pock.bill_of (R := 500) (G := 4475) (M := 405) (B := 625) (A := 32113) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_125_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_125_1 : Spec := ⟨500,5865,30000,625⟩

theorem bill500_125_1 : receipt cfg500_125_1 1798 = true :=
  BW.Pock.bill_of (R := 500) (G := 5865) (M := 30000) (B := 625) (A := 1798) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_250_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_250_0 : Spec := ⟨500,4350,405,750⟩

theorem bill500_250_0 : receipt cfg500_250_0 76621 = true :=
  BW.Pock.bill_of (R := 500) (G := 4350) (M := 405) (B := 750) (A := 76621) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_250_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_250_1 : Spec := ⟨500,5740,30000,750⟩

theorem bill500_250_1 : receipt cfg500_250_1 3512 = true :=
  BW.Pock.bill_of (R := 500) (G := 5740) (M := 30000) (B := 750) (A := 3512) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_375_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_375_0 : Spec := ⟨500,4225,405,875⟩

theorem bill500_375_0 : receipt cfg500_375_0 222785 = true :=
  BW.Pock.bill_of (R := 500) (G := 4225) (M := 405) (B := 875) (A := 222785) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_375_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_375_1 : Spec := ⟨500,5615,30000,875⟩

theorem bill500_375_1 : receipt cfg500_375_1 6911 = true :=
  BW.Pock.bill_of (R := 500) (G := 5615) (M := 30000) (B := 875) (A := 6911) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill520_130_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg520_130_0 : Spec := ⟨520,4470,405,650⟩

theorem bill520_130_0 : receipt cfg520_130_0 37038 = true :=
  BW.Pock.bill_of (R := 520) (G := 4470) (M := 405) (B := 650) (A := 37038) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill520_130_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg520_130_1 : Spec := ⟨520,5860,30000,650⟩

theorem bill520_130_1 : receipt cfg520_130_1 2033 = true :=
  BW.Pock.bill_of (R := 520) (G := 5860) (M := 30000) (B := 650) (A := 2033) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill520_260_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg520_260_0 : Spec := ⟨520,4340,405,780⟩

theorem bill520_260_0 : receipt cfg520_260_0 92588 = true :=
  BW.Pock.bill_of (R := 520) (G := 4340) (M := 405) (B := 780) (A := 92588) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill520_260_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg520_260_1 : Spec := ⟨520,5730,30000,780⟩

theorem bill520_260_1 : receipt cfg520_260_1 4089 = true :=
  BW.Pock.bill_of (R := 520) (G := 5730) (M := 30000) (B := 780) (A := 4089) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill520_520_2 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg520_520_2 : Spec := ⟨520,5150,2600,1040⟩

theorem bill520_520_2 : receipt cfg520_520_2 13217 = true :=
  BW.Pock.bill_of (R := 520) (G := 5150) (M := 2600) (B := 1040) (A := 13217) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end
