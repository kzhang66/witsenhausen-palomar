/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewSlopeOuterLink_T
public import WitsBenchmark.BWWidthTab

@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming.Sharp
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
theorem rise30_12 : valid chart ⟨5000,1100,30,39⟩ ⟨291,243,193⟩ 12 4190 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise39_12 : valid chart ⟨5000,1100,39,44⟩ ⟨291,243,193⟩ 12 4400 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise30_13 : valid chart ⟨5000,1100,30,39⟩ ⟨290,587,0⟩ 13 4071 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise39_13 : valid chart ⟨5000,1100,39,44⟩ ⟨290,587,0⟩ 13 4280 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise30_14 : valid chart ⟨5000,1100,30,39⟩ ⟨314,291,131⟩ 14 4006 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise39_14 : valid chart ⟨5000,1100,39,44⟩ ⟨314,291,131⟩ 14 4232 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise39_15 : valid chart ⟨5000,1100,39,44⟩ ⟨324,311,99⟩ 15 4144 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise39_16 : valid chart ⟨5000,1100,39,44⟩ ⟨333,338,63⟩ 16 4051 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

end Wits.Gaussian.Local.Low.Incoming.Sharp

