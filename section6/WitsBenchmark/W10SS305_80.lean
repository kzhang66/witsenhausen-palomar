/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10SS305_h

@[expose] public section

namespace W21.S305
open W19 W19.Cube
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def l80 : List Blk := [⟨6955,128,11,[11],[],13,3,4,2,[[],[],[],[],[],[],[],[],[],[]],[(0x10000000000,0xe9198342c56)],[0xe9198342c56,3842,0xa7432afe,-0x2176fd1,423858]⟩,⟨7083,43,11,[11],[],13,3,4,2,[[],[],[],[],[],[],[],[],[],[]],[(0x10000000000,0xeefa18b5d00)],[0xeefa18b5d00,16,0x1306bbdc,-0x14af0f,5313]⟩]
noncomputable def t80 : Lit := ⟨[],[],[]⟩
noncomputable def g80 : Seg := ⟨6955,171,0,[],[],[],[]⟩
theorem h80_s : segB sh1 shS fm1 pkS PS305 g80 l80 t80 = true := by decide +kernel
theorem h80 : SegGood PS305 g80 (t80.tot pkS PS305) := segB_sound fit h80_s
end W21.S305
