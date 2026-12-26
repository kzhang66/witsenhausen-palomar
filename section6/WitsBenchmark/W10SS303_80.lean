/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10SS303_h

@[expose] public section

namespace W21.S303
open W19 W19.Cube
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def l80 : List Blk := [⟨6955,128,11,[11],[],14,3,4,2,[[],[],[],[],[],[],[],[],[],[]],[(0x10000000000,0x12ff5ee2fd18)],[0x12ff5ee2fd18,28990,0x1e6da3200,-0x7129792,0x25ecd5]⟩,⟨7083,43,11,[11],[],14,3,4,2,[[],[],[],[],[],[],[],[],[],[]],[(0x10000000000,0x13b7d83cefb2)],[0x13b7d83cefb2,126,0x383a61ca,-0x46c2d3,32107]⟩]
noncomputable def t80 : Lit := ⟨[],[],[]⟩
noncomputable def g80 : Seg := ⟨6955,171,0,[],[],[],[]⟩
theorem h80_s : segB sh1 shS fm1 pkS PS303 g80 l80 t80 = true := by decide +kernel
theorem h80 : SegGood PS303 g80 (t80.tot pkS PS303) := segB_sound fit h80_s
end W21.S303
