/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10SW100_h

@[expose] public section

namespace W21.W100
open W19 W19.Cube
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def l82 : List W21.Blk := [⟨7956,25,12,[12],[(10,true)],16,3,4,2,[[],[],[],[],[],[],[],[],[],[],[0x10000000000,0,0,0,0]],[(0x10000000000,0x21ef03ae60f2)],[0x21ef03ae60f2,238,0x73f1a13b,-0x6f91a3,70330]⟩]
noncomputable def t82 : Lit := ⟨[],[],[]⟩
noncomputable def g82 : Seg := ⟨7956,25,0,[],[],[],[]⟩
theorem h82_s : W21.segB W21.W100.sh1 W21.W100.shS W21.W100.fm1 pkW PW100 g82 l82 t82 = true := by decide +kernel
theorem h82 : SegGood PW100 g82 (t82.tot pkW PW100) := W21.segB_sound W21.W100.fit h82_s
end W21.W100
