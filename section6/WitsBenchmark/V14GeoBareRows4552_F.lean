/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW1
public import WitsBenchmark.V14GeoBareRows4488_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

def rowSet4552 (i : Nat) : Record :=
  if i < 6 then
    if i < 3 then
      if i < 1 then
        ⟨4630613685, 0x0, 0x1f3⟩
      else if i < 2 then
        ⟨4630615738, 0x0, 0x1f3⟩
      else ⟨4462851273, 0x0, 0x1f3⟩
    else if i < 4 then
      ⟨4462853837, 0x0, 0x1f3⟩
    else if i < 5 then
      ⟨4462854864, 0x0, 0x1f3⟩
    else ⟨4362189011, 0x0, 0x1f3⟩
  else if i < 9 then
    if i < 7 then
      ⟨4462857429, 0x3a6c00000000000000000000000000008184, 0x1f3⟩
    else if i < 8 then
      ⟨4362191063, 0x0, 0x1f3⟩
    else ⟨4362191066, 0x0, 0x1f3⟩
  else if i < 10 then
    ⟨4362193115, 0x367800000000000000000000000000008240, 0x1f3⟩
  else if i < 11 then
    ⟨4362193628, 0x18b4, 0x1f3⟩
  else ⟨4362195680, 0x66600000000000000000000000000004fd600000000000000000000000000009c660000000000000000000000000000ec16, 0x1f3⟩

set_option Elab.async false

theorem batchRows4552c0 : inspectAll (fun i => rowTest ringAt (rowSet4552 i)) 3 = true := Fast.rows_of (by decide +kernel)

theorem batchRows4552c3 : inspectAll (fun i => rowTest ringAt (rowSet4552 (3+i))) 3 = true := Fast.rows_of (by decide +kernel)

theorem batchRows4552c6 : inspectAll (fun i => rowTest ringAt (rowSet4552 (6+i))) 3 = true := Fast.rows_of (by decide +kernel)

theorem batchRows4552c9 : inspectAll (fun i => rowTest ringAt (rowSet4552 (9+i))) 3 = true := Fast.rows_of (by decide +kernel)

theorem accepted4552 : inspectAll (fun i => rowTest ringAt (rowSet4552 i)) 12 = true :=
  (extend_rows (fun i => rowTest ringAt (rowSet4552 i)) (extend_rows (fun i => rowTest ringAt (rowSet4552 i)) (extend_rows (fun i => rowTest ringAt (rowSet4552 i)) batchRows4552c0 batchRows4552c3) batchRows4552c6) batchRows4552c9)

end Wits.Gaussian.V14.Geo.Bare
