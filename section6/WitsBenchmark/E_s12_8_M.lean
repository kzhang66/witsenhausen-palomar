/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PT
public import WitsBenchmark.PRow
public import WitsBenchmark.A_s12

@[expose] public section

/-! ### E_s12_8 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_s12_8 9 24 6144 (segZ gda hsA hrA 10 pd_s12 as_s12 sg_s12_8)
ktm Pan.tE_s12_8 (segD gda hsA hrA 10 pd_s12 as_s12 sg_s12_8 sd_s12_8)
end Pan
end

/-! ### E_s12_9 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_s12_9 9 24 6144 (segZ gda hsA hrA 10 pd_s12 as_s12 sg_s12_9)
ktm Pan.tE_s12_9 (segD gda hsA hrA 10 pd_s12 as_s12 sg_s12_9 sd_s12_9)
end Pan
end

/-! ### E_s12_10 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_s12_10 9 24 6144 (segZ gda hsA hrA 10 pd_s12 as_s12 sg_s12_10)
ktm Pan.tE_s12_10 (segD gda hsA hrA 10 pd_s12 as_s12 sg_s12_10 sd_s12_10)
end Pan
end

/-! ### E_s12_11 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_s12_11 9 24 6144 (segZ gda hsA hrA 10 pd_s12 as_s12 sg_s12_11)
ktm Pan.tE_s12_11 (segD gda hsA hrA 10 pd_s12 as_s12 sg_s12_11 sd_s12_11)
end Pan
end

/-! ### E_s12_12 -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLS Pan.sd_s12_12 9 24 6144 (segZ gda hsA hrA 11 pd_s12 as_s12 sg_s12_12)
ktm Pan.tE_s12_12 (segD gda hsA hrA 11 pd_s12 as_s12 sg_s12_12 sd_s12_12)
end Pan
end
