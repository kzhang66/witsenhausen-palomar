/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhasePackBoard
public import WitsBenchmark.V14PhaseFast3Raw

@[expose] public section

/-! ### V14PhaseFast3Input0 -/
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 3200
set_option Elab.async false

def panel3_000 : List RayRow :=
  (((chunk3_000 ++ chunk3_001) ++ (chunk3_002 ++ chunk3_003)) ++ ((chunk3_004 ++ chunk3_005) ++ (chunk3_006 ++ chunk3_007)))

theorem checked3_000 : checkedList7 panel3_000 (boardPanel7 3 0) :=
  ⟨by decide +kernel,by decide +kernel⟩

def panel3_001 : List RayRow :=
  (((chunk3_008 ++ chunk3_009) ++ (chunk3_010 ++ chunk3_011)) ++ ((chunk3_012 ++ chunk3_013) ++ (chunk3_014 ++ chunk3_015)))

theorem checked3_001 : checkedList7 panel3_001 (boardPanel7 3 1) :=
  ⟨by decide +kernel,by decide +kernel⟩

def panel3_002 : List RayRow :=
  (((chunk3_016 ++ chunk3_017) ++ (chunk3_018 ++ chunk3_019)) ++ ((chunk3_020 ++ chunk3_021) ++ (chunk3_022 ++ chunk3_023)))

theorem checked3_002 : checkedList7 panel3_002 (boardPanel7 3 2) :=
  ⟨by decide +kernel,by decide +kernel⟩

def panel3_003 : List RayRow :=
  (((chunk3_024 ++ chunk3_025) ++ (chunk3_026 ++ chunk3_027)) ++ ((chunk3_028 ++ chunk3_029) ++ (chunk3_030 ++ chunk3_031)))

theorem checked3_003 : checkedList7 panel3_003 (boardPanel7 3 3) :=
  ⟨by decide +kernel,by decide +kernel⟩


end Wits.Gaussian.V14.Phase
end

/-! ### V14PhaseFast3Input4 -/
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 3200
set_option Elab.async false

def panel3_004 : List RayRow :=
  (((chunk3_032 ++ chunk3_033) ++ (chunk3_034 ++ chunk3_035)) ++ ((chunk3_036 ++ chunk3_037) ++ (chunk3_038 ++ chunk3_039)))

theorem checked3_004 : checkedList7 panel3_004 (boardPanel7 3 4) :=
  ⟨by decide +kernel,by decide +kernel⟩

def panel3_005 : List RayRow :=
  (((chunk3_040 ++ chunk3_041) ++ (chunk3_042 ++ chunk3_043)) ++ ((chunk3_044 ++ chunk3_045) ++ (chunk3_046 ++ chunk3_047)))

theorem checked3_005 : checkedList7 panel3_005 (boardPanel7 3 5) :=
  ⟨by decide +kernel,by decide +kernel⟩

def panel3_006 : List RayRow :=
  (((chunk3_048 ++ chunk3_049) ++ (chunk3_050 ++ chunk3_051)) ++ ((chunk3_052 ++ chunk3_053) ++ (chunk3_054 ++ chunk3_055)))

theorem checked3_006 : checkedList7 panel3_006 (boardPanel7 3 6) :=
  ⟨by decide +kernel,by decide +kernel⟩

def panel3_007 : List RayRow :=
  (((chunk3_056 ++ chunk3_057) ++ (chunk3_058 ++ chunk3_059)) ++ ((chunk3_060 ++ chunk3_061) ++ (chunk3_062 ++ chunk3_063)))

theorem checked3_007 : checkedList7 panel3_007 (boardPanel7 3 7) :=
  ⟨by decide +kernel,by decide +kernel⟩


end Wits.Gaussian.V14.Phase
end

/-! ### V14PhaseFast3Input8 -/
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 3200
set_option Elab.async false

def panel3_008 : List RayRow :=
  (((chunk3_064 ++ chunk3_065) ++ (chunk3_066 ++ chunk3_067)) ++ ((chunk3_068 ++ chunk3_069) ++ (chunk3_070 ++ chunk3_071)))

theorem checked3_008 : checkedList7 panel3_008 (boardPanel7 3 8) :=
  ⟨by decide +kernel,by decide +kernel⟩

def panel3_009 : List RayRow :=
  (((chunk3_072 ++ chunk3_073) ++ (chunk3_074 ++ chunk3_075)) ++ ((chunk3_076 ++ chunk3_077) ++ (chunk3_078 ++ chunk3_079)))

theorem checked3_009 : checkedList7 panel3_009 (boardPanel7 3 9) :=
  ⟨by decide +kernel,by decide +kernel⟩

def panel3_010 : List RayRow :=
  (((chunk3_080 ++ chunk3_081) ++ (chunk3_082 ++ chunk3_083)) ++ ((chunk3_084 ++ chunk3_085) ++ (chunk3_086 ++ chunk3_087)))

theorem checked3_010 : checkedList7 panel3_010 (boardPanel7 3 10) :=
  ⟨by decide +kernel,by decide +kernel⟩

def panel3_011 : List RayRow :=
  (((chunk3_088 ++ chunk3_089) ++ (chunk3_090 ++ chunk3_091)) ++ ((chunk3_092 ++ chunk3_093) ++ (chunk3_094 ++ chunk3_095)))

theorem checked3_011 : checkedList7 panel3_011 (boardPanel7 3 11) :=
  ⟨by decide +kernel,by decide +kernel⟩


end Wits.Gaussian.V14.Phase
end
