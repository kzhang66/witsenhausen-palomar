/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossA0_M
public import WitsBenchmark.V14OuterGapCrossB7_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
def boundBX0 : Tree := .splitL 711 boundB7 boundB8
theorem readyBX0 : verify 3976 325 718 817 831 699 724 boundBX0 = true := by
  rw [boundBX0,verify,readyB7,readyB8]
  rfl

def boundBX1 : Tree := .splitA 817 boundB6 boundBX0
theorem readyBX1 : verify 3976 325 718 803 831 699 724 boundBX1 = true := by
  rw [boundBX1,verify,readyB6,readyBX0]
  rfl

def boundBX2 : Tree := .splitL 699 boundB5 boundBX1
theorem readyBX2 : verify 3976 325 718 803 831 674 724 boundBX2 = true := by
  rw [boundBX2,verify,readyB5,readyBX1]
  rfl

def boundBX3 : Tree := .splitA 803 boundB4 boundBX2
theorem readyBX3 : verify 3976 325 718 775 831 674 724 boundBX3 = true := by
  rw [boundBX3,verify,readyB4,readyBX2]
  rfl

def boundBX4 : Tree := .splitL 674 boundB3 boundBX3
theorem readyBX4 : verify 3976 325 718 775 831 624 724 boundBX4 = true := by
  rw [boundBX4,verify,readyB3,readyBX3]
  rfl

def boundBX5 : Tree := .splitA 845 boundB11 boundB12
theorem readyBX5 : verify 3976 325 718 831 859 699 724 boundBX5 = true := by
  rw [boundBX5,verify,readyB11,readyB12]
  rfl

def boundBX6 : Tree := .splitL 699 boundB10 boundBX5
theorem readyBX6 : verify 3976 325 718 831 859 674 724 boundBX6 = true := by
  rw [boundBX6,verify,readyB10,readyBX5]
  rfl

def boundBX7 : Tree := .splitA 859 boundBX6 boundB13
theorem readyBX7 : verify 3976 325 718 831 887 674 724 boundBX7 = true := by
  rw [boundBX7,verify,readyBX6,readyB13]
  rfl

def boundBX8 : Tree := .splitL 674 boundB9 boundBX7
theorem readyBX8 : verify 3976 325 718 831 887 624 724 boundBX8 = true := by
  rw [boundBX8,verify,readyB9,readyBX7]
  rfl

def boundBX9 : Tree := .splitA 831 boundBX4 boundBX8
theorem readyBX9 : verify 3976 325 718 775 887 624 724 boundBX9 = true := by
  rw [boundBX9,verify,readyBX4,readyBX8]
  rfl

def boundBX10 : Tree := .splitL 624 boundB2 boundBX9
theorem readyBX10 : verify 3976 325 718 775 887 524 724 boundBX10 = true := by
  rw [boundBX10,verify,readyB2,readyBX9]
  rfl

def boundBX11 : Tree := .splitA 887 boundBX10 boundB14
theorem readyBX11 : verify 3976 325 718 775 1000 524 724 boundBX11 = true := by
  rw [boundBX11,verify,readyBX10,readyB14]
  rfl

def boundBX12 : Tree := .splitL 524 boundB1 boundBX11
theorem readyBX12 : verify 3976 325 718 775 1000 325 724 boundBX12 = true := by
  rw [boundBX12,verify,readyB1,readyBX11]
  rfl

def boundBX13 : Tree := .splitA 775 boundB0 boundBX12
theorem readyBX13 : verify 3976 325 718 550 1000 325 724 boundBX13 = true := by
  rw [boundBX13,verify,readyB0,readyBX12]
  rfl

theorem boxB : verify 3976 325 718 550 1000 325 724 boundBX13 = true := readyBX13

end Wits.Gaussian.V14.Outer.Gap.Cross
