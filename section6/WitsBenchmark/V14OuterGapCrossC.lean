/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossB7_M
public import WitsBenchmark.V14OuterGapCrossC8_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
def boundCX0 : Tree := .splitA 845 boundC6 boundC7
theorem readyCX0 : verify 4034 400 905 831 859 790 816 boundCX0 = true := by
  rw [boundCX0,verify,readyC6,readyC7]
  rfl

def boundCX1 : Tree := .splitL 790 boundC5 boundCX0
theorem readyCX1 : verify 4034 400 905 831 859 764 816 boundCX1 = true := by
  rw [boundCX1,verify,readyC5,readyCX0]
  rfl

def boundCX2 : Tree := .splitA 866 boundC10 boundC11
theorem readyCX2 : verify 4034 400 905 859 873 803 816 boundCX2 = true := by
  rw [boundCX2,verify,readyC10,readyC11]
  rfl

def boundCX3 : Tree := .splitL 803 boundC9 boundCX2
theorem readyCX3 : verify 4034 400 905 859 873 790 816 boundCX3 = true := by
  rw [boundCX3,verify,readyC9,readyCX2]
  rfl

def boundCX4 : Tree := .splitA 873 boundCX3 boundC12
theorem readyCX4 : verify 4034 400 905 859 887 790 816 boundCX4 = true := by
  rw [boundCX4,verify,readyCX3,readyC12]
  rfl

def boundCX5 : Tree := .splitL 790 boundC8 boundCX4
theorem readyCX5 : verify 4034 400 905 859 887 764 816 boundCX5 = true := by
  rw [boundCX5,verify,readyC8,readyCX4]
  rfl

def boundCX6 : Tree := .splitA 859 boundCX1 boundCX5
theorem readyCX6 : verify 4034 400 905 831 887 764 816 boundCX6 = true := by
  rw [boundCX6,verify,readyCX1,readyCX5]
  rfl

def boundCX7 : Tree := .splitL 764 boundC4 boundCX6
theorem readyCX7 : verify 4034 400 905 831 887 712 816 boundCX7 = true := by
  rw [boundCX7,verify,readyC4,readyCX6]
  rfl

def boundCX8 : Tree := .splitA 831 boundC3 boundCX7
theorem readyCX8 : verify 4034 400 905 775 887 712 816 boundCX8 = true := by
  rw [boundCX8,verify,readyC3,readyCX7]
  rfl

def boundCX9 : Tree := .splitL 712 boundC2 boundCX8
theorem readyCX9 : verify 4034 400 905 775 887 608 816 boundCX9 = true := by
  rw [boundCX9,verify,readyC2,readyCX8]
  rfl

def boundCX10 : Tree := .splitA 887 boundCX9 boundC13
theorem readyCX10 : verify 4034 400 905 775 1000 608 816 boundCX10 = true := by
  rw [boundCX10,verify,readyCX9,readyC13]
  rfl

def boundCX11 : Tree := .splitL 608 boundC1 boundCX10
theorem readyCX11 : verify 4034 400 905 775 1000 400 816 boundCX11 = true := by
  rw [boundCX11,verify,readyC1,readyCX10]
  rfl

def boundCX12 : Tree := .splitA 775 boundC0 boundCX11
theorem readyCX12 : verify 4034 400 905 550 1000 400 816 boundCX12 = true := by
  rw [boundCX12,verify,readyC0,readyCX11]
  rfl

theorem boxC : verify 4034 400 905 550 1000 400 816 boundCX12 = true := readyCX12

end Wits.Gaussian.V14.Outer.Gap.Cross
