/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossA0_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
def boundAX0 : Tree := .splitA 537 boundA3 boundA4
theorem readyAX0 : verify 3976 325 16570 525 550 325 365 boundAX0 = true := by
  rw [boundAX0,verify,readyA3,readyA4]
  rfl

def boundAX1 : Tree := .splitL 365 boundAX0 boundA5
theorem readyAX1 : verify 3976 325 16570 525 550 325 405 boundAX1 = true := by
  rw [boundAX1,verify,readyAX0,readyA5]
  rfl

def boundAX2 : Tree := .splitA 525 boundA2 boundAX1
theorem readyAX2 : verify 3976 325 16570 500 550 325 405 boundAX2 = true := by
  rw [boundAX2,verify,readyA2,readyAX1]
  rfl

def boundAX3 : Tree := .splitL 405 boundAX2 boundA6
theorem readyAX3 : verify 3976 325 16570 500 550 325 485 boundAX3 = true := by
  rw [boundAX3,verify,readyAX2,readyA6]
  rfl

def boundAX4 : Tree := .splitA 500 boundA1 boundAX3
theorem readyAX4 : verify 3976 325 16570 450 550 325 485 boundAX4 = true := by
  rw [boundAX4,verify,readyA1,readyAX3]
  rfl

def boundAX5 : Tree := .splitL 485 boundAX4 boundA7
theorem readyAX5 : verify 3976 325 16570 450 550 325 645 boundAX5 = true := by
  rw [boundAX5,verify,readyAX4,readyA7]
  rfl

def boundAX6 : Tree := .splitA 450 boundA0 boundAX5
theorem readyAX6 : verify 3976 325 16570 350 550 325 645 boundAX6 = true := by
  rw [boundAX6,verify,readyA0,readyAX5]
  rfl

def boundAX7 : Tree := .splitL 645 boundAX6 boundA8
theorem readyAX7 : verify 3976 325 16570 350 550 325 966 boundAX7 = true := by
  rw [boundAX7,verify,readyAX6,readyA8]
  rfl

theorem boxA : verify 3976 325 16570 350 550 325 966 boundAX7 = true := readyAX7

end Wits.Gaussian.V14.Outer.Gap.Cross
