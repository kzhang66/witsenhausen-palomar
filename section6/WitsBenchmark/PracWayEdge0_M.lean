/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracWayArc

@[expose] public section

/-! ### PracWayEdge0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem arc0 : Arc 1.55 1.748 4.35 3.32 := by
  refine ⟨1.6539,1.4504,0.5654,1.37869,0.91326,1.748,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

theorem arc1 : Arc 1.748 3.32 4.35 3.32 := by
  refine ⟨2.6322,2.0957,0.5745,1.78644,1.19663,2.85,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

end Wits.Gaussian.Local.Low.Probe
end
end

/-! ### PracWayEdge1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem arc2 : Arc 3.32 3.4 4.35 3.32 := by
  refine ⟨2.0721,2.7541,0.5402,2.12325,1.05337,3.32,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

theorem arc3 : Arc 3.4 4.072 3.34 2.96 := by
  refine ⟨1.1345,3.4265,0.5054,2.41929,0.55037,3.4,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

end Wits.Gaussian.Local.Low.Probe
end
end

/-! ### PracWayEdge2 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem arc4 : Arc 4.072 4.373 3.34 2.96 := by
  refine ⟨0.7659,3.7563,0.4898,2.55197,0.35997,4.072,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

theorem arc5 : Arc 4.373 4.6 3.34 2.96 := by
  refine ⟨0.5409,4.0155,0.4782,2.6516,0.2486,4.373,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

end Wits.Gaussian.Local.Low.Probe
end
end

/-! ### PracWayEdge3 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem arc6 : Arc 4.6 4.867 3.34 2.96 := by
  refine ⟨0.3393,4.3309,0.4649,2.76799,0.15216,4.6,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

theorem arc7 : Arc 4.867 5.4 3.34 2.96 := by
  refine ⟨0.1109,4.9917,0.4396,2.99723,0.03554,4.867,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

end Wits.Gaussian.Local.Low.Probe
end
end
