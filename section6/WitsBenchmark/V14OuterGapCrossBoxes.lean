/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossVerify
public import WitsBenchmark.V14OuterGapCrossA
public import WitsBenchmark.V14OuterGapCrossB
public import WitsBenchmark.V14OuterGapCrossC

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross
variable {p : Parameters} {r s d v : ℝ} {T : ℝ → ℝ}

theorem marginA (hp : p.σ = 5) (hr : 39.76 ≤ r) (hs : s ∈ Icc (3.25:ℝ) 9.66)
    (hd : d ∈ Icc (3.5:ℝ) 5.5) (h : Before p T r (r+s) v (d-0.5)) :
    upper s 3.25 d + 1.6570 < R (post (p.source.map T)) v := by
  apply lt_of_eq_of_lt _ (full hp (by linarith only [hs.1]) (by linarith only [hr])
    (by norm_num [tick];linarith only [hr])
    (by constructor <;> norm_num [tick] <;> linarith only [hs.1,hs.2])
    h (by constructor <;> norm_num [tick] <;> linarith only [hd.1,hd.2]) boxA)
  norm_num [tick]

theorem marginB (hp : p.σ = 5) (hr : 39.76 ≤ r) (hs : s ∈ Icc (3.25:ℝ) 7.24)
    (hd : d ∈ Icc (5.5:ℝ) 10) (h : Before p T r (r+s) v (d-0.5)) :
    upper s 3.25 d + 0.0718 < R (post (p.source.map T)) v := by
  apply lt_of_eq_of_lt _ (full hp (by linarith only [hs.1]) (by linarith only [hr])
    (by norm_num [tick];linarith only [hr])
    (by constructor <;> norm_num [tick] <;> linarith only [hs.1,hs.2])
    h (by constructor <;> norm_num [tick] <;> linarith only [hd.1,hd.2]) boxB)
  norm_num [tick]

theorem marginC (hp : p.σ = 5) (hr : 40.34 ≤ r) (hs : s ∈ Icc (4:ℝ) 8.16)
    (hd : d ∈ Icc (5.5:ℝ) 10) (h : Before p T r (r+s) v (d-0.5)) :
    upper s 4 d + 0.0905 < R (post (p.source.map T)) v := by
  apply lt_of_eq_of_lt _ (full hp (by linarith only [hs.1]) (by linarith only [hr])
    (by norm_num [tick];linarith only [hr])
    (by constructor <;> norm_num [tick] <;> linarith only [hs.1,hs.2])
    h (by constructor <;> norm_num [tick] <;> linarith only [hd.1,hd.2]) boxC)
  norm_num [tick]

end Cross
end Gap

end Wits.Gaussian.V14.Outer
