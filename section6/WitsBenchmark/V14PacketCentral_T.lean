/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PacketAssemble

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.PacketEstimate
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Trace TableBound
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
variable {p : Parameters} {T f : ℝ → ℝ} {a b d e k l m n r t u v w x y z : ℝ}

open Geo
theorem core_radius (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hm : Middle (R (p.fit T)) a l r) (hx : x ∈ Icc l r) :
    let f := R (p.fit T)
    let u := inverseBranch f a x
    |u-a| < 0.170 ∧ 0.93867 < deriv (deriv f) u/2 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let F := inverseBranch (R (p.fit T)) a
  obtain ⟨hf,hw⟩ := valley_data ht hm.arc
  have hs := two_sides ht hp hk hm
  have hv : F x ∈ shell (R (p.fit T)) a l r := mem_image_of_mem F hx
  have hb := (central_sequence hf hs hw hv).2
  have hh : Radius (shell (R (p.fit T)) a l r) a 0.173 :=
    fun _ h => (central_sequence hf hs hw h).1
  have hc : Radius (shell (R (p.fit T)) a l r) a 0.16999 :=
    tighten hf hs hh inner173 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨lt_of_le_of_lt (hc _ hv) (by norm_num),lt_of_lt_of_le (by norm_num) hb⟩


def Regular (f : ℝ → ℝ) (a l r : ℝ) : Prop :=
  ∀ x ∈ Icc l r, let F := inverseBranch f a;
    AnalyticAt ℝ F x ∧ |F x-a| < 0.175 ∧ 0.9294 < deriv (deriv f) (F x)/2 ∧
      0 < deriv F x ∧ deriv F x < 0.042

theorem regular_of_piece (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hm : FullPiece (R (p.fit T)) a l r) : Regular (R (p.fit T)) a l r := by
  intro x hx
  exact ⟨(data ht hm.1 hx).2.2.2.2.1,(lemma_S4_3 ht hp hk hm).1 x hx⟩

def Separated (f : ℝ → ℝ) (a b r : ℝ) : Prop :=
  5.843 < inverseBranch f b r - inverseBranch f a r ∧ 2.7 < r-a ∧ 2.7 < b-r

theorem check_price :
    (0.16:ℝ)+0.04*2.7^2 < 0.04*0.958*(6.193-2.7)^2 := by norm_num
end Wits.Gaussian.V14.PacketEstimate
