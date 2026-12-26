/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterNominalStart
public import WitsBenchmark.V14OuterTangent

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Local13
variable {θ x : ℝ}

theorem chart_deriv (alt : Bool) (θ x : ℝ) :
    HasDerivAt (chart alt θ) (2/(49.4-nominal alt θ)) x := by
  refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).sub_const (nominal alt θ)).const_mul 2).div_const
    (49.4-nominal alt θ)).sub_const 1) (Eq.symm ?_)
  ring

theorem chart_range (alt : Bool) (ht : |θ-phase| ≤ 0.003)
    (hx : x ∈ Icc (nominal alt θ-0.01) (nominal alt θ+0.51)) :
    |chart alt θ x| ≤ zaxis.value := by
  have hs := nominal_range alt ht
  have hb : 0 < 49.4-nominal alt θ := by linarith only [hs.2]
  rw [chart,abs_le,show zaxis.value = 1.01 by norm_num [zaxis,Axis.value],
    le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hb,div_le_iff₀ hb]
  constructor <;> linarith only [hx.1,hx.2,hs.2]

theorem edge_deriv (alt : Bool) (θ x : ℝ) :
    HasDerivAt (edge alt θ) (grad (argument θ) (if alt then chart alt θ x else -chart alt θ x)
      0 (terminal alt) * (2/(49.4-nominal alt θ))) x := by
  cases alt
  · have h := ((diff (argument θ) (-chart false θ x) 0 (terminal false)).comp x
      (chart_deriv false θ x).neg).neg
    rw [mul_neg,neg_neg] at h
    exact h
  exact (diff (argument θ) (chart true θ x) 0 (terminal true)).comp x (chart_deriv true θ x)

theorem edge_slope (alt : Bool) (ht : |θ-phase| ≤ 0.003)
    (hx : x ∈ Icc (nominal alt θ-0.01) (nominal alt θ+0.51)) :
    deriv (edge alt θ) x ∈ Ioo (0.025:ℝ) 0.045 := by
  have hz : |if alt then chart alt θ x else -chart alt θ x| ≤ zaxis.value := by
    split <;> simpa using chart_range alt ht hx
  have hh := terminal_grad alt (small_argument ht) hz
  have hs := nominal_range alt ht
  have hb : 0 < 49.4-nominal alt θ := by linarith only [hs.2]
  rw [(edge_deriv alt θ x).deriv,←mul_div_assoc,mem_Ioo,lt_div_iff₀ hb,div_lt_iff₀ hb]
  constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2]

theorem edge_linear (alt : Bool) (ht : |θ-phase| ≤ 0.003)
    (hx : x ∈ Icc (nominal alt θ-0.01) (nominal alt θ+0.51)) :
    ∃ m ∈ Icc (0:ℝ) 0.045, edge alt θ x - edge alt θ (nominal alt θ) =
      m*(x-nominal alt θ) := by
  let n := nominal alt θ
  let B := Icc (n-0.01) (n+0.51)
  have he : n ∈ B := ⟨by linarith,by linarith⟩
  have hh (a b : ℝ) (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) :
      ∃ m ∈ Icc (0:ℝ) 0.045, edge alt θ b - edge alt θ a = m*(b-a) := by
    obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope (edge alt θ) (deriv (edge alt θ)) hab
      (fun y _ => (edge_deriv alt θ y).continuousAt.continuousWithinAt)
      (fun y _ => (edge_deriv alt θ y).differentiableAt.hasDerivAt)
    have hs := edge_slope alt ht (show z ∈ B from
      ⟨ha.1.trans hz.1.le,hz.2.le.trans hb.2⟩)
    exact ⟨_,⟨(by linarith only [hs.1]),hs.2.le⟩,((eq_div_iff (sub_pos.mpr hab).ne').mp hd).symm⟩
  rcases lt_trichotomy n x with hl|hl|hl
  · exact hh n x he hx hl
  · refine ⟨0,by norm_num,?_⟩
    rw [show nominal alt θ = x from hl];ring
  obtain ⟨m,hm,hv⟩ := hh x n hx he hl
  refine ⟨m,hm,?_⟩
  unfold n at hv
  linarith only [hv]
end Debit

end Wits.Gaussian.V14.Outer
