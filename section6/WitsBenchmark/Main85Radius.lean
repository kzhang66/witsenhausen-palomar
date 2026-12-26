/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main85Offset

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f : ℝ → ℝ} {a b x y z : ℝ}

theorem inverse_fixed (ht : T ∈ p.canonical) (hc : Center (R (p.fit T)) a)
    (h : BranchData (R (p.fit T)) a a) : inverseBranch (R (p.fit T)) a a = a := by
  have h₁ := (actual ht).minimal hc h.2.1
  have h₂ := h.1 a
  unfold row at h₂
  by_contra hn
  linarith only [h₁,h₂,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

theorem mean_radius (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (w : CentralArc S T f x a y p) (hf : inverseBranch f a a = a) :
    a-0.042*(a-x) < arcMean p S x y ∧ arcMean p S x y < a+0.042*(y-a) := by
  obtain ⟨hx,hy⟩ := w.order
  have h := arc_mean_inside ht he (hx.trans hy) (fun _ h => gentle_arc w h)
  rw [w.endpoints.1,w.endpoints.2] at h
  have l := (w.growth x a le_rfl hx hy.le).2
  have r := (w.growth a y hx.le hy le_rfl).2
  constructor <;> linarith only [l,r,hf,h.1,h.2]

/-- Both traces are included by using the branch value at the endpoint. -/
theorem risk_on_arc (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (w : CentralArc S T (R (p.fit T)) x a y p)
    (hl : a-x ≤ 4.15) (hr : y-a ≤ 4.15) (hc : R (p.fit T) a < 0.16)
    (hz : z ∈ Icc x y) :
    R (p.fit T) (inverseBranch (R (p.fit T)) a z) < 0.219 := by
  let F := inverseBranch (R (p.fit T)) a
  have h : Opt 0.04 (R (p.fit T)) z (F z) := by
    rw [← show p.k^2=0.04 by rw [hk];norm_num]
    rcases hz.1.eq_or_lt with h|h
    · subst z
      unfold F
      rw [← w.endpoints.1]
      exact (extreme_choices ht x).2.1
    rcases hz.2.eq_or_lt with h'|h'
    · subst z
      unfold F
      rw [← w.endpoints.2]
      exact (extreme_choices ht y).1.1
    unfold F
    rw [← (w.interior z ⟨h,h'⟩).1]
    exact (extreme_choices ht z).2.1
  have h₁ := h a
  unfold row at h₁
  have hz' : |z-a| ≤ 4.15 := abs_le.mpr
    ⟨by linarith only [hl,hz.1],by linarith only [hr,hz.2]⟩
  have hu : |F z-a| < 0.175 := (w.regular z hz).2.1
  have hb := mul_le_mul hz' hu.le (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hb
  change R (p.fit T) (F z) < _
  linarith only [h₁,hc,(abs_le.mp hb).2,sq_nonneg (F z-a)]

end Wits.Gaussian.V14.Staircase.Central77
