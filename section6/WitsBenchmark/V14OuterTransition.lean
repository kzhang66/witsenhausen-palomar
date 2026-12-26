/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterPositions
public import WitsBenchmark.V14OuterExcessIdentity_M
public import WitsBenchmark.V14OuterEdge
public import WitsBenchmark.Switches

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Gap
variable {p : Parameters} {T h : ℝ → ℝ} {c u x θ d a r : ℝ}

theorem near_integrable (ht : Remote.Policy p T h) (alt : Bool) (θ c r : ℝ) :
    IntegrableOn (fun x => (T x-edge alt θ x)^2) (Ioc c r) p.source := by
  have hc : Continuous (edge alt θ) :=
    continuous_iff_continuousAt.mpr fun x => (edge_deriv alt θ x).continuousAt
  have hi : IntegrableOn (fun x => (edge alt θ x)^2) (Ioc c r) p.source :=
    ((hc.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hh := (signal_moment p.source_moment.1 ht.adm).1
  apply ((hh.integrableOn.add hi).const_mul (2:ℝ)).mono'
  · exact ((ht.adm.sig.sub hc.measurable).pow_const 2).aestronglyMeasurable
  filter_upwards with y
  change ‖(T y-edge alt θ y)^2‖ ≤ 2*((T y)^2+(edge alt θ y)^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  linarith only [sq_nonneg (T y+edge alt θ y)]

theorem active_value (h₀ : Lift.Initial p T h c u) (alt : Bool)
    (hθ : |θ-phase| ≤ 0.003) (hc : c ∈ Icc (40.34:ℝ) 40.40)
    (ha : |c-nominal alt θ| ≤ a) (ha' : a ≤ 0.01) (hr : c+0.5 ≤ r)
    (hd : 0 ≤ d) (he : (∫ x in Ioc c r, (T x-edge alt θ x)^2 ∂p.source) < 8e-17*d^2) :
    u ∈ Icc (44.5916-1.39*|θ-phase|-0.045*a-d-0.074*0.5)
      (44.5918+1.39*|θ-phase|+0.045*(0.5+a)+d) := by
  obtain ⟨x,hx,hx'⟩ := discrepancy h₀.scale hc hr hd (near_integrable h₀.policy alt θ c r) he
  have h₁ := h₀.near x ⟨hx.1,by linarith only [hx.2]⟩
  have h₂ := ordered p.Kpos hx.1 h₀.first (h₀.policy.opt x)
  have hx₀ : x ∈ Icc (nominal alt θ-0.01) (nominal alt θ+0.51) :=
    ⟨by linarith only [hx.1,(abs_le.mp ha).1,ha'],by linarith only [hx.2,(abs_le.mp ha).2,ha']⟩
  obtain ⟨m,hm,hh⟩ := edge_linear alt hθ hx₀
  have ha₀ := (abs_nonneg _).trans ha
  have hl := mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp ha).1,hx.1] :
      -a ≤ x-nominal alt θ) hm.1
  have hu := mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp ha).2,hx.2] :
      x-nominal alt θ ≤ 0.5+a) hm.1
  have hw := anchor_range alt hθ
  constructor
  · linarith only [hx.2,hw.1,hh,h₁,hl,mul_le_mul_of_nonneg_right hm.2 ha₀,(abs_lt.mp hx').1]
  · linarith only [hw.2,hh,h₂,hu,mul_le_mul_of_nonneg_right hm.2
      (by linarith : 0 ≤ 0.5+a),(abs_lt.mp hx').2]

theorem first_stop (h₀ : Lift.Initial p T h c u) (hk : p.k^2 = 0.04) (hu : 3.25 ≤ u-c)
    (hx : x ∈ Ioc c 47) : T x-u ∈ Ico (0:ℝ) 0.5 := by
  rcases h₀.dichotomy hk hu (x:=x) ⟨hx.1,by linarith only [hx.2]⟩ with h|h
  · exact h
  exact False.elim (not_le_of_gt h.2.1 hx.2)

theorem to_second (h₀ : Lift.Initial p T h c u) (hk : p.k^2 = 0.04) (hu : 3.25 ≤ u-c)
    (alt : Bool) (hθ : |θ-phase| ≤ 1.76e-7) (ha : |c-nominal alt θ| ≤ 0.00965)
    (he : (∫ x in Ioc c 47, (T x-edge alt θ x)^2 ∂p.source) ≤ (8.7e-10)^2) :
    44.40 < u ∧ ∀ x ∈ Ioc c 48.5, T x-u ∈ Ico (0:ℝ) 0.5 := by
  have hs := cut_first alt hθ ha
  have hc : c ∈ Icc (40.34:ℝ) 40.40 :=
    ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hv := active_value h₀ alt (hθ.trans (by norm_num)) hc ha (by norm_num)
    (by linarith only [hs.2] : c+0.5 ≤ 47) (by norm_num : (0:ℝ) ≤ 0.10)
    (he.trans_lt (by norm_num))
  have hw : 44.40 < u := by linarith only [hv.1,hθ]
  refine ⟨hw,?_⟩
  intro x hx
  rcases h₀.dichotomy hk hu (x:=x) ⟨hx.1,by linarith only [hx.2]⟩ with h|h
  · exact h
  exact False.elim (not_le_of_gt (h.2.2 hc hw.le) hx.2)

theorem conclusion (h₀ : Lift.Initial p T h c u) (hk : p.k^2 = 0.04) (hu : 3.25 ≤ u-c)
    (alt : Bool) (hθ : |θ-phase| ≤ 3.45e-8) (ha : |c-nominal alt θ| ≤ 0.00189)
    (he : (∫ x in Ioc c 48.5, (T x-edge alt θ x)^2 ∂p.source) ≤ (1.70e-10)^2) :
    c ∈ Ioo (40.369:ℝ) 40.382 ∧ u ∈ Ioo (44.49:ℝ) 44.66 ∧
      ∀ x ∈ Ioc c 48.5, T x ∈ Ioo (44.49:ℝ) 45.20 := by
  have hs := cut_second alt hθ ha
  have hc : c ∈ Icc (40.34:ℝ) 40.40 :=
    ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hv := active_value h₀ alt (hθ.trans (by norm_num)) hc ha (by norm_num)
    (by linarith only [hs.2] : c+0.5 ≤ 48.5) (by norm_num : (0:ℝ) ≤ 0.03)
    (he.trans_lt (by norm_num))
  have hw : 44.49 < u := by linarith only [hv.1,hθ]
  have hw' : u < 44.66 := by linarith only [hv.2,hθ]
  refine ⟨hs,⟨hw,hw'⟩,?_⟩
  intro x hx
  rcases h₀.dichotomy hk hu (x:=x) ⟨hx.1,by linarith only [hx.2]⟩ with h|h
  · exact ⟨by linarith only [hw,h.1],by linarith only [hw',h.2]⟩
  exact False.elim (not_le_of_gt (h.2.2 hc (by linarith only [hw])) hx.2)
end Debit

end Wits.Gaussian.V14.Outer
