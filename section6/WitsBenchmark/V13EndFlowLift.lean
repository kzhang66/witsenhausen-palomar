/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowBilinear

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem gram_lift (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, left (C i) a < right (C i) a)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) {B e : ℝ}
    (hb : ∀ θ ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) θ, B ≤ gram C f K θ a)
    (he : ∀ θ ∈ Icc (0:ℝ) 1, -e ≤ trial C f K θ 0) :
    B-e ≤ fitted C f K 1-fitted C f K 0 := by
  refine lift (H:=fun r => trial C f K r r)
    (fun r hr => diagonal h hf hp (hs r hr) K) ?_
  intro r hr
  have hu := slope_gives_increment hr.1
    (G:=fun a => 2*gram C f K r a) (m:=2*B)
    (fun a ha => derivative_trial h hf hp (hs a ⟨ha.1,ha.2.trans hr.2⟩) hc K r)
    (fun a ha => mul_le_mul_of_nonneg_left (hb r hr a ha) (by norm_num))
  linarith [he r hr]

theorem two_time_bound {U : ℝ → ℝ → ℝ} {B : ℝ}
    (hi : ∀ θ ∈ Icc (0:ℝ) 1, IntervalIntegrable (U θ) volume 0 θ)
    (hi' : IntervalIntegrable (fun θ => ∫ a in (0:ℝ)..θ, U θ a) volume 0 1)
    (hb : ∀ θ ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) θ, B ≤ U θ a) :
    B ≤ 2*(∫ θ in (0:ℝ)..1, ∫ a in (0:ℝ)..θ, U θ a) := by
  have hn (θ) (hθ : θ ∈ Icc (0:ℝ) 1) : θ*B ≤ ∫ a in (0:ℝ)..θ, U θ a := by
    have he := intervalIntegral.integral_mono_on hθ.1 intervalIntegrable_const
      (hi θ hθ) (hb θ hθ)
    simpa using he
  have hd (x : ℝ) : HasDerivAt (fun r => r^2*B/2) (x*B) x := by
    convert (((hasDerivAt_id' x).pow 2).mul_const B).div_const 2 using 1
    ring
  have hh : IntervalIntegrable (fun θ => θ*B) volume (0:ℝ) 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have h₀ := intervalIntegral.integral_mono_on zero_le_one hh hi' hn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hh] at h₀
  linarith

end Wits.Gaussian.V13.Flow
