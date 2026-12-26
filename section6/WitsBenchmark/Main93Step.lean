/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main93Ratio_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false

variable {Φ : Measure ℝ} {g r : ℝ}

def acc (Φ : Measure ℝ) (x : ℝ) := ∫ z in Ioc 0 x, posPost Φ z ∂noise

theorem step (hf : facingPacket Φ g r) (hg : gapBox.has g) (hr : 3.39 ≤ r)
    {x y a : ℝ} (b e d : ℝ) (h : a ≤ acc Φ x)
    (hx : 1.4 ≤ x) (hy : y ≤ 3.4) (hxy : x ≤ y)
    (he : e ≤ Real.exp (logFloor x)) (hd : d ≤ Real.exp (-(y^2/2)))
    (he' : 0 ≤ e) (hd' : 0 ≤ d) (hp : 0 ≤ price e)
    (hb : b ≤ a + (0.398*((y-x)*d))*(price e)^2) :
    b ≤ acc Φ y := by
  letI := hf.1
  have hx' : 0 ≤ x := by linarith
  have hs := (face_covered hf hg (by norm_num [gapBox])
    (show (Span.mk 3.39 r).has r from ⟨hr,le_rfl⟩)
    (by norm_num) hx').2.1
  have hc := (price_floor hx (hxy.trans hy) he' he r).trans hs
  have h₁ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (sub_nonneg.mpr hxy)) (by norm_num : (0:ℝ) ≤ 0.398)).trans (lower_noise hx' hxy)
  have h₂ := (mul_le_mul h₁ (pow_le_pow_left₀ hp hc 2) (sq_nonneg _) measureReal_nonneg).trans
    (rectangles Φ x y).1
  have hi := paid_integrable hf.2.1
  unfold acc
  rw [← Ioc_union_Ioc_eq_Ioc hx' hxy,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hi.integrableOn hi.integrableOn]
  exact hb.trans (add_le_add h h₂)

theorem capped (hf : facingPacket Φ g r) (x : ℝ) : acc Φ x ≤ halfPaid Φ := by
  letI := hf.1
  exact setIntegral_mono_set (paid_integrable hf.2.1).integrableOn
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun _ h => h.1))
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
