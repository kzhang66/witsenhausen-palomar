/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E17SharpMoment_M

@[expose] public section

/-! ### Main93Ratio -/
section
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

theorem shift_ratio {a p q d c : ℝ} (hd : 0 ≤ d) (ha : a ≤ p - d) (hp : p < q)
    (hc : 1 + c ≤ Real.exp (p*d/25 - d^2/50)) : c ≤ weight a p / weight p q := by
  have h : (1+c)*weight p q ≤ classical.source.real (Ioc (-d+p) (-d+q)) := by
    have he : weight p q = ∫ x in Ioc p q, dens classical (0+x) := by
      simpa only [zero_add] using! Geo.bslide classical 0 p q
    rw [he,Geo.bslide,← integral_const_mul]
    refine setIntegral_mono_on ((Geo.density_int classical 0).const_mul _).integrableOn
      (Geo.density_int classical (-d)).integrableOn measurableSet_Ioc ?_
    intro x hx
    rw [zero_add,add_comm (-d),Geo.shift_density (p:=classical) (by rfl),mul_comm (1+c)]
    apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..)
    refine hc.trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hx.1.le hd]
  have h' := h.trans (measureReal_mono (Ioc_subset_Ioc
    (by linarith only [ha] : a ≤ -d+p) (by linarith only [hd] : -d+q ≤ q)))
  have hap : a ≤ p := by linarith only [hd,ha]
  have hpos : 0 < weight p q := Outer.interval_mass_pos classical hp
  rw [le_div_iff₀ hpos]
  unfold weight at *
  rw [Geo.span classical hp.le,Geo.span classical (hap.trans hp.le)] at h'
  rw [Geo.span classical hap,Geo.span classical hp.le]
  linarith only [h']

theorem pilot_ratio {a p q : ℝ} (hp : 831/80 ≤ p) (ha : 4.569 ≤ p-a)
    (hq : p < q) : 3.39 ≤ weight a p / weight p q := by
  refine shift_ratio (d:=4.569) (by norm_num) (by linarith only [ha]) hq ?_
  have h := lower_exp (x:=p*4.569/25 - 4.569^2/50) 37022607 25000000 4390000
    (by decide) (by norm_num;linarith only [hp]) (by decide +kernel)
  exact le_trans (by norm_num) h

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

/-! ### Main93Row -/
section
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

theorem exp17 : Real.exp 1.7 ≤ 5.56 := by
  have h := lower_exp (x:=-1.7) (-17) 10 180000 (by decide) (by norm_num) (by decide +kernel)
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
  exact h.trans (by norm_num)

theorem exp10 : Real.exp (-10) ≤ 0.00005 := by
  have h := lower_exp (x:=10) 10 1 20000000000 (by decide) (by norm_num) (by decide +kernel)
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  exact le_trans (by norm_num) h

def gapBox : Span := ⟨4.2,4.202⟩
def logFloor (x : ℝ) := min (4.2*(x-4.2/2)) (4.202*(x-4.202/2))
def price (e : ℝ) := Adjacent.share (3.39*e) 1.15 0.9949 * 4.1 - 0.004

theorem price_floor {x e : ℝ} (hx : 1.4 ≤ x) (hx' : x ≤ 3.4)
    (he : 0 ≤ e) (h : e ≤ Real.exp (logFloor x)) (r : ℝ) :
    price e ≤ (faceEdge gapBox ⟨3.39,r⟩ x).lo := by
  have hA : capA x ≤ 1.15 := by
    refine (capA_increases (by linarith) hx').trans ?_
    unfold capA
    rw [show (0.5:ℝ)*3.4=1.7 by norm_num]
    norm_num
    linarith only [exp17]
  have hB : capB (4.202-x) ≤ 0.1 := by
    refine (capB_increases (show 4.202-x ≤ 3.4 by linarith)).trans ?_
    refine (min_le_right _ _).trans ?_
    unfold capD
    rw [max_eq_left (by norm_num : (0:ℝ) ≤ 3.4),show (0.5:ℝ)*3.4=1.7 by norm_num]
    norm_num
    linarith only [exp17]
  have h₀ : capB 0 ≤ 0.003 := by
    refine (min_le_right _ _).trans ?_
    norm_num [capD]
  have h₁ : 8*cab 4.202*Real.exp (-4.2*(x+1.65))/0.9949 ≤ 0.001 := by
    have hf := (Real.exp_le_exp.mpr (show -4.2*(x+1.65) ≤ -10 by linarith)).trans exp10
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf
      (by norm_num [cab] : (0:ℝ) ≤ 8*cab 4.202)) (by norm_num : (0:ℝ) ≤ 0.9949)) (by norm_num [cab])
  have h₂ : 0 < capA x := by
    have h₃ := Real.add_one_le_exp (0.5*x)
    unfold capA
    have : 0 ≤ Real.exp (0.5*x)-1-0.5*x := by linarith
    positivity
  have hs := share_bounds (show 0 ≤ 3.39*e by positivity)
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3.39)) h₂ hA
    (by norm_num : (0:ℝ) < 0.9949) le_rfl
  have hs' : 0 ≤ Adjacent.share (3.39*e) 1.15 0.9949 := by unfold Adjacent.share; positivity
  have hw := mul_le_mul hs (show 4.1 ≤ 4.2-capB (4.202-x) by linarith) (by norm_num) (hs'.trans hs)
  rw [faceEdge,if_pos (show x ≤ gapBox.lo+1.65 by change x ≤ 4.2+1.65;linarith)]
  refine le_trans ?_ (le_max_left _ _)
  change price e ≤ Adjacent.share (3.39*Real.exp (logFloor x)) (capA x) 0.9949 *
    (4.2-capB (4.202-x)) - capB 0 - 8*cab 4.202*Real.exp (-4.2*(x+1.65))/0.9949
  unfold price
  linarith only [hw,h₀,h₁]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end
