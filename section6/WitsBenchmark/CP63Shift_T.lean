/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP63Physical_T
public import WitsBenchmark.CP62Trial
public import WitsBenchmark.CP63BandGrid

@[expose] public section

/-! At each physical successor, bound both far tails by an integrated
multiple of the posterior denominator. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T h f g : ℝ → ℝ} {r a c μ : ℝ}

theorem charge_left (hv : Measurable T) (hm : 3e-11 ≤ Source.mass p a c)
    (hw : ∀ t < r, T t-μ ≤ -14.70) :
    Paid p T μ 0.15 (0.9994*Source.mass p a c) 0.0001 (Iic r) := by
  refine charge (a:=-7) (M:=1e-19) _ hv (by linarith only [hm]) (by norm_num) (by norm_num) ?_ ?_
  · have ht : (p.source.restrict (Iic r)).real univ ≤ 1 :=
      le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _))
        (show p.source.real univ ≤ 1 by simp)
    linarith only [hm,ht]
  have hn : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hn] with t ht htr
  exact trial_C (hw _ (lt_of_le_of_ne ht htr))

theorem charge_right (hv : Measurable T)
    (hm : 3401*Q p c ≤ Source.mass p a c)
    (hw : ∀ t > c, 6.9 ≤ T t-μ) :
    Paid p T μ 0.15 (0.9994*Source.mass p a c) 0.0035 (Ioi c) := by
  refine charge (a:=3.45) (M:=0.04) _ hv (by linarith only [hm,Q_pos p c]) (by norm_num)
    (by norm_num) ?_ ?_
  · rw [show (p.source.restrict (Ioi c)).real univ = Q p c by simp [Measure.real,Q]]
    linarith only [hm,Q_pos p c]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact trial_D (hw _ ht)

theorem PairData.query (hd : PairData p T f g r a c)
    (ht : Remote.Policy p T h)
    (hm : 3401*Q p c ≤ Source.mass p a c)
    (hl : ∀ t < r, T t-intervalMean p f a c ≤ -14.70)
    (hr : ∀ t > c, 6.9 ≤ T t-intervalMean p f a c) :
    R h (intervalMean p f a c+0.15) ≤ 0.13 := by
  have hm' := query_mass hd.sig hd.place hd.len.1.le
  have hc := charge_left hd.mt hm' hl
  have hp := charge_right hd.mt hm hr
  have hu := risk_from_shares ht (hd.prior.trans hd.next) (by linarith only [hm'] :
    0 < 0.9994*Source.mass p a c) hc hp trialBand_integrable hd.control
  refine hu.trans ?_
  have hv : (∫ z, trialBand z ^ 2 ∂noise) ≤ 0.1264 := trialBand_upper
  linarith only [hv]

end Wits.Gaussian.V14.Outer.Debit.Late
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
