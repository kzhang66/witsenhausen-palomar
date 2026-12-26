/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreIntegrate
public import WitsBenchmark.V14BridgeCoreTable
public import WitsBenchmark.V14BridgeCoreIncumbent

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference Grid
set_option maxHeartbeats 4000000
set_option maxRecDepth 2800
variable {T : ℝ → ℝ} {v r c u : ℝ}

theorem short_4905 (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (ht : Incumbent (classical.fit T)) (hr : r ≤ 49.05)
    (hmass : Ratio r 1750000) : 52.63 < v := by
  have hv : 49.99 ≤ v := by linarith only [hs.anchor.1,e.high]
  by_contra! hend
  by_cases h5150 : v ≤ 51.5
  · have ha := risk_bound hm hs hb e hmass grid4905_4999 (by decide) (by decide)
      (by push_cast; linarith only [hv]) (by push_cast; linarith only [h5150])
    exact impossible (y:=49.99) e ht hr (by linarith only [hv]) (by norm_num) ha (by norm_num)
  by_cases h5210 : v ≤ 52.1
  · have ha := risk_bound hm hs hb e hmass grid4905_5150 (by decide) (by decide)
      (by push_cast; linarith only [h5150]) (by push_cast; linarith only [h5210])
    exact impossible (y:=51.5) e ht hr (by linarith only [h5150]) (by norm_num) ha (by norm_num)
  by_cases h5235 : v ≤ 52.35
  · have ha := risk_bound hm hs hb e hmass grid4905_5210 (by decide) (by decide)
      (by push_cast; linarith only [h5210]) (by push_cast; linarith only [h5235])
    exact impossible (y:=52.1) e ht hr (by linarith only [h5210]) (by norm_num) ha (by norm_num)
  by_cases h5255 : v ≤ 52.55
  · have ha := risk_bound hm hs hb e hmass grid4905_5235 (by decide) (by decide)
      (by push_cast; linarith only [h5235]) (by push_cast; linarith only [h5255])
    exact impossible (y:=52.35) e ht hr (by linarith only [h5235]) (by norm_num) ha (by norm_num)
  · have ha := risk_bound hm hs hb e hmass grid4905_5255 (by decide) (by decide)
      (by push_cast; linarith only [h5255]) (by push_cast; linarith only [hend])
    exact impossible (y:=52.55) e ht hr (by linarith only [h5255]) (by norm_num) ha (by norm_num)

theorem short_4940 (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (ht : Incumbent (classical.fit T)) (hr : r ≤ 49.4)
    (hmass : Ratio r 5200000) : 52.63 < v := by
  have hv : 49.99 ≤ v := by linarith only [hs.anchor.1,e.high]
  by_contra! hend
  by_cases h5150 : v ≤ 51.5
  · have ha := risk_bound hm hs hb e hmass grid4940_4999 (by decide) (by decide)
      (by push_cast; linarith only [hv]) (by push_cast; linarith only [h5150])
    exact impossible (y:=49.99) e ht hr (by linarith only [hv]) (by norm_num) ha (by norm_num)
  by_cases h5210 : v ≤ 52.1
  · have ha := risk_bound hm hs hb e hmass grid4940_5150 (by decide) (by decide)
      (by push_cast; linarith only [h5150]) (by push_cast; linarith only [h5210])
    exact impossible (y:=51.5) e ht hr (by linarith only [h5150]) (by norm_num) ha (by norm_num)
  by_cases h5235 : v ≤ 52.35
  · have ha := risk_bound hm hs hb e hmass grid4940_5210 (by decide) (by decide)
      (by push_cast; linarith only [h5210]) (by push_cast; linarith only [h5235])
    exact impossible (y:=52.1) e ht hr (by linarith only [h5210]) (by norm_num) ha (by norm_num)
  by_cases h5255 : v ≤ 52.55
  · have ha := risk_bound hm hs hb e hmass grid4940_5235 (by decide) (by decide)
      (by push_cast; linarith only [h5235]) (by push_cast; linarith only [h5255])
    exact impossible (y:=52.35) e ht hr (by linarith only [h5235]) (by norm_num) ha (by norm_num)
  · have ha := risk_bound hm hs hb e hmass grid4940_5255 (by decide) (by decide)
      (by push_cast; linarith only [h5255]) (by push_cast; linarith only [hend])
    exact impossible (y:=52.55) e ht hr (by linarith only [h5255]) (by norm_num) ha (by norm_num)

/-- No smoothness, small packet variance or moment enclosure is
    assumed for the continuation beyond the first exit. -/
theorem long_only (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (ht : Incumbent (classical.fit T)) :
    52.63 < v ∧ 3.23 < v-r ∧ v-r < 4.9 := by
  have hv : 52.63 < v := by
    rcases le_total r 49.05 with h|h
    · exact short_4905 hm hs hb e ht h (ratio_lo e.where_at.1)
    · exact short_4940 hm hs hb e ht e.where_at.2.le (ratio_hi h)
  exact ⟨hv,by linarith only [hv,e.where_at.2],effort_cap e ht⟩

end Wits.Gaussian.V14.Inward.Reach
