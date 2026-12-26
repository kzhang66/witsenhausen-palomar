/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTieRules
public import WitsBenchmark.V14SavingJoin
public import WitsBenchmark.PracInRow3

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near

structure SecondData (T f : ℝ → ℝ) (r u : ℝ) : Prop where
  right : T r = u
  risk : f u < 0.27
  extent : u-r ∈ Ico (1.9:ℝ) 5.85
  interval : r ∈ Icc (12.4:ℝ) 46.75
  slope : ∀ s ∈ Icc (0:ℝ) (u-r), Saving.A f T r u s ≤ 0.04*0.087*s^2
  grid : ∀ e ∈ Icc (0:ℝ) 1.94, Saving.second (f u) (u-r) e ≤ f (u+e)
  meeting : ∃ b, Center f b ∧ u < b ∧ b-u < 0.096*(u-r)

theorem from_first (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hc : Candidate T (R (p.fit T)) a q u)
    (hf : PassOne T (R (p.fit T)) a q) :
    SecondData T (R (p.fit T)) (a+q) u := by
  obtain ⟨hg,hq,hd,hv⟩ := hf u hc
  have hu := (Saving.trace_after_pass ht hk hc.chosen hd.1 hv).1
  have he : a+q ∈ Icc (12.4:ℝ) 46.75 :=
    ⟨by linarith only [hi.first,hq],by linarith only [ha,ho.upper]⟩
  have hh := Incoming.continuation_row3 ht hp hk (r:=a+q)
    ⟨he.1,by linarith only [he.2]⟩
    (by rw [hu];exact ⟨hd.1,by linarith only [hd.2]⟩)
    (by rw [hu];exact hv.le) (by rw [hu];exact hg.le)
  have hT := (Remote.canonical_policy ht).opt
  rw [hk] at hT
  obtain ⟨b,hb,hb',hw,hs,_,_,hm⟩ := Saving.after_join (actual ht) hT hh hu
    (by linarith only [hd.1]) hd.2
  exact ⟨hu,hv,hd,he,fun s hz => hs s ⟨hz.1,by linarith only [hb',hz.2]⟩,hm,b,hb,hb',hw⟩

end Wits.Gaussian.V14.Geo.OuterTrial
