/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingEntry
public import WitsBenchmark.V14GeoSuccessor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

def maxLength (a : ℝ) :=
  if a ≤ 20 then (4.78:ℝ) else if a ≤ 26 then 5.1 else if a ≤ 34 then 5.65 else 6.1

def minLength (a : ℝ) := if a < 25 then (1.9:ℝ) else 2.5

def boundSlope (a : ℝ) := if a < 20 then (0.093:ℝ) else 0.074

theorem limits_monotone : Monotone maxLength := by
  intro a b hab
  unfold maxLength
  split_ifs <;> linarith

theorem limits (a : ℝ) :
    1.9 ≤ minLength a ∧ maxLength a ≤ 6.1 ∧ boundSlope a ≤ 0.093 ∧ 0 < boundSlope a := by
  unfold minLength maxLength boundSlope
  split_ifs <;> norm_num

structure IncomingData (T f : ℝ → ℝ) (r a : ℝ) : Prop where
  center : Center f a
  first : 10.134 < a
  length : a-r ∈ Icc (minLength a) (maxLength a)
  jump : 4.2 < T r-leftSignal T r
  traceRisk : f (T r) < 0.24
  risk : f a < 0.22
  offset : a-T r ∈ Ioo (0:ℝ) 0.46
  profile : ∃ β, TraceProfile f r (T r) a (boundSlope a) β

theorem base_step (h : Entered f T a b r) (hb : 10.134 < b) (hs : b < 19.70) :
    IncomingData T f r b := by
  obtain ⟨_,hd,hg,hv,hw,hr,hl,hp⟩ := h
  refine ⟨hp.1,hb,?_,by linarith only [hg],hv,hr,
    ⟨by linarith only [hp.2.2.1],by linarith only [hw,hd.2]⟩,0.103,?_⟩
  · simp only [minLength,maxLength,if_pos (show b<25 by linarith),
      if_pos (show b≤20 by linarith)]
    exact Ioo_subset_Icc_self hl
  · rw [boundSlope,if_pos (by linarith)]
    exact hp

structure LastPass (T f : ℝ → ℝ) (r : ℝ) : Prop where
  price : f (T r) < 0.22
  segment : ∃ R D : ℝ, R ≤ r ∧ r ≤ R+0.275 ∧ D ≤ T r-r ∧ T r-r ≤ D+0.025 ∧
    (D < 2.5 → R+D+0.81 < 25) ∧ 1.08*(D+0.025) < maxLength (R+D)

theorem bounds_after (h : LastPass T f r) (hd : T r-r ∈ Ico (1.9:ℝ) 5.85)
    (hp : TraceProfile f r (T r) b 0.074 0.080) :
    f b < 0.22 ∧ b-r ∈ Icc (minLength b) (maxLength b) ∧ (25 ≤ b → 2.5 ≤ T r-r) := by
  obtain ⟨hv,R,D,hR,hR',hD,hD',ht,hb⟩ := h
  obtain ⟨_,_,hu,hp',_,_,_,_,hw⟩ := hp
  rw [div_lt_iff₀ (by linarith only [hd.1] : 0 < T r-r)] at hw
  have hf : 25 ≤ b → 2.5 ≤ T r-r := by
    intro h₀
    by_contra! hn
    linarith only [ht (hD.trans_lt hn),h₀,hD',hw,hR',hn]
  have hm := limits_monotone (show R+D ≤ b by linarith only [hu,hD,hR])
  refine ⟨hp'.trans hv,⟨?_,by linarith only [hw,hD',hb,hm]⟩,hf⟩
  rw [minLength]
  split
  · linarith only [hd.1,hu]
  · rename_i hh
    linarith only [hf (le_of_not_gt hh),hu]

end Near
end Wits.Gaussian.V14.Saving
