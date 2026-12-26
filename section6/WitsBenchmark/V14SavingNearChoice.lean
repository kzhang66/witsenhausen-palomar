/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingNearWindow
public import WitsBenchmark.V14SavingCone_M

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

structure Candidate (T f : ℝ → ℝ) (a q u : ℝ) : Prop where
  chosen : Opt 0.04 f (a+q) u
  spread : 2.55 < u-a
  low : f a+0.032*q^2 ≤ f u+0.04*(u-(a+q))^2
  high : f u+0.04*(u-(a+q))^2 ≤ f a+0.04*q^2
  gap : u-a-rate q*q ≤ u-leftSignal T (a+q)

theorem outercell (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (h : NearConclusion (R (p.fit T)) a L)
    (hc : FirstDeparture (R (p.fit T)) a L q)
    (hu : Opt 0.04 (R (p.fit T)) (a+q) u) (hne : u ≠ leftSignal T (a+q)) :
    Candidate T (R (p.fit T)) a q u := by
  obtain ⟨hl,_,h₁,_,_⟩ := departure_signals ht hk hc
  have hq : q ∈ Icc 0 L := ⟨by linarith only [hc.1.1],hc.1.2⟩
  have hm := h.2.1 q hq _ hl h₁
  have h₂ := h.1 q hq u hu
  have h₃ := departure_bill ht ha h hc q ⟨hq.1,le_rfl⟩ u hu
  have h₄ := hu a
  unfold row at h₃ h₄
  refine ⟨hu,h₂.resolve_left (fun hv => hne (same_small ht ha hr h hq hu hl hv h₁)),
    by linarith only [h₃],by linarith only [h₄],?_⟩
  unfold rate
  split
  · rename_i hq'
    linarith only [hm.2 ⟨by linarith only [hc.1.1],hq'⟩]
  linarith only [hm.1]

def PassOne (T f : ℝ → ℝ) (a q : ℝ) :=
  ∀ u, Candidate T f a q u →
    4.2 < u-leftSignal T (a+q) ∧ 2.30 < q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.85 ∧ f u < 0.27

theorem exit_unique (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (h : NearConclusion (R (p.fit T)) a L) (hL : L ≤ 5.75)
    (hc : FirstDeparture (R (p.fit T)) a L q)
    (hp : PassOne T (R (p.fit T)) a q) :
    let r := a+q
    let f := R (p.fit T)
    Reach T f a q ∧ 4.2 < T r-leftSignal T r ∧ 2.30 < q ∧
      T r-r ∈ Ico (1.9:ℝ) 5.85 ∧ f (T r) < 0.27 ∧
      ∀ u, Opt 0.04 f r u ↔ u=leftSignal T r ∨ u=T r := by
  obtain ⟨hl,hu,h₁,_,h₂⟩ := departure_signals ht hk hc
  have how {w : ℝ} (hw : Opt 0.04 (R (p.fit T)) (a+q) w) (hn : w ≠ leftSignal T (a+q)) :=
    outercell ht hk ha hr h hc hw hn
  obtain ⟨hg,hq,hd,hv⟩ := hp _ (how hu (by linarith only [h₂]))
  refine ⟨keep ht hk ha hr h (by linarith only [hq]) hL hc.1.2 hc.2.2.1 h₁,hg,hq,hd,hv,?_⟩
  intro v
  refine ⟨fun hv' => or_iff_not_imp_left.mpr (fun hn => ?_),?_⟩
  · obtain ⟨_,_,hw,hr'⟩ := hp _ (how hv' hn)
    exact (trace_after_pass ht hk hv' hw.1 hr').1.symm
  rintro (rfl|rfl)
  · exact hl
  · exact hu

end Near
end Wits.Gaussian.V14.Saving
