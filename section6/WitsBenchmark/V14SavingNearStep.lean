/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingNearArtificial_M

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

def JoinTwo (T f : ℝ → ℝ) (r : ℝ) :=
  r ∈ Icc (12.4:ℝ) 72 → T r-r ∈ Icc (1.5:ℝ) 6.1 →
    f (T r) ≤ 0.24 → 4.2 ≤ T r-leftSignal T r → Incoming.Joins T f r 0.074 0.080 0.396

structure ExteriorTests (T f : ℝ → ℝ) (r a : ℝ) : Prop where
  cap : LimitTest T f a
  reject : ∀ L q, 1.2 < q → q < L → L ≤ goal a (f a) →
    NearConclusion f a L → FirstDeparture f a L q → PassOne T f a q
  improve : ∀ L q, 1.2 < q → q < L → L ≤ goal a (f a) →
    NearConclusion f a L → FirstDeparture f a L q → PassOne T f a q →
    IncomingData T f r a → LastPass T f (a+q)

structure Step (T f : ℝ → ℝ) (a q b : ℝ) : Prop where
  next : Geo.Next f a b
  growth : 4.2 < b-a
  reached : Reach T f a q
  advance : q ∈ Ioo (2.30:ℝ) 5.75
  displacement : T (a+q)-(a+q) ∈ Ico (1.9:ℝ) 5.85
  beyond : 25 ≤ b → 2.5 ≤ T (a+q)-(a+q)
  nextRisk : f (T (a+q)) < 0.22
  incoming : IncomingData T f (a+q) b
  ties : ∀ u, Opt 0.04 f (a+q) u ↔ u=leftSignal T (a+q) ∨ u=T (a+q)
  unique : ∀ y ∈ Icc a b, Tie f y ↔ y=a+q

theorem propagate (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r)
    (ha : a ≤ 41) (hi : IncomingData T (R (p.fit T)) r a)
    (h : ExteriorTests T (R (p.fit T)) r a) :
    ∃ q b, Step T (R (p.fit T)) a q b := by
  obtain ⟨L,q,hq,hq',hm,h₁,h₂⟩ := find_exit ht hs hk hi h.cap
  have hp := h.reject L q hq hq' hm h₁ h₂
  have hL := hm.trans (goal_bounds a _).2
  obtain ⟨hz,hg,hw,hd,_,hn⟩ := exit_unique ht hk hi.center hi.risk.le h₁ hL h₂ hp
  have hy := h.improve L q hq hq' hm h₁ h₂ hp hi
  obtain ⟨b,hb,hprof,_⟩ := hj (a+q)
    ⟨by linarith only [hi.first,hw],by linarith only [ha,hq',hL]⟩
    ⟨by linarith only [hd.1],by linarith only [hd.2]⟩ (by linarith only [hy.price]) hg.le
  have h₀ : 10.134 < b := by linarith only [hi.first,hq,hd.1,hprof.2.2.1]
  obtain ⟨hi',hD⟩ := carry hy hd hprof hb hg h₀
  obtain ⟨h₃,h₄⟩ := consecutive ht hk hi.center hz hi'
  exact ⟨q,b,h₄,h₃,hz,⟨hw,hq'.trans_le hL⟩,hd,hD,hy.price,hi',hn,one_cut hz hi' hn⟩

theorem no_skip (h : Step T f a q b) (hc : Center f x) (hx : a < x) : b ≤ x :=
  h.next.2.2.2 x hc hx

theorem step_unique {q' : ℝ} (h : Step T f a q b) (h' : Step T f a q' c) :
    b=c ∧ q=q' := by
  have hb := Geo.next_unique h.next h'.next
  subst c
  have hy : a+q ∈ Icc a b := by
    constructor
    · linarith only [h.advance.1]
    linarith only [h.incoming.length.1,(limits b).1]
  have eq' := (h'.unique _ hy).mp ((h.unique _ hy).mpr rfl)
  exact ⟨rfl,by linarith only [eq']⟩

end Near
end Wits.Gaussian.V14.Saving
