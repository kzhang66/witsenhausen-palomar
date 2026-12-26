/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBridge
public import WitsBenchmark.PracLocated

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Location Marked
variable {S : Finset ℝ}

theorem consecutive (hs : CompleteCenters S f) (hc : Consecutive S a b) :
    Next f a b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  obtain ⟨ha,ha'⟩ := (hs a).mp h₁
  obtain ⟨hb,hb'⟩ := (hs b).mp h₂
  refine ⟨ha,hb,h₃,?_⟩
  intro x hx h
  rcases le_or_gt b x with hh|hh
  · exact hh
  obtain ⟨h₅,h₆⟩ := abs_le.mp ha'
  obtain ⟨h₇,h₈⟩ := abs_le.mp hb'
  exact h₄ x ((hs x).mpr ⟨hx,abs_le.mpr ⟨by linarith,by linarith⟩⟩) h

theorem location (hl : Located f) (hs : CompleteCenters S f)
    (hr : ∃ c a, Consecutive S c a ∧ c ≤ 4 ∧ 4 < a ∧ a < 11.222 ∧ f a < 0.16) :
    Locations f := by
  obtain ⟨c,a,hc,h₁,h₂,h₃,_⟩ := hr
  refine ⟨⟨c,a,consecutive hs hc,h₁,h₂,h₃⟩,?_,?_⟩
  · exact fun b a hn hb ha => hl.near b a hn ⟨hb,ha⟩
  intro b d hd
  obtain ⟨h₄,h₅,h₆,_⟩ := hl.outside b d hd
  exact ⟨h₄,h₅,h₆⟩

def Count (f : ℝ → ℝ) :=
    ∃ C : Finset ℝ, (∀ x, x ∈ C ↔ Center f x ∧ |x| ≤ 4) ∧ (C.card = 1 ∨ C.card = 2)

theorem count (hs : CompleteCenters S f)
    (hn : (coreSet S).card = 1 ∨ (coreSet S).card = 2) : Count f := by
  refine ⟨coreSet S,?_,hn⟩
  intro x
  rw [coreSet,Finset.mem_filter,hs x]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩⟩

end Wits.Gaussian.V14.Geo
