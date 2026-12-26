/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP58Zero
public import WitsBenchmark.V14CP55GapReal
public import WitsBenchmark.V14CP54Final

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 62000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

open Primal

variable {r a q u : ℝ} {T : ℝ → ℝ}
theorem no_zero (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a ∈ Icc (centerLo 0) (centerHi 0))
    (hb : Bands a (a-r) (centerHi 0) m L β ξ c) (hr : RowCode 0 m L β ξ c)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hq : 1.2 < q) (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i 101 k q (u-(a+q)) (R (p.fit T) u)) (hK : 27 ≤ k)
    (hn : Necessary p false 0 i 101 k m L β ξ c y w) : False := by
  have hg := span700 hp hr (by decide) hK hn
  cases hr with
  | short _ =>
    have hb' : Bands a (a-r) (centerHi 0) ((width 5:ℝ)/40) (span 0 5)
        ((5:ℝ)/40) (shift 5) (pad 5) := by
      norm_num [width,span,shift,pad] at hb ⊢
      exact hb
    have h₀ : (10.125:ℝ) ≤ a := by linarith only [hi.first]
    have hA : a < 20 := ha.2.trans_lt (by norm_num [centerHi,centerLo])
    exact no_short_zero hp hK hg (balanced_of_actual ht hp hk hi ho (by decide) ha hb' hA hm
      hq hu hc hh le_rfl h₀ (by decide : 0 < 7763) (offset_mass hp))
  | medium _ =>
    have hx : Necessary p false 0 i 101 k ((width 7:ℝ)/40) (span 0 7)
        ((7:ℝ)/40) (shift 7) (pad 7) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    exact allS0B7 hp hK hg hx
  | long _ =>
    have hx : Necessary p false 0 i 101 k ((width 10:ℝ)/40) (span 0 10)
        ((10:ℝ)/40) (shift 10) (pad 10) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    exact allS0B10 hp hK hg hx
  | middle _ _ => omega
  | late _ => omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 16000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u L : ℝ}
variable {s i j k : ℕ} {m ℓ β ξ c y w : ℝ}

theorem bottom_interval (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (hA : a < 10.25)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hQ : q < 2.55) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,_,he,hb,hr,hj,_,_,_,_,_,hK,_,hh,hn⟩ :=
    early70 ht hp hk hi (by linarith only [hA]) ho hq hu hm hc hv
  have hJ : j = 101 := by
    have he' := hh.qCell.1
    unfold node at he'
    have h : (j:ℝ) < 102 := by linarith only [he',hQ]
    have hh' : j < 102 := by exact_mod_cast h
    omega

  have hS : (s:ℝ) < 1 := by
    have h := he.1
    unfold centerLo at h
    linarith only [h,hA]
  have hS' : s < 1 := by exact_mod_cast hS
  have hs : s=0 := by omega
  subst j
  subst s
  exact CutBills.no_zero ht hp hk hi ho he hb hr hm hq hu hc hh hK hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
