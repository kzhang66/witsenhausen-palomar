/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP56StripReal
public import WitsBenchmark.BWCP58Wide1
public import WitsBenchmark.BWCP58Wide5
public import WitsBenchmark.BWCP58Wide6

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
theorem no_wide (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 1 ≤ s) (hS : s ≤ 6)
    (hk : 27 ≤ k) (hn : Necessary p false s i 101 k m L β ξ c y w) : False := by
  have hg := span700 hp hr (by omega) hk hn
  · cases hr with
    | short _ =>
      have hc : Necessary p false s i 101 k ((width 5:ℝ)/40) (span s 5)
          ((5:ℝ)/40) (shift 5) (pad 5) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      interval_cases s
      · exact allS1B5 hp hk hg hc
      · exact allS2B5 hp hk hg hc
      · exact allS3B5 hp hk hg hc
      · exact allS4B5 hp hk hg hc
      · exact allS5B5 hp hk hg hc
      · exact allS6B5 hp hk hg hc
    | medium _ =>
      have hc : Necessary p false s i 101 k ((width 7:ℝ)/40) (span s 7)
          ((7:ℝ)/40) (shift 7) (pad 7) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      interval_cases s
      · exact allS1B7 hp hk hg hc
      · exact allS2B7 hp hk hg hc
      · exact allS3B7 hp hk hg hc
      · exact allS4B7 hp hk hg hc
      · exact allS5B7 hp hk hg hc
      · exact allS6B7 hp hk hg hc
    | long _ =>
      have hc : Necessary p false s i 101 k ((width 10:ℝ)/40) (span s 10)
          ((10:ℝ)/40) (shift 10) (pad 10) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      interval_cases s
      · exact allS1B10 hp hk hg hc
      · exact allS2B10 hp hk hg hc
      · exact allS3B10 hp hk hg hc
      · exact allS4B10 hp hk hg hc
      · exact allS5B10 hp hk hg hc
      · exact allS6B10 hp hk hg hc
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

theorem wider_interval (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : 10.25 < a) (hA : a < 11.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hQ : q < 2.55) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,_,he,_,hr,hj,_,_,_,_,_,hK,_,hh,hn⟩ :=
    early78 ht hp hk hi (by linarith only [hA]) ho hq hu hm hc hv
  have hJ : j = 101 := by
    have he' := hh.qCell.1
    unfold node at he'
    have h : (j:ℝ) < 102 := by linarith only [he',hQ]
    have hh' : j < 102 := by exact_mod_cast h
    omega
  obtain ⟨hl,hu'⟩ := he
  unfold centerHi centerLo at hu'
  unfold centerLo at hl
  have hs : (0:ℝ) < s := by linarith only [ha,hu']
  have hS : (s:ℝ) < 7 := by linarith only [hl,hA]
  have hs' : 0 < s := by exact_mod_cast hs
  have hS' : s < 7 := by exact_mod_cast hS
  subst j
  exact CutBills.no_wide hp hr (by omega) (by omega) hK hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
