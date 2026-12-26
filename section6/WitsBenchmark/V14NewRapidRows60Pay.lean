/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Raised
public import WitsBenchmark.V14NewRapidRows60FromGate

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

def readQuote (q : Quote) : Gain.Quote := ⟨q.m,q.k,q.j,q.l,q.p,q.cut,q.idx,q.tr,q.w⟩

def readBand (b : Early.Band) : Gain.Early.Band := ⟨b.L,b.K,b.P,b.Q,b.B⟩

/-- The numerical checks have identical meaning after transport to the original types. -/
theorem paid_iff (b : Early.Band) : Early.Paid b ↔ Gain.Early.Paid (readBand b) := Iff.rfl
theorem raised_iff (b : Early.Band) : Early.Raised b ↔ Gain.Early.Rows60Extras.Raised (readBand b) := Iff.rfl
theorem region_iff (b : Early.Band) (q : Quote) (K r R D : ℕ) :
    FirstGrid.Region b q K r R D ↔
      Gain.Rows60Rapid.FirstGrid.Region (readBand b) (readQuote q) K r R D := Iff.rfl
theorem band_iff (q : Quote) (K r R d D a : ℕ) :
    Band q K r R d D a ↔ Gain.Rows60Rapid.Band (readQuote q) K r R d D a := Iff.rfl

theorem unpaid (hp : p.σ=5) (hd : j+2 ≤ i) (hi : i ≤ 416)
    (h : Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) :
    ∃ q, Listed q ∧ ¬ Gain.Good (readQuote q) := by
  cases h with
  | @early b q K r R D hb hq h hg hr hR hz hD hK hk hpt =>
    refine ⟨q,hq,?_⟩
    intro hu
    have ht := (region_iff b q K r R D).mp h
    rcases hb with hb|hb
    · exact Gain.Rows60Rapid.FirstGrid.reject hp ((paid_iff b).mp hb) hu ht hg hd hi
        hr hR hz hD hK hk hpt hn
    exact Gain.Rows60Rapid.FirstGrid.reject_raised hp ((raised_iff b).mp hb) hu ht hg hd hi
      hr hR hz hD hK hk hpt hn
  | @late q K r R d D a hq h hg hr hR hz hD hK hk =>
    refine ⟨q,hq,?_⟩
    intro hu
    exact Gain.Rows60Rapid.exclude (next:=false) hp hu ((band_iff q K r R d D a).mp h)
      hg (by omega) hi hr hR hz hD hK hk (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
