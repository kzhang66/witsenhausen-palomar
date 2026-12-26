/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Narrow

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem mid60row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+10 ≤ i) (_hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h175 : i ≤ 175
  · exact smallCap (l:=133) (u:=175) (K:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h202 : i ≤ 202
  · exact smallCap (l:=176) (u:=202) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h216 : i ≤ 216
  · exact smallCap (l:=203) (u:=216) (K:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h223 : i ≤ 223
  · exact smallCap (l:=217) (u:=223) (K:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h227 : i ≤ 227
  · exact smallCap (l:=224) (u:=227) (K:=43) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=228) (u:=229) (K:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=230) (u:=230) (K:=40) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem mid60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (hd : j+10 ≤ i) (hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact mid60row123 hp hc hs (by omega) hh hd hu hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

/-- Splitting the original first ten cells into two groups strengthens the
binary lower bound without assuming the sign of the displacement. -/
theorem first_ten_65 (hi : i ≤ 110)
    (hn : Necessary p false s i j k m L β ξ c y w) : 65 ≤ k := by
  have hi' := hn.indices.2.1
  have h₁ : (101:ℝ) ≤ i := by exact_mod_cast hi'
  rcases le_or_gt i 105 with hl|hl
  · have h₂ : (i:ℝ) ≤ 105 := by exact_mod_cast hl
    refine risk_floor (l:=1287) (r:=1338) (w:=500000000000000000)
      (e:=1150) (h:=16) (n:=100) (g:=135713893977844767258166732874778)
      hi' ?_ ?_ (by decide) (by decide) (by decide +kernel) ?_ hn
    · unfold node; norm_num; linarith only [h₁]
    · unfold node; norm_num; linarith only [h₂]
    · norm_num [floorV,payment,node,readQ,Saving.Hard.Price.Acc.Q]
  have h₂ : (i:ℝ) ≤ 110 := by exact_mod_cast hi
  refine risk_floor (a:=106) (l:=1287) (r:=1400) (w:=500000000000000000)
    (e:=1150) (h:=16) (n:=100) (g:=121570028607503784347285448060014)
    (by omega) ?_ ?_ (by decide) (by decide) (by decide +kernel) ?_ hn
  · unfold node; norm_num; linarith only [h₁]
  · unfold node; norm_num; linarith only [h₂]
  · norm_num [floorV,payment,node,readQ,Saving.Hard.Price.Acc.Q]

theorem short_entry (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hJ : j ≤ 130)
    (hn : Necessary p false s i j k m L β ξ c y w) : 140 ≤ i := by
  have hl : 111 ≤ i := by
    by_contra! hl
    have hk := first_ten_65 (by omega) hn
    have hh : 400*(k:ℤ) + (if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j)^2 else ((i:ℤ)-j+1)^2)
        < 8800 + ((j:ℤ)+1)^2 := hn.gate.2.1
    have ht := pow_le_pow_left₀ (by omega : 0 ≤ (j:ℤ)+1)
      (by omega : (j:ℤ)+1 ≤ 131) 2
    have hk' : (65:ℤ) ≤ k := by omega
    split at hh
    · linarith only [hh,ht,hk',sq_nonneg ((i:ℤ)-j)]
    linarith only [hh,ht,hk',sq_nonneg ((i:ℤ)-j+1)]
  by_contra! hi
  have hj := frontier hp hr hs hn
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hr <;> first | omega | norm_num
  rcases le_or_gt i 120 with ht|ht
  · exact smallCap (l:=111) (u:=120) (K:=65) hw hm (by decide) (by decide)
      hl ht hJ (by decide) (by decide +kernel) hn
  exact smallCap (l:=121) (u:=139) (K:=65) hw hm (by decide) (by decide)
    (by omega) (by omega) hJ (by decide) (by decide +kernel) hn

theorem floor27 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hk : 27 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : 123 ≤ j := by
  by_contra! hj
  have hi := short_entry hp hr hs (by omega) hn
  have hz : i-j < 126 := by
    by_contra! hz
    have hx := (exact_price hn.gate (by omega)).1
    have he := Nat.mul_le_mul hz hz
    have hb := Nat.mul_le_mul (show j+1 ≤ 123 by omega) (show j+1 ≤ 123 by omega)
    omega
  exact rear60 hp hr hs (frontier hp hr hs hn) (by omega) (by omega) hz hn

theorem floor40 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hk : 40 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : 131 ≤ j := by
  by_contra! hj
  have hi := short_entry hp hr hs (by omega) hn
  have hz : i-j < 101 := by
    by_contra! hz
    have hx := (exact_price hn.gate (by omega)).1
    have he := Nat.mul_le_mul hz hz
    have hb := Nat.mul_le_mul (show j+1 ≤ 131 by omega) (show j+1 ≤ 131 by omega)
    omega
  exact mid60 hp hr hs (floor27 hp hr hs (by omega) hn) (by omega) (by omega) hz hn

theorem higher_departure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    (0.27 ≤ R (p.fit T) u → 3.075 ≤ q) ∧ (0.40 ≤ R (p.fit T) u → 3.275 ≤ q) := by
  obtain ⟨s,i,j,k,_,_,hs,_,_,_,hh,_,hn⟩ := late_grid ht hp hk hi ha ho hq hu hc
  have hl := hh.qCell.1
  unfold node at hl
  constructor
  · intro hv
    have hj : (123:ℝ) ≤ j := by exact_mod_cast floor27 hp (.late hs) hs (risk_cell hh hv) hn
    linarith only [hl,hj]
  intro hv
  have hb := hh.vCell.2
  unfold floorV at hb
  have hk' : 39 < k := by exact_mod_cast (show (39:ℝ)<k by linarith only [hv,hb])
  have hj : (131:ℝ) ≤ j := by exact_mod_cast floor40 hp (.late hs) hs (by omega) hn
  linarith only [hl,hj]

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
