/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Binary
public import WitsBenchmark.V14NewRapidRows60FastTest60

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

theorem frontier (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : 101 ≤ j := by
  by_contra! hj
  exact entry60 hp hr hs hn.indices.2.2.2.1 (by omega) hn

theorem departure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    2.525 ≤ q := by
  obtain ⟨s,_,j,_,_,_,hs,_,_,_,hh,_,hn⟩ := late_grid ht hp hk hi ha ho hq hu hc
  have hj := frontier hp (.late hs) hs hn
  have hb : (101:ℝ) ≤ j := by exact_mod_cast hj
  have hl := hh.qCell.1
  unfold node at hl
  linarith only [hl,hb]

/-- The binary estimate eliminates i=101…110. Two direct pressure sums
then suffice through i=170, even for signed displacements. -/
theorem narrow (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hK : k < 43) (hJ : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : 171 ≤ i := by
  by_contra! hi
  have hl : 111 ≤ i := by
    by_contra! hl
    have h₁ := first_ten (by omega) hn
    omega
  have hj := frontier hp hr hs hn
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hr <;> first | omega | norm_num
  rcases le_or_gt i 135 with ht|ht
  · exact FineGate.Force.Curved.Rows60Fine.discard (K:=43) (l:=111) (u:=135) (by decide) hl ht hw hm
      (by decide) hJ (by decide +kernel) hK (fromCell hn)
  exact FineGate.Force.Curved.Rows60Fine.discard (K:=43) (l:=136) (u:=170) (by decide) (by omega) (by omega) hw hm
      (by decide) hJ (by decide +kernel) hK (fromCell hn)

theorem displacement (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hK : k < 43) (hJ : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  have hi := narrow hp hr hs hK hJ hn
  by_contra! hx
  have hb : (162:ℤ) ≤ j := by omega
  have hl := pow_le_pow_left₀ (by norm_num : 0 ≤ (162:ℤ)) hb 2
  have hk : (k:ℤ)+1 ≤ 43 := by omega
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hn.gate.2.2
  split at hh
  · have hu := pow_le_pow_left₀ (by omega : 0 ≤ (i:ℤ)-j+1)
      (by omega : (i:ℤ)-j+1 ≤ 10) 2
    linarith only [hh,hl,hk,hu]
  have hu := pow_le_pow_left₀ (by omega : 0 ≤ (j:ℤ)-i)
    (by omega : (j:ℤ)-i ≤ 29) 2
  have hu' : ((i:ℤ)-j)^2 ≤ 29^2 := by
    rw [←neg_sq,neg_sub]
    exact hu
  linarith only [hh,hl,hk,hu']

theorem high_offset (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hk : 27 ≤ k) (hK : k < 43) (hJ : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : 123 ≤ j := by
  have h₀ := frontier hp hr hs hn
  have hd := displacement hp hr hs hK hJ hn
  by_contra! hj
  have hz : i-j < 126 := by
    by_contra! hz
    have hx := (exact_price hn.gate (by omega)).1
    have he := Nat.mul_le_mul hz hz
    have hb := Nat.mul_le_mul (show j+1 ≤ 123 by omega) (show j+1 ≤ 123 by omega)
    omega
  exact rear60 hp hr hs h₀ (by omega) (by omega) hz hn

theorem departure_expensive (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u ∈ Ico (0.27:ℝ) 0.43) : 3.075 ≤ q := by
  obtain ⟨s,i,j,k,_,_,hs,_,_,_,hh,_,hn⟩ := late_grid ht hp hk hi ha ho hq hu hc
  have hK : k < 43 := by
    have hb := hh.vCell.1
    unfold floorV at hb
    exact_mod_cast (show (k:ℝ)<43 by linarith only [hv.2,hb])
  have hj : 123 ≤ j := by
    by_contra! hj
    exact not_le.mpr hj (high_offset hp (.late hs) hs (risk_cell hh hv.1) hK (by omega) hn)
  have hb : (123:ℝ) ≤ j := by exact_mod_cast hj
  have hl := hh.qCell.1
  unfold node at hl
  linarith only [hl,hb]

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
