/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot012_T
public import WitsBenchmark.V14CP94Depot014_T
public import WitsBenchmark.V14CP94Depot015_T
public import WitsBenchmark.V14CP94Depot013_T
public import WitsBenchmark.V14CP94Depot016_T
public import WitsBenchmark.V14CP94Depot017_T
public import WitsBenchmark.V14CP94Depot005
public import WitsBenchmark.V14CP94Depot007_T
public import WitsBenchmark.V14CP94Depot008

@[expose] public section

/- V14NewAtlasEast26 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false
private theorem p94_321_partEast26V10 : Clear 19350 19975 114 120 22 22 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V11 : Clear 19975 21100 114 120 22 22 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V12 : Clear 21100 23225 114 120 22 22 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V13 : Clear 23225 25500 114 120 22 22 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V14 : Clear 19350 20350 121 129 22 22 940 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V15 : Clear 20350 22475 121 129 22 22 940 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V16 : Clear 22475 25500 121 129 22 22 940 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V17 : Clear 19350 21475 130 135 22 22 940 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V18 : Clear 21475 25500 130 135 22 22 940 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V19 : Clear 19350 20225 136 148 22 22 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V110 : Clear 20225 22100 136 148 22 22 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V111 : Clear 22100 25500 136 148 22 22 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V112 : Clear 19350 25500 149 151 22 22 940 :=
  cover mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V113 : Clear 19350 21600 114 124 23 23 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V114 : Clear 21600 25500 114 124 23 23 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V115 : Clear 19350 25500 125 135 23 23 940 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V116 : Clear 19350 23475 136 151 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V117 : Clear 23475 25500 136 151 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionEast26V1 : Clear 19350 25500 114 151 22 23 940 :=
  (risk_split 22 (offset_split 120 (radius_split 19975 p94_321_partEast26V10 (radius_split 21100 p94_321_partEast26V11 (radius_split 23225 p94_321_partEast26V12 p94_321_partEast26V13))) (offset_split 129 (radius_split 20350 p94_321_partEast26V14 (radius_split 22475 p94_321_partEast26V15 p94_321_partEast26V16)) (offset_split 135 (radius_split 21475 p94_321_partEast26V17 p94_321_partEast26V18) (offset_split 148 (radius_split 20225 p94_321_partEast26V19 (radius_split 22100 p94_321_partEast26V110 p94_321_partEast26V111)) p94_321_partEast26V112)))) (offset_split 124 (radius_split 21600 p94_321_partEast26V113 p94_321_partEast26V114) (offset_split 135 p94_321_partEast26V115 (radius_split 23475 p94_321_partEast26V116 p94_321_partEast26V117))))
private theorem p94_321_partEast26V20 : Clear 20300 22175 152 168 22 22 940 :=
  cover mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V21 : Clear 22175 25500 152 168 22 22 940 :=
  cover mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V22 : Clear 20300 21800 169 185 22 22 940 :=
  cover mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V23 : Clear 21800 25500 169 185 22 22 940 :=
  cover mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V24 : Clear 20300 25500 186 191 22 22 940 :=
  cover mint8322_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V25 : Clear 20300 25500 152 154 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V26 : Clear 20300 25500 155 174 23 23 940 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V27 : Clear 20300 25500 175 191 23 23 940 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionEast26V2 : Clear 20300 25500 152 191 22 23 940 :=
  (risk_split 22 (offset_split 168 (radius_split 22175 p94_321_partEast26V20 p94_321_partEast26V21) (offset_split 185 (radius_split 21800 p94_321_partEast26V22 p94_321_partEast26V23) p94_321_partEast26V24)) (offset_split 154 p94_321_partEast26V25 (offset_split 174 p94_321_partEast26V26 p94_321_partEast26V27)))
private theorem p94_321_partEast26V30 : Clear 21300 22175 192 202 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V31 : Clear 22175 24050 192 202 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V32 : Clear 24050 25500 192 202 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V33 : Clear 21300 25500 192 202 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionEast26V3 : Clear 21300 25500 192 202 22 23 940 :=
  (risk_split 22 (radius_split 22175 p94_321_partEast26V30 (radius_split 24050 p94_321_partEast26V31 p94_321_partEast26V32)) p94_321_partEast26V33)
private theorem p94_321_partEast26V40 : Clear 21575 21700 203 204 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V41 : Clear 21700 21950 203 204 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V42 : Clear 21950 22575 203 204 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V43 : Clear 22575 23825 203 204 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V44 : Clear 23825 25500 203 204 22 22 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V45 : Clear 21575 25200 205 208 22 22 940 :=
  cover mint9222_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V46 : Clear 25200 25500 205 208 22 22 940 :=
  cover mint9222_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_321_partEast26V47 : Clear 21575 25500 203 208 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionEast26V4 : Clear 21575 25500 203 208 22 23 940 :=
  (risk_split 22 (offset_split 204 (radius_split 21700 p94_321_partEast26V40 (radius_split 21950 p94_321_partEast26V41 (radius_split 22575 p94_321_partEast26V42 (radius_split 23825 p94_321_partEast26V43 p94_321_partEast26V44)))) (radius_split 25200 p94_321_partEast26V45 p94_321_partEast26V46)) p94_321_partEast26V47)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasWest26 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false
private theorem p94_322_partWest26V00 : Clear 18825 19450 76 93 22 22 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V01 : Clear 19450 21075 76 93 22 22 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V02 : Clear 21075 25500 76 93 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V03 : Clear 18825 20825 94 99 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V04 : Clear 20825 25500 94 99 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V05 : Clear 18825 19200 100 104 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V06 : Clear 19200 20075 100 104 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V07 : Clear 20075 21950 100 104 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V08 : Clear 21950 25500 100 104 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V09 : Clear 18825 19075 105 106 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V010 : Clear 19075 19575 105 106 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V011 : Clear 19575 20575 105 106 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V012 : Clear 20575 22450 105 106 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V013 : Clear 22450 25500 105 106 22 22 940 :=
  cover mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V014 : Clear 18825 19575 107 109 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V015 : Clear 19575 21075 107 109 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V016 : Clear 21075 23950 107 109 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V017 : Clear 23950 25500 107 109 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V018 : Clear 18825 18950 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V019 : Clear 18950 19200 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V020 : Clear 19200 19575 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V021 : Clear 19575 20325 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V022 : Clear 20325 21700 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V023 : Clear 21700 24075 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V024 : Clear 24075 25500 110 111 22 22 940 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V025 : Clear 18825 20200 112 113 22 22 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V026 : Clear 20200 23450 112 113 22 22 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V027 : Clear 23450 25500 112 113 22 22 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V028 : Clear 18825 20700 76 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V029 : Clear 20700 25500 76 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V030 : Clear 18825 19450 98 108 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V031 : Clear 19450 20575 98 108 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V032 : Clear 20575 22575 98 108 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V033 : Clear 22575 25500 98 108 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V034 : Clear 18825 19325 109 111 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V035 : Clear 19325 20200 109 111 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V036 : Clear 20200 21575 109 111 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V037 : Clear 21575 23575 109 111 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V038 : Clear 23575 25500 109 111 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V039 : Clear 18825 24950 112 113 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_322_partWest26V040 : Clear 24950 25500 112 113 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionWest26V0 : Clear 18825 25500 76 113 22 23 940 :=
  (risk_split 22 (offset_split 93 (radius_split 19450 p94_322_partWest26V00 (radius_split 21075 p94_322_partWest26V01 p94_322_partWest26V02)) (offset_split 99 (radius_split 20825 p94_322_partWest26V03 p94_322_partWest26V04) (offset_split 104 (radius_split 19200 p94_322_partWest26V05 (radius_split 20075 p94_322_partWest26V06 (radius_split 21950 p94_322_partWest26V07 p94_322_partWest26V08))) (offset_split 106 (radius_split 19075 p94_322_partWest26V09 (radius_split 19575 p94_322_partWest26V010 (radius_split 20575 p94_322_partWest26V011 (radius_split 22450 p94_322_partWest26V012 p94_322_partWest26V013)))) (offset_split 109 (radius_split 19575 p94_322_partWest26V014 (radius_split 21075 p94_322_partWest26V015 (radius_split 23950 p94_322_partWest26V016 p94_322_partWest26V017))) (offset_split 111 (radius_split 18950 p94_322_partWest26V018 (radius_split 19200 p94_322_partWest26V019 (radius_split 19575 p94_322_partWest26V020 (radius_split 20325 p94_322_partWest26V021 (radius_split 21700 p94_322_partWest26V022 (radius_split 24075 p94_322_partWest26V023 p94_322_partWest26V024)))))) (radius_split 20200 p94_322_partWest26V025 (radius_split 23450 p94_322_partWest26V026 p94_322_partWest26V027)))))))) (offset_split 97 (radius_split 20700 p94_322_partWest26V028 p94_322_partWest26V029) (offset_split 108 (radius_split 19450 p94_322_partWest26V030 (radius_split 20575 p94_322_partWest26V031 (radius_split 22575 p94_322_partWest26V032 p94_322_partWest26V033))) (offset_split 111 (radius_split 19325 p94_322_partWest26V034 (radius_split 20200 p94_322_partWest26V035 (radius_split 21575 p94_322_partWest26V036 (radius_split 23575 p94_322_partWest26V037 p94_322_partWest26V038)))) (radius_split 24950 p94_322_partWest26V039 p94_322_partWest26V040)))))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasGuard26 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Guard
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}

def ask (_ : ℕ) (i j : ℕ) := if spanGap i j < 920 then 27 else 24

structure Mark where
  l : ℕ
  q : ℕ
  n : ℕ
  f : ℕ

def bottom (a i : ℕ) := max a ((577-i)/10)

def Valid (a b w i : ℕ) (t : Mark) : Prop :=
  w < origin (a) ∧ 0 < t.q+t.n ∧
    Lift.Valid (origin (a)-w) (origin (a)+t.l) t.q t.n ∧
    t.f ≤ Aligned.score (t.q+t.n) (i+b)

def Meets (a i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ ask a i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (a b w _h i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid a b w i t) ∧
  ∀ u : Fin 48, let j := 93 + u.val
                j+76 ≤ i → spanGap i j < 940 → ∃ t ∈ xs, Meets a i j t

instance (a b w i : ℕ) (t : Mark) : Decidable (Valid a b w i t) := by unfold Valid;infer_instance
instance (a i j : ℕ) (t : Mark) : Decidable (Meets a i j t) := by unfold Meets;infer_instance
instance (a b w h i : ℕ) (xs : List Mark) : Decidable (Tested a b w h i xs) := by
  unfold Tested
  infer_instance

def Rows (a b w h lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested a b w h i xs

theorem add_rows {x : ℕ} (hl : Rows a b w h lo x) (hr : Rows a b w h (x+1) hi) :
    Rows a b w h lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested a b w h (lo+u.val) (f (lo+u.val))) :
    Rows a b w h lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩


theorem force_gap (hp : p.σ=5) (hs : a ≤ s)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (hk : k < 27)
    (ht : Rows a b w 0 169 216) (hn : Pressure p s i j k m β) :
    920 ≤ spanGap i j ∧ (k ≤ 23 → 940 ≤ spanGap i j) := by
  by_cases he : 940 ≤ spanGap i j
  · omega
  have hu : i ≤ 216 := by unfold spanGap at he;omega
  obtain ⟨xs,hr,ht'⟩ := ht i (by omega) hu
  have ht'' := ht' ⟨j-93,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hj',hq⟩ := ht'' hl (not_le.mp he)
  obtain ⟨hw,hz,hmass,he'⟩ := hr t htm
  have hM := (Lift.mass hp hw hm hmass).trans (north hp hs hj' hm')
  have hh : ask a i j ≤ k := by
    by_contra! hh
    exact fine hb hM hz le_rfl (hq.trans
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ he'))) hh hn
  unfold ask at hh
  split at hh <;> omega


private def p94_323_cell5_169_list (i : ℕ) : List Mark :=
  (if i < 172 then (if i < 170 then [⟨93,28,1,41712596313969⟩] else (if i < 171 then [⟨93,28,1,40485706261774⟩] else [⟨93,28,1,39259586911689⟩])) else (if i < 173 then [⟨93,28,1,38086991473347⟩] else (if i < 174 then [⟨93,28,1,36918847252957⟩] else [⟨93,28,1,35799604185140⟩])))
private theorem p94_323_cell5_169 : Rows 26 5 76 0 169 174 :=
  table_rows p94_323_cell5_169_list (by decide +kernel)

private def p94_323_cell5_175_list (i : ℕ) : List Mark :=
  (if i < 178 then (if i < 176 then [⟨93,28,1,34687838627011⟩] else (if i < 177 then [⟨93,28,1,33621453566840⟩] else [⟨93,28,1,32564978478996⟩])) else (if i < 179 then [⟨93,28,1,31550050038159⟩] else (if i < 180 then [⟨93,28,1,30547053225897⟩] else [⟨93,28,1,29582728211571⟩])))
private theorem p94_323_cell5_175 : Rows 26 5 76 0 175 180 :=
  table_rows p94_323_cell5_175_list (by decide +kernel)

private def p94_323_cell5_181_list (i : ℕ) : List Mark :=
  (if i < 184 then (if i < 182 then [⟨93,28,1,28631828129419⟩] else (if i < 183 then [⟨93,28,1,27716487211811⟩] else [⟨93,28,1,26815733223061⟩])) else (if i < 185 then [⟨93,28,1,25948211476259⟩] else (if i < 186 then [⟨93,28,1,25096107846259⟩] else [⟨93,28,1,24274621233489⟩])))
private theorem p94_323_cell5_181 : Rows 26 5 76 0 181 186 :=
  table_rows p94_323_cell5_181_list (by decide +kernel)

private def p94_323_cell5_187_list (i : ℕ) : List Mark :=
  (if i < 190 then (if i < 188 then [⟨93,28,1,23469139936445⟩] else (if i < 189 then [⟨93,28,1,22692354482699⟩] else [⟨93,28,1,21931913394628⟩])) else (if i < 191 then [⟨93,28,1,21197990537857⟩] else (if i < 192 then [⟨93,28,1,20480526526985⟩] else [⟨93,28,1,19788027526221⟩])))
private theorem p94_323_cell5_187 : Rows 26 5 76 0 187 192 :=
  table_rows p94_323_cell5_187_list (by decide +kernel)

private def p94_323_cell5_193_list (i : ℕ) : List Mark :=
  (if i < 196 then (if i < 194 then [⟨93,28,1,19111972169060⟩] else (if i < 195 then [⟨93,28,1,18459004247857⟩] else [⟨93,28,1,17822328795006⟩])) else (if i < 197 then [⟨93,28,1,17207438900453⟩] else (if i < 198 then [⟨93,28,1,16608571969048⟩] else [⟨93,28,1,16029885862206⟩])))
private theorem p94_323_cell5_193 : Rows 26 5 76 0 193 198 :=
  table_rows p94_323_cell5_193_list (by decide +kernel)

private def p94_323_cell5_199_list (i : ℕ) : List Mark :=
  (if i < 202 then (if i < 200 then [⟨93,28,1,15466886894239⟩] else (if i < 201 then [⟨93,28,1,14922956140986⟩] else [⟨93,28,1,14394270843667⟩])) else (if i < 203 then [⟨93,28,1,13883303177648⟩] else (if i < 204 then [⟨93,28,1,13387091131759⟩,⟨116,32,2,17230309534113⟩] else [⟨93,28,1,12907646081063⟩,⟨105,30,2,15057749163318⟩])))
private theorem p94_323_cell5_199 : Rows 26 5 76 0 199 204 :=
  table_rows p94_323_cell5_199_list (by decide +kernel)

private def p94_323_cell5_205_list (i : ℕ) : List Mark :=
  (if i < 208 then (if i < 206 then [⟨93,28,1,12442445032702⟩,⟨105,30,2,14516404859593⟩] else (if i < 207 then [⟨93,28,1,11992807304587⟩,⟨110,31,2,14705674579352⟩] else [⟨95,28,2,12178545251294⟩,⟨115,32,2,14884159815205⟩])) else (if i < 209 then [⟨100,29,2,12354501935956⟩,⟨120,33,2,15053723895256⟩] else (if i < 210 then [⟨105,30,2,12520100370532⟩,⟨125,34,2,15213729243180⟩] else [⟨110,31,2,12676836538933⟩,⟨130,35,2,15365462044184⟩])))
private theorem p94_323_cell5_205 : Rows 26 5 76 0 205 210 :=
  table_rows p94_323_cell5_205_list (by decide +kernel)

private def p94_323_cell5_211_list (i : ℕ) : List Mark :=
  (if i < 214 then (if i < 212 then [⟨115,32,2,12824492338777⟩] else (if i < 213 then [⟨120,33,2,12964229009262⟩] else [⟨125,34,2,13095915073265⟩])) else (if i < 215 then [⟨130,35,2,13220271656914⟩] else (if i < 216 then [⟨135,36,2,13337439053098⟩] else [⟨140,37,2,13447889038635⟩])))
private theorem p94_323_cell5_211 : Rows 26 5 76 0 211 216 :=
  table_rows p94_323_cell5_211_list (by decide +kernel)
theorem run5 : Rows 26 5 76 0 169 216 :=
  (add_rows p94_323_cell5_169 (add_rows p94_323_cell5_175 (add_rows p94_323_cell5_181 (add_rows p94_323_cell5_187 (add_rows p94_323_cell5_193 (add_rows p94_323_cell5_199 (add_rows p94_323_cell5_205 p94_323_cell5_211)))))))

private def p94_323_cell7_169_list (i : ℕ) : List Mark :=
  (if i < 172 then (if i < 170 then [⟨93,32,2,50263176526888⟩] else (if i < 171 then [⟨93,32,2,48766984700274⟩] else [⟨93,32,2,47281657768122⟩])) else (if i < 173 then [⟨93,32,2,45853379173839⟩] else (if i < 174 then [⟨93,32,2,44439059910306⟩] else [⟨93,32,2,43077842377520⟩])))
private theorem p94_323_cell7_169 : Rows 26 7 108 0 169 174 :=
  table_rows p94_323_cell7_169_list (by decide +kernel)

private def p94_323_cell7_175_list (i : ℕ) : List Mark :=
  (if i < 178 then (if i < 176 then [⟨93,32,2,41733067034572⟩] else (if i < 177 then [⟨93,32,2,40437407406622⟩] else [⟨93,32,2,39160054337116⟩])) else (if i < 179 then [⟨93,32,2,37928641638255⟩] else (if i < 180 then [⟨93,32,2,36716970272542⟩] else [⟨93,32,2,35547878602303⟩])))
private theorem p94_323_cell7_175 : Rows 26 7 108 0 175 180 :=
  table_rows p94_323_cell7_175_list (by decide +kernel)

private def p94_323_cell7_181_list (i : ℕ) : List Mark :=
  (if i < 184 then (if i < 182 then [⟨93,32,2,34399607082152⟩] else (if i < 183 then [⟨93,32,2,33291227554673⟩] else [⟨93,32,2,32204365695868⟩])) else (if i < 185 then [⟨93,32,2,31154580127861⟩] else (if i < 186 then [⟨93,32,2,30126753613418⟩] else [⟨93,32,2,29133745976041⟩])))
private theorem p94_323_cell7_181 : Rows 26 7 108 0 181 186 :=
  table_rows p94_323_cell7_181_list (by decide +kernel)

private def p94_323_cell7_187_list (i : ℕ) : List Mark :=
  (if i < 190 then (if i < 188 then [⟨93,32,2,28162828177909⟩] else (if i < 189 then [⟨93,32,2,27224401438424⟩] else [⟨93,32,2,26308002000420⟩])) else (if i < 191 then [⟨93,32,2,25422176580954⟩] else (if i < 192 then [⟨93,32,2,24558190162007⟩] else [⟨93,32,2,23722724312702⟩])))
private theorem p94_323_cell7_187 : Rows 26 7 108 0 187 192 :=
  table_rows p94_323_cell7_187_list (by decide +kernel)

private def p94_323_cell7_193_list (i : ℕ) : List Mark :=
  (if i < 196 then (if i < 194 then [⟨93,32,2,22908745144189⟩] else (if i < 195 then [⟨93,32,2,22121668215579⟩] else [⟨93,32,2,21355606720259⟩])) else (if i < 197 then [⟨93,32,2,20614673956613⟩] else (if i < 198 then [⟨93,32,2,19894222004583⟩] else [⟨93,32,2,19197476267042⟩])))
private theorem p94_323_cell7_193 : Rows 26 7 108 0 193 198 :=
  table_rows p94_323_cell7_193_list (by decide +kernel)

private def p94_323_cell7_199_list (i : ℕ) : List Mark :=
  (if i < 202 then (if i < 200 then [⟨93,32,2,18520580741672⟩] else (if i < 201 then [⟨93,32,2,17865869153930⟩] else [⟨93,32,2,17230309534113⟩])) else (if i < 203 then [⟨93,32,2,16615722814751⟩] else (if i < 204 then [⟨93,32,2,16019558895822⟩] else [⟨93,32,2,15443015069411⟩])))
private theorem p94_323_cell7_199 : Rows 26 7 108 0 199 204 :=
  table_rows p94_323_cell7_199_list (by decide +kernel)

private def p94_323_cell7_205_list (i : ℕ) : List Mark :=
  (if i < 208 then (if i < 206 then [⟨93,32,2,14884159815205⟩] else (if i < 207 then [⟨93,32,2,14343838631297⟩] else [⟨95,33,2,14505002888955⟩])) else (if i < 209 then [⟨100,34,2,14657789070650⟩] else (if i < 210 then [⟨105,35,2,14801936905042⟩] else [⟨110,36,2,14938427009405⟩])))
private theorem p94_323_cell7_205 : Rows 26 7 108 0 205 210 :=
  table_rows p94_323_cell7_205_list (by decide +kernel)

private def p94_323_cell7_211_list (i : ℕ) : List Mark :=
  (if i < 214 then (if i < 212 then [⟨115,36,3,15067140304694⟩] else (if i < 213 then [⟨120,37,3,15188645684589⟩] else [⟨125,38,3,15303095377003⟩])) else (if i < 215 then [⟨130,39,3,15410808610653⟩] else (if i < 216 then [⟨135,40,3,15512048487072⟩] else [⟨140,41,3,15606854921189⟩])))
private theorem p94_323_cell7_211 : Rows 26 7 108 0 211 216 :=
  table_rows p94_323_cell7_211_list (by decide +kernel)
theorem run7 : Rows 26 7 108 0 169 216 :=
  (add_rows p94_323_cell7_169 (add_rows p94_323_cell7_175 (add_rows p94_323_cell7_181 (add_rows p94_323_cell7_187 (add_rows p94_323_cell7_193 (add_rows p94_323_cell7_199 (add_rows p94_323_cell7_205 p94_323_cell7_211)))))))

private def p94_323_cell10_169_list (i : ℕ) : List Mark :=
  (if i < 172 then (if i < 170 then [⟨93,37,3,60080585503269⟩] else (if i < 171 then [⟨93,37,3,58251636964246⟩] else [⟨93,37,3,56485135789458⟩])) else (if i < 173 then [⟨93,37,3,54743818066586⟩] else (if i < 174 then [⟨93,37,3,53060823313027⟩] else [⟨93,37,3,51404873931439⟩])))
private theorem p94_323_cell10_169 : Rows 26 10 146 0 169 174 :=
  table_rows p94_323_cell10_169_list (by decide +kernel)

private def p94_323_cell10_175_list (i : ℕ) : List Mark :=
  (if i < 178 then (if i < 176 then [⟨93,37,3,49803802001193⟩] else (if i < 177 then [⟨93,37,3,48231059169026⟩] else [⟨93,37,3,46709734738670⟩])) else (if i < 179 then [⟨93,37,3,45217694138515⟩] else (if i < 180 then [⟨93,37,3,43774035078988⟩] else [⟨93,37,3,42360184871531⟩])))
private theorem p94_323_cell10_175 : Rows 26 10 146 0 175 180 :=
  table_rows p94_323_cell10_175_list (by decide +kernel)

private def p94_323_cell10_181_list (i : ℕ) : List Mark :=
  (if i < 184 then (if i < 182 then [⟨93,37,3,40991759116877⟩] else (if i < 183 then [⟨93,37,3,39653371673184⟩] else [⟨93,37,3,38357776817043⟩])) else (if i < 185 then [⟨93,37,3,37092221279094⟩] else (if i < 186 then [⟨93,37,3,35866851038955⟩] else [⟨93,37,3,34671233567051⟩])))
private theorem p94_323_cell10_181 : Rows 26 10 146 0 181 186 :=
  table_rows p94_323_cell10_181_list (by decide +kernel)

private def p94_323_cell10_187_list (i : ℕ) : List Mark :=
  (if i < 190 then (if i < 188 then [⟨93,37,3,33513591469304⟩] else (if i < 189 then [⟨93,37,3,32385212733408⟩] else [⟨93,37,3,31292562567448⟩])) else (if i < 191 then [⟨93,37,3,30228576063839⟩] else (if i < 192 then [⟨93,37,3,29198338524688⟩] else [⟨93,37,3,28196043605819⟩])))
private theorem p94_323_cell10_187 : Rows 26 10 146 0 187 192 :=
  table_rows p94_323_cell10_187_list (by decide +kernel)

private def p94_323_cell10_193_list (i : ℕ) : List Mark :=
  (if i < 196 then (if i < 194 then [⟨93,37,3,27225514628155⟩] else (if i < 195 then [⟨93,37,3,26282086645962⟩] else [⟨93,37,3,25368713672212⟩])) else (if i < 197 then [⟨93,37,3,24481526588493⟩] else (if i < 198 then [⟨93,37,3,23622637714990⟩] else [⟨93,37,3,22788991362674⟩])))
private theorem p94_323_cell10_193 : Rows 26 10 146 0 193 198 :=
  table_rows p94_323_cell10_193_list (by decide +kernel)

private def p94_323_cell10_199_list (i : ℕ) : List Mark :=
  (if i < 202 then (if i < 200 then [⟨93,37,3,21982085013983⟩] else (if i < 201 then [⟨93,37,3,21199452239706⟩] else [⟨93,37,3,20441975688918⟩])) else (if i < 203 then [⟨93,37,3,19707767895986⟩] else (if i < 204 then [⟨93,37,3,18997338456160⟩] else [⟨93,37,3,18309147625102⟩])))
private theorem p94_323_cell10_199 : Rows 26 10 146 0 199 204 :=
  table_rows p94_323_cell10_199_list (by decide +kernel)

private def p94_323_cell10_205_list (i : ℕ) : List Mark :=
  (if i < 208 then (if i < 206 then [⟨93,37,3,17643339285745⟩] else (if i < 207 then [⟨93,37,3,16998740552924⟩] else [⟨95,38,2,16375287361540⟩])) else (if i < 209 then [⟨100,39,2,16502254875160⟩] else (if i < 210 then [⟨105,40,2,16621998864233⟩] else [⟨110,41,2,16734693202014⟩])))
private theorem p94_323_cell10_205 : Rows 26 10 146 0 205 210 :=
  table_rows p94_323_cell10_205_list (by decide +kernel)

private def p94_323_cell10_211_list (i : ℕ) : List Mark :=
  (if i < 214 then (if i < 212 then [⟨115,42,2,16840544868293⟩] else (if i < 213 then [⟨120,43,2,16939866266287⟩] else [⟨125,44,2,17032604958445⟩])) else (if i < 215 then [⟨130,44,3,17119256053074⟩] else (if i < 216 then [⟨135,45,3,17199595267369⟩] else [⟨140,46,3,17274214518786⟩])))
private theorem p94_323_cell10_211 : Rows 26 10 146 0 211 216 :=
  table_rows p94_323_cell10_211_list (by decide +kernel)
theorem run10 : Rows 26 10 146 0 169 216 :=
  (add_rows p94_323_cell10_169 (add_rows p94_323_cell10_175 (add_rows p94_323_cell10_181 (add_rows p94_323_cell10_187 (add_rows p94_323_cell10_193 (add_rows p94_323_cell10_199 (add_rows p94_323_cell10_205 p94_323_cell10_211)))))))

theorem angle26 {next : Bool} (hp : p.σ=5) (hc : RowCode s m L β ξ e)
    (hs : 26 ≤ s) (hu : s < 40) (hl : j+76 ≤ i) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ e y v) :
    920 ≤ spanGap i j ∧ (k ≤ 23 → 940 ≤ spanGap i j) := by
  have he := fromCell hn
  cases hc with
  | short h => exact force_gap hp hs (by norm_num) (by norm_num) (by norm_num) hl hj hk run5 he
  | medium h => exact force_gap hp hs (by norm_num) (by norm_num) (by norm_num) hl hj hk run7 he
  | long h => exact force_gap hp hs (by norm_num) (by norm_num) (by norm_num) hl hj hk run10 he
  | middle h _ => omega
  | late h => omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Guard
end
end

/- V14NewAtlasInitial26 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Second.Risk27
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k b : ℕ} {r a q u m L β ξ c y v : ℝ}

namespace Tight.Short


theorem outer_26 (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 26 ≤ s) (hl : j+76 ≤ i) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p true s i j k m L β ξ c y v) : k < 22 := by
  by_cases ht : 40 ≤ s
  · exact outer_low hp hr ht (by omega) hk hn
  by_contra! hv
  have hij : j ≤ i := by omega
  have hu : j ≤ 217 := by
    have he := hn.early (by omega)
    unfold node at he
    have hx : (j:ℝ) < 218 := by linarith only [he]
    have hy : j < 218 := by exact_mod_cast hx
    omega
  have he := Gain.Second.Risk27.offset_le hn.gate hij hv
  have hh : i-j ≤ 208 := by
    have hu' := Calc.Ray.length_limit hp hr hn
    unfold lengthMilli at hu'
    split_ifs at hu' <;> omega
  have hi : i < j+225 := by omega
  have hR : Gain.Rapid.radius s j ≤ 25500 := by unfold Gain.Rapid.radius;omega
  have ha : 16500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 18825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  obtain ⟨hM,hg⟩ := Guard.angle26 hp hr hs (by omega) hl hj hk hn
  by_cases h : k ≤ 23
  · have hM' := hg h
    by_cases t113 : i-j ≤ 113
    · exact sectionWest26V0 hp hij hi hv (by omega) hM' (by omega) hR
        (by omega) (by omega) hv h hn
    by_cases t151 : i-j ≤ 151
    · exact sectionEast26V1 hp hij hi hv (by omega) hM' (by omega) hR
        (by omega) (by omega) hv h hn
    by_cases t191 : i-j ≤ 191
    · exact sectionEast26V2 hp hij hi hv (by omega) hM' (by omega) hR
        (by omega) (by omega) hv h hn
    by_cases t202 : i-j ≤ 202
    · exact sectionEast26V3 hp hij hi hv (by omega) hM' (by omega) hR
        (by omega) (by omega) hv h hn
    exact sectionEast26V4 hp hij hi hv (by omega) hM' (by omega) hR
        (by omega) (by omega) hv h hn
  by_cases t113 : i-j ≤ 113
  · exact sectionNorth26V0 hp hij hi hv (by omega) hM (by omega) hR
      (by omega) (by omega) (by omega) (by omega) hn
  by_cases t151 : i-j ≤ 151
  · exact sectionNorth26V1 hp hij hi hv (by omega) hM (by omega) hR
      (by omega) (by omega) (by omega) (by omega) hn
  by_cases t191 : i-j ≤ 191
  · exact sectionNorth26V2 hp hij hi hv (by omega) hM (by omega) hR
      (by omega) (by omega) (by omega) (by omega) hn
  by_cases t202 : i-j ≤ 202
  · exact sectionNorth26V3 hp hij hi hv (by omega) hM (by omega) hR
      (by omega) (by omega) (by omega) (by omega) hn
  exact sectionNorth26V4 hp hij hi hv (by omega) hM (by omega) hR
      (by omega) (by omega) (by omega) (by omega) hn

end Tight.Short

namespace Screen
theorem firstOK_true (hg : Key true s b i j k) : firstOK i j k := by
  have hh := (Finset.mem_Ico.mp hg.2.2.2.2.2.1).2.trans_le Fee.last_le
  unfold FineGate.hi at hh
  rw [if_pos rfl] at hh
  exact (one i j k).mpr (lt_min_iff.mp hh).2

theorem narrow (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k) :
    s < 26 := by
  by_contra! hs
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  obtain ⟨_,hj,hl,_,hk⟩ := firstOK_true hg
  exact not_lt.mpr (above hp hg hn) (Tight.Short.outer_26 hp (pack hg.2.1) hs hl hj hk hh)

def TableInitial94 (p : Parameters) : Prop :=
  ∀ (s : Fin 26) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 5),
    Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_initial (hp : p.σ=5) : Remaining p true ↔ TableInitial94 p := by
  rw [remaining_iff_high hp]
  constructor
  · exact fun h s => h ⟨s.val,by omega⟩
  intro h s b i j k hg hn
  exact h ⟨s.val,narrow hp hg hn⟩ b i j k hg hn

end Screen
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewAtlasGuard14 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Guard14
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}

def ask (a i j : ℕ) := if spanGap i j < (if a = 22 then 900 else 920) then 27
                       else if spanGap i j < (if a = 22 then 920 else 940) then 25
                       else if a = 14 then 23 else 0

structure Mark where
  l : ℕ
  q : ℕ
  n : ℕ
  f : ℕ

def bottom (a i : ℕ) := max a ((577-i)/10)

def Valid (a b w i : ℕ) (t : Mark) : Prop :=
  w < origin (a) ∧ 0 < t.q+t.n ∧
    Lift.Valid (origin (a)-w) (origin (a)+t.l) t.q t.n ∧
    t.f ≤ Aligned.score (t.q+t.n) (i+b)

def Meets (a i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ ask a i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (a b w _h i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid a b w i t) ∧
  ∀ u : Fin 54, let j := 93 + u.val
                j+76 ≤ i → spanGap i j < 960 → ∃ t ∈ xs, Meets a i j t

instance (a b w i : ℕ) (t : Mark) : Decidable (Valid a b w i t) := by unfold Valid;infer_instance
instance (a i j : ℕ) (t : Mark) : Decidable (Meets a i j t) := by unfold Meets;infer_instance
instance (a b w h i : ℕ) (xs : List Mark) : Decidable (Tested a b w h i xs) := by
  unfold Tested
  infer_instance

def Rows (a b w h lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested a b w h i xs

theorem add_rows {x : ℕ} (hl : Rows a b w h lo x) (hr : Rows a b w h (x+1) hi) :
    Rows a b w h lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested a b w h (lo+u.val) (f (lo+u.val))) :
    Rows a b w h lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩


theorem force_gap (hp : p.σ=5) (hs : a ≤ s)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (_hk : k < 27)
    (ht : Rows a b w 0 169 221) (hn : Pressure p s i j k m β) :
    960 ≤ spanGap i j ∨ ask a i j ≤ k := by
  by_cases he : 960 ≤ spanGap i j
  · exact Or.inl he
  right
  have hu : i ≤ 221 := by unfold spanGap at he;omega
  obtain ⟨xs,hr,ht'⟩ := ht i (by omega) hu
  have ht'' := ht' ⟨j-93,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hj',hq⟩ := ht'' hl (not_le.mp he)
  obtain ⟨hw,hz,hmass,he'⟩ := hr t htm
  have hM := (Lift.mass hp hw hm hmass).trans (north hp hs hj' hm')
  have hh : ask a i j ≤ k := by
    by_contra! hh
    exact fine hb hM hz le_rfl (hq.trans
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ he'))) hh hn
  exact hh


private def p94_325_cell5_169_list (i : ℕ) : List Mark :=
  (if i < 172 then (if i < 170 then [⟨93,26,1,37492566989019⟩] else (if i < 171 then [⟨93,26,1,36390015906649⟩] else [⟨93,26,1,35286037748219⟩])) else (if i < 173 then [⟨93,26,1,34232201726966⟩] else (if i < 174 then [⟨93,26,1,33180541668674⟩] else [⟨93,26,1,32174489848967⟩])))
private theorem p94_325_cell5_169 : Rows 22 5 76 0 169 174 :=
  table_rows p94_325_cell5_169_list (by decide +kernel)

private def p94_325_cell5_175_list (i : ℕ) : List Mark :=
  (if i < 178 then (if i < 176 then [⟨93,26,1,31173614359972⟩] else (if i < 177 then [⟨93,26,1,30215027824293⟩] else [⟨93,26,1,29264066715873⟩])) else (if i < 179 then [⟨93,26,1,28351622207571⟩] else (if i < 180 then [⟨93,26,1,27448807796313⟩] else [⟨93,26,1,26581872488254⟩])))
private theorem p94_325_cell5_175 : Rows 22 5 76 0 175 180 :=
  table_rows p94_325_cell5_175_list (by decide +kernel)

private def p94_325_cell5_181_list (i : ℕ) : List Mark :=
  (if i < 184 then (if i < 182 then [⟨93,26,1,25726076560107⟩] else (if i < 183 then [⟨93,26,1,24903092451972⟩] else [⟨93,26,1,24092463601104⟩])) else (if i < 185 then [⟨93,26,1,23312500516342⟩] else (if i < 186 then [⟨93,26,1,22545774331629⟩] else [⟨93,26,1,21807152001612⟩])))
private theorem p94_325_cell5_181 : Rows 22 5 76 0 181 186 :=
  table_rows p94_325_cell5_181_list (by decide +kernel)

private def p94_325_cell5_187_list (i : ℕ) : List Mark :=
  (if i < 190 then (if i < 188 then [⟨93,26,1,21082406825920⟩] else (if i < 189 then [⟨93,26,1,20384039287683⟩] else [⟨93,26,1,19699910716116⟩])) else (if i < 191 then [⟨93,26,1,19040054366395⟩] else (if i < 192 then [⟨93,26,1,18394646011558⟩] else [⟨93,26,1,17772074626001⟩])))
private theorem p94_325_cell5_187 : Rows 22 5 76 0 187 192 :=
  table_rows p94_325_cell5_187_list (by decide +kernel)

private def p94_325_cell5_193_list (i : ℕ) : List Mark :=
  (if i < 196 then (if i < 194 then [⟨93,26,1,17164008572907⟩] else (if i < 195 then [⟨93,26,1,16576982635312⟩] else [⟨93,26,1,16004372955726⟩])) else (if i < 197 then [⟨93,26,1,15451631078725⟩] else (if i < 198 then [⟨93,26,1,14913114095424⟩] else [⟨93,26,1,14392934783445⟩])))
private theorem p94_325_cell5_193 : Rows 22 5 76 0 193 198 :=
  table_rows p94_325_cell5_193_list (by decide +kernel)

private def p94_325_cell5_199_list (i : ℕ) : List Mark :=
  (if i < 202 then (if i < 200 then [⟨93,26,1,13886688556329⟩,⟨113,30,1,17151139578964⟩] else (if i < 201 then [⟨93,26,1,13397816792100⟩,⟨102,28,1,14922956140986⟩] else [⟨93,26,1,12922517293222⟩,⟨105,28,2,15166133375022⟩])) else (if i < 203 then [⟨93,26,1,12463263529343⟩,⟨110,29,2,15397655249220⟩] else (if i < 204 then [⟨93,26,1,0⟩,⟨95,26,2,12691287494533⟩,⟨115,30,2,15615787879770⟩] else [⟨93,26,1,0⟩,⟨100,27,2,12907646081063⟩,⟨120,31,2,15823564678762⟩])))
private theorem p94_325_cell5_199 : Rows 22 5 76 0 199 204 :=
  table_rows p94_325_cell5_199_list (by decide +kernel)

private def p94_325_cell5_205_list (i : ℕ) : List Mark :=
  (if i < 208 then (if i < 206 then [⟨93,26,1,0⟩,⟨105,28,2,13111045958596⟩,⟨125,32,2,16019558895822⟩] else (if i < 207 then [⟨93,26,1,0⟩,⟨110,29,2,13303964075106⟩,⟨130,33,2,16206034027686⟩] else [⟨93,26,1,0⟩,⟨115,30,2,13485609148671⟩])) else (if i < 209 then [⟨93,26,1,0⟩,⟨120,31,2,13657977649384⟩] else (if i < 210 then [⟨93,26,1,0⟩,⟨125,32,2,13820440696025⟩] else [⟨93,26,1,0⟩,⟨130,33,2,13974403407582⟩])))
private theorem p94_325_cell5_205 : Rows 22 5 76 0 205 210 :=
  table_rows p94_325_cell5_205_list (by decide +kernel)

private def p94_325_cell5_211_list (i : ℕ) : List Mark :=
  (if i < 214 then (if i < 212 then [⟨95,26,2,0⟩,⟨135,34,2,14119609332390⟩] else (if i < 213 then [⟨100,27,2,0⟩] else [⟨105,28,2,0⟩])) else (if i < 215 then [⟨110,29,2,0⟩] else (if i < 216 then [⟨115,30,2,0⟩] else [⟨120,31,2,0⟩])))
private theorem p94_325_cell5_211 : Rows 22 5 76 0 211 216 :=
  table_rows p94_325_cell5_211_list (by decide +kernel)

private def p94_325_cell5_217_list (i : ℕ) : List Mark :=
  (if i < 219 then (if i < 218 then [⟨125,32,2,0⟩] else [⟨130,33,2,0⟩]) else (if i < 220 then [⟨135,34,2,0⟩] else (if i < 221 then [⟨140,35,2,0⟩] else [⟨145,36,2,0⟩])))
private theorem p94_325_cell5_217 : Rows 22 5 76 0 217 221 :=
  table_rows p94_325_cell5_217_list (by decide +kernel)
theorem run5 : Rows 22 5 76 0 169 221 :=
  (add_rows p94_325_cell5_169 (add_rows p94_325_cell5_175 (add_rows p94_325_cell5_181 (add_rows p94_325_cell5_187 (add_rows p94_325_cell5_193 (add_rows p94_325_cell5_199 (add_rows p94_325_cell5_205 (add_rows p94_325_cell5_211 p94_325_cell5_217))))))))

private def p94_325_cell7_169_list (i : ℕ) : List Mark :=
  (if i < 172 then (if i < 170 then [⟨93,28,2,41333529142064⟩] else (if i < 171 then [⟨93,28,2,40099319782582⟩] else [⟨93,28,2,38870775591773⟩])) else (if i < 173 then [⟨93,28,2,37692766047716⟩] else (if i < 174 then [⟨93,28,2,36523456841044⟩] else [⟨93,28,2,35401069213921⟩])))
private theorem p94_325_cell7_169 : Rows 18 7 108 0 169 174 :=
  table_rows p94_325_cell7_169_list (by decide +kernel)

private def p94_325_cell7_175_list (i : ℕ) : List Mark :=
  (if i < 178 then (if i < 176 then [⟨93,28,2,34289804393761⟩] else (if i < 177 then [⟨93,28,2,33221610909633⟩] else [⟨93,28,2,32166550067064⟩])) else (if i < 179 then [⟨93,28,2,31151575663345⟩] else (if i < 180 then [⟨93,28,2,30151235663496⟩] else [⟨93,28,2,29187832940073⟩])))
private theorem p94_325_cell7_175 : Rows 18 7 108 0 175 180 :=
  table_rows p94_325_cell7_175_list (by decide +kernel)

private def p94_325_cell7_181_list (i : ℕ) : List Mark :=
  (if i < 184 then (if i < 182 then [⟨93,28,2,28240188549832⟩] else (if i < 183 then [⟨93,28,2,27327082397661⟩] else [⟨93,28,2,26430542215894⟩])) else (if i < 185 then [⟨93,28,2,25565895322030⟩] else (if i < 186 then [⟨93,28,2,24718357481866⟩] else [⟨93,28,2,23900714638975⟩])))
private theorem p94_325_cell7_181 : Rows 18 7 108 0 181 186 :=
  table_rows p94_325_cell7_181_list (by decide +kernel)

private def p94_325_cell7_187_list (i : ℕ) : List Mark :=
  (if i < 190 then (if i < 188 then [⟨93,28,2,23100514508850⟩] else (if i < 189 then [⟨93,28,2,22327965779603⟩] else [⟨93,28,2,21572946842403⟩])) else (if i < 191 then [⟨93,28,2,20843973057612⟩] else (if i < 192 then [⟨93,28,2,20132454310748⟩] else [⟨93,28,2,19445079147047⟩])))
private theorem p94_325_cell7_187 : Rows 18 7 108 0 187 192 :=
  table_rows p94_325_cell7_187_list (by decide +kernel)

private def p94_325_cell7_193_list (i : ℕ) : List Mark :=
  (if i < 196 then (if i < 194 then [⟨93,28,2,18774978065338⟩] else (if i < 195 then [⟨93,28,2,18127643996189⟩] else [⟨93,28,2,17497269266962⟩])) else (if i < 197 then [⟨93,28,2,16888039287865⟩] else (if i < 198 then [⟨93,28,2,16295390932411⟩] else [⟨93,28,2,15722698991495⟩])))
private theorem p94_325_cell7_193 : Rows 18 7 108 0 193 198 :=
  table_rows p94_325_cell7_193_list (by decide +kernel)

private def p94_325_cell7_199_list (i : ℕ) : List Mark :=
  (if i < 202 then (if i < 200 then [⟨93,28,2,15166133375022⟩] else (if i < 201 then [⟨93,28,2,14628123727228⟩] else [⟨93,28,2,14105710426647⟩])) else (if i < 203 then [⟨93,28,2,13600864448716⟩,⟨118,33,2,17435290043623⟩] else (if i < 204 then [⟨93,28,2,13111045958596⟩,⟨107,31,2,15255238023054⟩] else [⟨93,28,2,12637569600061⟩,⟨100,29,2,13303964075106⟩,⟨119,33,2,16206034027686⟩])))
private theorem p94_325_cell7_199 : Rows 18 7 108 0 199 204 :=
  table_rows p94_325_cell7_199_list (by decide +kernel)

private def p94_325_cell7_205_list (i : ℕ) : List Mark :=
  (if i < 208 then (if i < 206 then [⟨93,28,2,12178545251294⟩,⟨105,30,2,13485609148671⟩] else (if i < 207 then [⟨93,28,2,11734984795611⟩,⟨106,30,3,13657977649384⟩] else [⟨93,28,2,0⟩,⟨95,29,2,11902456072252⟩,⟨115,32,2,13820440696025⟩])) else (if i < 209 then [⟨93,28,2,0⟩,⟨100,29,2,11465512351788⟩,⟨106,30,3,12676836538933⟩,⟨120,33,2,13974403407582⟩] else (if i < 210 then [⟨93,28,2,0⟩,⟨105,30,2,11616243946356⟩,⟨117,32,3,13460753616635⟩] else [⟨93,28,2,0⟩,⟨110,31,2,11758729461010⟩,⟨127,34,3,14257086395885⟩])))
private theorem p94_325_cell7_205 : Rows 18 7 108 0 205 210 :=
  table_rows p94_325_cell7_205_list (by decide +kernel)

private def p94_325_cell7_211_list (i : ℕ) : List Mark :=
  (if i < 214 then (if i < 212 then [⟨95,29,2,0⟩,⟨115,32,2,11892870633600⟩,⟨135,36,2,14386714285639⟩] else (if i < 213 then [⟨100,29,2,0⟩,⟨120,33,2,12019488589899⟩] else [⟨105,30,2,0⟩,⟨125,34,2,12138715309529⟩])) else (if i < 215 then [⟨110,31,2,0⟩,⟨130,35,2,12251132355799⟩] else (if i < 216 then [⟨115,32,2,0⟩,⟨135,36,2,12356941944323⟩] else [⟨120,33,2,0⟩,⟨140,36,3,12456413371496⟩])))
private theorem p94_325_cell7_211 : Rows 18 7 108 0 211 216 :=
  table_rows p94_325_cell7_211_list (by decide +kernel)

private def p94_325_cell7_217_list (i : ℕ) : List Mark :=
  (if i < 219 then (if i < 218 then [⟨125,34,2,0⟩] else [⟨130,35,2,0⟩]) else (if i < 220 then [⟨135,36,2,0⟩] else (if i < 221 then [⟨140,36,3,0⟩] else [⟨145,37,3,0⟩])))
private theorem p94_325_cell7_217 : Rows 18 7 108 0 217 221 :=
  table_rows p94_325_cell7_217_list (by decide +kernel)
theorem run7 : Rows 18 7 108 0 169 221 :=
  (add_rows p94_325_cell7_169 (add_rows p94_325_cell7_175 (add_rows p94_325_cell7_181 (add_rows p94_325_cell7_187 (add_rows p94_325_cell7_193 (add_rows p94_325_cell7_199 (add_rows p94_325_cell7_205 (add_rows p94_325_cell7_211 p94_325_cell7_217))))))))

private def p94_325_cell10_169_list (i : ℕ) : List Mark :=
  (if i < 172 then (if i < 170 then [⟨93,30,3,43720819295106⟩] else (if i < 171 then [⟨93,30,3,42370042279862⟩] else [⟨93,30,3,41070805311727⟩])) else (if i < 173 then [⟨93,30,3,39786623834424⟩] else (if i < 174 then [⟨93,30,3,38550074673297⟩] else [⟨93,30,3,37330452366259⟩])))
private theorem p94_325_cell10_169 : Rows 14 10 146 0 169 174 :=
  table_rows p94_325_cell10_169_list (by decide +kernel)

private def p94_325_cell10_175_list (i : ℕ) : List Mark :=
  (if i < 178 then (if i < 176 then [⟨93,30,3,36155295136596⟩] else (if i < 177 then [⟨93,30,3,34998572513770⟩] else [⟨93,30,3,33882980455238⟩])) else (if i < 179 then [⟨93,30,3,32786904367037⟩] else (if i < 180 then [⟨93,30,3,31729350983653⟩] else [⟨93,30,3,30692039381498⟩])))
private theorem p94_325_cell10_175 : Rows 14 10 146 0 175 180 :=
  table_rows p94_325_cell10_175_list (by decide +kernel)

private def p94_325_cell10_181_list (i : ℕ) : List Mark :=
  (if i < 184 then (if i < 182 then [⟨93,30,3,29690476990343⟩] else (if i < 183 then [⟨93,30,3,28709599679769⟩] else [⟨93,30,3,27762317713403⟩])) else (if i < 185 then [⟨93,30,3,26835885039840⟩] else (if i < 186 then [⟨93,30,3,25940713925788⟩] else [⟨93,30,3,25066414714726⟩])))
private theorem p94_325_cell10_181 : Rows 14 10 146 0 181 186 :=
  table_rows p94_325_cell10_181_list (by decide +kernel)

private def p94_325_cell10_187_list (i : ℕ) : List Mark :=
  (if i < 190 then (if i < 188 then [⟨93,30,3,24221504121182⟩] else (if i < 189 then [⟨93,30,3,23397306241696⟩] else [⟨93,30,3,22600502502311⟩])) else (if i < 191 then [⟨93,30,3,21824092206882⟩] else (if i < 192 then [⟨93,30,3,21073507323984⟩] else [⟨93,30,3,20342898744381⟩])))
private theorem p94_325_cell10_187 : Rows 14 10 146 0 187 192 :=
  table_rows p94_325_cell10_187_list (by decide +kernel)

private def p94_325_cell10_193_list (i : ℕ) : List Mark :=
  (if i < 196 then (if i < 194 then [⟨93,30,3,19636379871679⟩] else (if i < 195 then [⟨93,30,3,18949324753771⟩] else [⟨93,30,3,18285023377735⟩])) else (if i < 197 then [⟨93,30,3,17639576697320⟩] else (if i < 198 then [⟨93,30,3,17015401649371⟩] else [⟨93,30,3,16409438641563⟩])))
private theorem p94_325_cell10_193 : Rows 14 10 146 0 193 198 :=
  table_rows p94_325_cell10_193_list (by decide +kernel)

private def p94_325_cell10_199_list (i : ℕ) : List Mark :=
  (if i < 202 then (if i < 200 then [⟨93,30,3,15823564678762⟩] else (if i < 201 then [⟨93,30,3,15255238023054⟩] else [⟨93,30,3,14705674579352⟩])) else (if i < 203 then [⟨93,30,3,14172956261606⟩] else (if i < 204 then [⟨93,30,3,13657977649384⟩,⟨125,35,3,17337176923861⟩] else [⟨93,30,3,13159117187488⟩,⟨114,34,2,15213729243180⟩])))
private theorem p94_325_cell10_199 : Rows 14 10 146 0 199 204 :=
  table_rows p94_325_cell10_199_list (by decide +kernel)

private def p94_325_cell10_205_list (i : ℕ) : List Mark :=
  (if i < 208 then (if i < 206 then [⟨93,30,3,12676836538933⟩,⟨105,32,3,13974403407582⟩] else (if i < 207 then [⟨93,30,3,12209951932437⟩,⟨110,33,3,14119609332390⟩] else [⟨93,30,3,11758729461010⟩,⟨112,33,3,13599302917553⟩])) else (if i < 209 then [⟨93,30,3,11322182274928⟩,⟨100,31,3,11892870633600⟩,⟨120,35,2,13729924464088⟩] else (if i < 210 then [⟨93,30,3,10900265024087⟩,⟨105,32,3,12019488589899⟩,⟨125,35,3,13853287486518⟩] else [⟨93,30,3,10492298092744⟩,⟨110,33,3,12138715309529⟩,⟨130,36,3,13969518069410⟩])))
private theorem p94_325_cell10_205 : Rows 14 10 146 0 205 210 :=
  table_rows p94_325_cell10_205_list (by decide +kernel)

private def p94_325_cell10_211_list (i : ℕ) : List Mark :=
  (if i < 214 then (if i < 212 then [⟨95,30,3,10098163025216⟩,⟨100,31,3,10608245628656⟩,⟨115,34,3,12251132355799⟩,⟨135,37,3,14079036180624⟩] else (if i < 213 then [⟨100,31,3,10208452638144⟩,⟨110,33,3,11244477013716⟩,⟨120,35,2,11790786722732⟩] else [⟨105,32,3,10312130507385⟩,⟨120,35,2,11345924221259⟩,⟨126,36,3,12456413371496⟩])) else (if i < 215 then [⟨110,33,3,10409567173058⟩,⟨129,36,3,11985640642210⟩] else (if i < 216 then [⟨115,34,3,10501046570658⟩,⟨135,37,3,12074192641011⟩] else [⟨120,35,2,10100204480496⟩,⟨125,35,3,10586938437510⟩,⟨140,38,3,12157278259204⟩])))
private theorem p94_325_cell10_211 : Rows 14 10 146 0 211 216 :=
  table_rows p94_325_cell10_211_list (by decide +kernel)

private def p94_325_cell10_217_list (i : ℕ) : List Mark :=
  (if i < 219 then (if i < 218 then [⟨125,35,3,10181533303654⟩,⟨134,37,3,11170998673589⟩] else [⟨130,36,3,10257779526225⟩,⟨142,38,3,11245396202243⟩]) else (if i < 220 then [⟨135,37,3,10328920899096⟩] else (if i < 221 then [⟨140,38,3,10395441112825⟩] else [⟨145,39,3,10457165980375⟩])))
private theorem p94_325_cell10_217 : Rows 14 10 146 0 217 221 :=
  table_rows p94_325_cell10_217_list (by decide +kernel)
theorem run10 : Rows 14 10 146 0 169 221 :=
  (add_rows p94_325_cell10_169 (add_rows p94_325_cell10_175 (add_rows p94_325_cell10_181 (add_rows p94_325_cell10_187 (add_rows p94_325_cell10_193 (add_rows p94_325_cell10_199 (add_rows p94_325_cell10_205 (add_rows p94_325_cell10_211 p94_325_cell10_217))))))))

def Tier (s : ℕ) (m : ℝ) : Prop :=
  22 ≤ s ∨ 18 ≤ s ∧ 2.7 ≤ m ∨ 14 ≤ s ∧ 3.65 ≤ m

theorem angle14 {next : Bool} (hp : p.σ=5) (hc : RowCode s m L β ξ e)
    (hs : Tier s m) (hu : s < 26) (hl : j+76 ≤ i) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ e y v) :
    14 ≤ s ∧ 900 ≤ spanGap i j ∧ (k ≤ 24 → 920 ≤ spanGap i j) ∧
      (s < 22 → 920 ≤ spanGap i j ∧ (k ≤ 24 → 940 ≤ spanGap i j)) ∧
      (s < 18 → k ≤ 22 → 960 ≤ spanGap i j) := by
  have he := fromCell hn
  unfold Tier at hs
  cases hc with
  | short h =>
    have hs' : 22 ≤ s := by
      rcases hs with h|h|h <;> first | omega | norm_num at h
    have ht := force_gap hp hs' (by norm_num) (by norm_num) (by norm_num) hl hj hk run5 he
    rcases ht with ht|ht
    · omega
    norm_num [ask] at ht
    split_ifs at ht <;> omega
  | medium h =>
    have hs' : 18 ≤ s := by
      rcases hs with h|h|h <;> first | omega | norm_num at h
    have ht := force_gap hp hs' (by norm_num) (by norm_num) (by norm_num) hl hj hk run7 he
    rcases ht with ht|ht
    · omega
    norm_num [ask] at ht
    split_ifs at ht <;> omega
  | long h =>
    have hs' : 14 ≤ s := by
      rcases hs with h|h|h <;> omega
    have ht := force_gap hp hs' (by norm_num) (by norm_num) (by norm_num) hl hj hk run10 he
    rcases ht with ht|ht
    · omega
    norm_num [ask] at ht
    split_ifs at ht <;> omega

  | middle h _ => omega
  | late h => omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Guard14
end
end

/- V14NewAtlasEntryGrid5 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}


private def p94_326_block5_101_marks (i : ℕ) : List Mark :=
  (if i < 103 then (if i < 102 then [⟨66,22,1,74614149179006⟩,⟨124,33,2,108269043105497⟩] else [⟨66,22,1,77308279603730⟩,⟨136,36,2,116539645277179⟩]) else (if i < 104 then [⟨66,22,1,78598578123585⟩] else (if i < 105 then [⟨66,22,1,80858790506340⟩] else [⟨66,22,1,81812717490241⟩])))
private theorem p94_326_block5_101 : Rows 25 5 76 0 101 105 :=
  table_rows p94_326_block5_101_marks (by decide +kernel)

private def p94_326_block5_106_marks (i : ℕ) : List Mark :=
  (if i < 108 then (if i < 107 then [⟨66,22,1,83666656398554⟩] else [⟨66,22,1,84307082127309⟩]) else (if i < 109 then [⟨66,22,1,85782657552417⟩] else (if i < 110 then [⟨66,22,1,86133088919090⟩] else [⟨66,22,1,87253082880288⟩])))
private theorem p94_326_block5_106 : Rows 25 5 76 0 106 110 :=
  table_rows p94_326_block5_106_marks (by decide +kernel)

private def p94_326_block5_111_marks (i : ℕ) : List Mark :=
  (if i < 113 then (if i < 112 then [⟨66,22,1,87332194794684⟩] else [⟨66,22,1,88121584629581⟩]) else (if i < 114 then [⟨66,22,1,87950689337838⟩] else (if i < 115 then [⟨66,22,1,88431156625776⟩] else [⟨66,22,1,88028537432660⟩])))
private theorem p94_326_block5_111 : Rows 25 5 76 0 111 115 :=
  table_rows p94_326_block5_111_marks (by decide +kernel)

private def p94_326_block5_116_marks (i : ℕ) : List Mark :=
  (if i < 118 then (if i < 117 then [⟨66,22,1,88225354678169⟩] else [⟨66,22,1,87613069846628⟩]) else (if i < 119 then [⟨66,22,1,87549405037340⟩] else (if i < 120 then [⟨66,22,1,86747628062545⟩] else [⟨66,22,1,86450760239465⟩])))
private theorem p94_326_block5_116 : Rows 25 5 76 0 116 120 :=
  table_rows p94_326_block5_116_marks (by decide +kernel)

private def p94_326_block5_121_marks (i : ℕ) : List Mark :=
  (if i < 123 then (if i < 122 then [⟨66,22,1,85483811660447⟩] else [⟨66,22,1,84979550717099⟩]) else (if i < 124 then [⟨66,22,1,83870291269067⟩] else (if i < 125 then [⟨66,22,1,83188423815621⟩] else [⟨66,22,1,81963752279395⟩])))
private theorem p94_326_block5_121 : Rows 25 5 76 0 121 125 :=
  table_rows p94_326_block5_121_marks (by decide +kernel)

private def p94_326_block5_126_marks (i : ℕ) : List Mark :=
  (if i < 128 then (if i < 127 then [⟨66,22,1,81132263880199⟩] else [⟨66,22,1,79817156289947⟩]) else (if i < 129 then [⟨66,22,1,78867274697796⟩] else (if i < 130 then [⟨66,22,1,77489712009892⟩] else [⟨66,22,1,76449846965914⟩])))
private theorem p94_326_block5_126 : Rows 25 5 76 0 126 130 :=
  table_rows p94_326_block5_126_marks (by decide +kernel)

private def p94_326_block5_131_marks (i : ℕ) : List Mark :=
  (if i < 133 then (if i < 132 then [⟨66,22,1,75034032153578⟩] else [⟨66,22,1,73929623860019⟩]) else (if i < 134 then [⟨66,22,1,72491631464263⟩] else (if i < 135 then [⟨66,22,1,71336087647549⟩] else [⟨66,22,1,69885599880140⟩])))
private theorem p94_326_block5_131 : Rows 25 5 76 0 131 135 :=
  table_rows p94_326_block5_131_marks (by decide +kernel)

private def p94_326_block5_136_marks (i : ℕ) : List Mark :=
  (if i < 138 then (if i < 137 then [⟨66,22,1,68692974497918⟩] else [⟨66,22,1,67240622093322⟩]) else (if i < 139 then [⟨66,22,1,66021312244269⟩] else (if i < 140 then [⟨66,22,1,64574246966756⟩] else [⟨66,22,1,63339521107759⟩])))
private theorem p94_326_block5_136 : Rows 25 5 76 0 136 140 :=
  table_rows p94_326_block5_136_marks (by decide +kernel)

private def p94_326_block5_141_marks (i : ℕ) : List Mark :=
  (if i < 143 then (if i < 142 then [⟨66,22,1,61905957169051⟩] else [⟨66,22,1,60663669086100⟩]) else (if i < 144 then [⟨66,22,1,59248679584133⟩] else (if i < 145 then [⟨66,22,1,58007746895147⟩] else [⟨66,22,1,56617571682131⟩])))
private theorem p94_326_block5_141 : Rows 25 5 76 0 141 145 :=
  table_rows p94_326_block5_141_marks (by decide +kernel)

private def p94_326_block5_146_marks (i : ℕ) : List Mark :=
  (if i < 148 then (if i < 147 then [⟨66,22,1,55383780617198⟩] else [⟨66,22,1,54021820662474⟩]) else (if i < 149 then [⟨66,22,1,52802089146705⟩] else (if i < 150 then [⟨66,22,1,51473000811590⟩] else [⟨66,22,1,50271473355170⟩])))
private theorem p94_326_block5_146 : Rows 25 5 76 0 146 150 :=
  table_rows p94_326_block5_146_marks (by decide +kernel)

private def p94_326_block5_151_marks (i : ℕ) : List Mark :=
  (if i < 153 then (if i < 152 then [⟨66,22,1,48977326744111⟩] else [⟨66,22,1,47799187743344⟩]) else (if i < 154 then [⟨66,22,1,46543283704069⟩] else (if i < 155 then [⟨66,22,1,45391304741824⟩] else [⟨66,22,1,44174725247682⟩])))
private theorem p94_326_block5_151 : Rows 25 5 76 0 151 155 :=
  table_rows p94_326_block5_151_marks (by decide +kernel)

private def p94_326_block5_156_marks (i : ℕ) : List Mark :=
  (if i < 158 then (if i < 157 then [⟨66,22,1,43052773958408⟩] else [⟨66,22,1,41877731696944⟩]) else (if i < 159 then [⟨66,22,1,40787404300409⟩] else (if i < 160 then [⟨66,22,1,39654153637903⟩] else [⟨66,22,1,38598214682471⟩])))
private theorem p94_326_block5_156 : Rows 25 5 76 0 156 160 :=
  table_rows p94_326_block5_156_marks (by decide +kernel)

private def p94_326_block5_161_marks (i : ℕ) : List Mark :=
  (if i < 163 then (if i < 162 then [⟨66,22,1,37508145908553⟩] else [⟨66,22,1,36487300189954⟩]) else (if i < 164 then [⟨66,22,1,35440049914052⟩] else (if i < 165 then [⟨66,22,1,34456160289517⟩] else [⟨66,22,1,33452458624999⟩])))
private theorem p94_326_block5_161 : Rows 25 5 76 0 161 165 :=
  table_rows p94_326_block5_161_marks (by decide +kernel)

private def p94_326_block5_166_marks (i : ℕ) : List Mark :=
  (if i < 168 then (if i < 167 then [⟨66,22,1,32505538258256⟩] else [⟨66,22,1,31544528796346⟩]) else (if i < 169 then [⟨66,22,1,30635672877189⟩] else (if i < 170 then [⟨66,22,1,29717573307803⟩] else [⟨66,22,1,28846318286812⟩])))
private theorem p94_326_block5_166 : Rows 25 5 76 0 166 170 :=
  table_rows p94_326_block5_166_marks (by decide +kernel)

private def p94_326_block5_171_marks (i : ℕ) : List Mark :=
  (if i < 173 then (if i < 172 then [⟨66,22,1,27969950373946⟩] else [⟨66,22,1,27136781375087⟩]) else (if i < 174 then [⟨66,22,1,26301971773518⟩] else (if i < 175 then [⟨66,22,1,25506025719045⟩] else [⟨66,22,1,24711330497013⟩])))
private theorem p94_326_block5_171 : Rows 25 5 76 0 171 175 :=
  table_rows p94_326_block5_171_marks (by decide +kernel)

private def p94_326_block5_176_marks (i : ℕ) : List Mark :=
  (if i < 178 then (if i < 177 then [⟨66,22,1,23952692206589⟩] else [⟨66,22,1,23197681924277⟩]) else (if i < 179 then [⟨66,22,1,22475151925835⟩] else (if i < 180 then [⟨66,22,1,21758221407380⟩] else [⟨66,22,1,21071592514268⟩])))
private theorem p94_326_block5_176 : Rows 25 5 76 0 176 180 :=
  table_rows p94_326_block5_176_marks (by decide +kernel)

private def p94_326_block5_181_marks (i : ℕ) : List Mark :=
  (if i < 183 then (if i < 182 then [⟨66,22,1,20392087773253⟩] else [⟨67,23,1,20977581733818⟩]) else (if i < 184 then [⟨68,23,1,20293674439623⟩] else (if i < 185 then [⟨68,23,1,19636662585350⟩] else [⟨69,23,1,18989885577334⟩])))
private theorem p94_326_block5_181 : Rows 25 5 76 0 181 185 :=
  table_rows p94_326_block5_181_marks (by decide +kernel)

private def p94_326_block5_186_marks (i : ℕ) : List Mark :=
  (if i < 188 then (if i < 187 then [⟨69,23,1,18367552897008⟩] else [⟨70,23,1,17756139588226⟩]) else (if i < 189 then [⟨71,23,1,17167737562796⟩] else (if i < 190 then [⟨71,23,1,16590697075491⟩,⟨138,36,2,33921249607613⟩] else [⟨72,23,2,17007661805015⟩])))
private theorem p94_326_block5_186 : Rows 25 5 76 0 186 190 :=
  table_rows p94_326_block5_186_marks (by decide +kernel)

private def p94_326_block5_191_marks (i : ℕ) : List Mark :=
  (if i < 193 then (if i < 192 then [⟨73,24,1,16430484241051⟩] else [⟨73,24,1,15874090705045⟩,⟨135,35,2,29269093949012⟩]) else (if i < 194 then [⟨74,24,1,15330368901282⟩,⟨125,33,2,25757751295688⟩] else (if i < 195 then [⟨74,24,1,14805704160020⟩,⟨119,32,2,23722724312702⟩] else [⟨75,24,1,14293689428231⟩,⟨120,32,2,22908745144189⟩])))
private theorem p94_326_block5_191 : Rows 25 5 76 0 191 195 :=
  table_rows p94_326_block5_191_marks (by decide +kernel)

private def p94_326_block5_196_marks (i : ℕ) : List Mark :=
  (if i < 198 then (if i < 197 then [⟨76,24,1,13799708927320⟩,⟨121,33,1,22121668215579⟩] else [⟨76,24,1,13318240025614⟩,⟨122,33,2,22402556299194⟩]) else (if i < 199 then [⟨77,24,2,13611598508304⟩,⟨123,33,2,21626173563182⟩] else (if i < 200 then [⟨78,25,1,13132544726717⟩,⟨124,33,2,20871280794360⟩] else [⟨78,25,1,12670026204965⟩,⟨125,33,2,20141108643751⟩])))
private theorem p94_326_block5_196 : Rows 25 5 76 0 196 200 :=
  table_rows p94_326_block5_196_marks (by decide +kernel)

private def p94_326_block5_201_marks (i : ℕ) : List Mark :=
  (if i < 203 then (if i < 202 then [⟨79,25,1,12220299004427⟩,⟨126,34,1,19431779402466⟩] else [⟨79,25,1,11785800271783⟩,⟨127,34,2,19655686182159⟩]) else (if i < 204 then [⟨80,25,1,11363733266186⟩,⟨128,34,2,18958124813446⟩] else (if i < 205 then [⟨81,25,1,10956128545465⟩,⟨129,34,2,18283350604350⟩] else [⟨81,25,1,10560528317094⟩,⟨130,34,2,17628863189028⟩])))
private theorem p94_326_block5_201 : Rows 25 5 76 0 201 205 :=
  table_rows p94_326_block5_201_marks (by decide +kernel)

private def p94_326_block5_206_marks (i : ℕ) : List Mark :=
  (if i < 208 then (if i < 207 then [⟨82,25,2,10764161202198⟩,⟨131,35,1,16995743457377⟩] else [⟨82,25,2,10372364569597⟩,⟨132,35,2,17170772164125⟩]) else (if i < 209 then [⟨83,25,2,9993924326630⟩,⟨133,35,2,16549430986405⟩] else (if i < 210 then [⟨84,26,1,9627243576771⟩,⟨134,35,2,15947561016918⟩] else [⟨84,26,1,9272923943329⟩,⟨135,35,2,15365462044184⟩])))
private theorem p94_326_block5_206 : Rows 25 5 76 0 206 210 :=
  table_rows p94_326_block5_206_marks (by decide +kernel)

private def p94_326_block5_211_marks (i : ℕ) : List Mark :=
  (if i < 213 then (if i < 212 then [⟨85,26,1,8929850002165⟩,⟨136,36,2,15508642278482⟩] else [⟨85,26,1,8598525018455⟩,⟨137,36,2,14938427009405⟩]) else (if i < 214 then [⟨86,26,1,8277923986548⟩,⟨138,36,2,14386714285639⟩] else (if i < 215 then [⟨87,26,2,8417135237363⟩,⟨139,36,2,13853287486518⟩] else [⟨87,26,2,8100926207156⟩,⟨140,36,2,13337439053098⟩])))
private theorem p94_326_block5_211 : Rows 25 5 76 0 211 215 :=
  table_rows p94_326_block5_211_marks (by decide +kernel)

private def p94_326_block5_216_marks (i : ℕ) : List Mark :=
  (if i < 218 then (if i < 217 then [⟨88,26,2,7795589715272⟩,⟨141,37,2,13447889038635⟩] else [⟨88,26,2,7500502197570⟩,⟨142,37,2,12943705975647⟩]) else (if i < 219 then [⟨89,27,1,7215489044173⟩,⟨143,37,2,12456413371496⟩] else (if i < 220 then [⟨90,27,1,6940193962993⟩] else [⟨90,27,1,6674457372362⟩])))
private theorem p94_326_block5_216 : Rows 25 5 76 0 216 220 :=
  table_rows p94_326_block5_216_marks (by decide +kernel)

private def p94_326_block5_221_marks (i : ℕ) : List Mark :=
  (if i < 223 then (if i < 222 then [⟨91,27,1,6417909712449⟩] else [⟨91,27,1,6170221774209⟩]) else (if i < 224 then [⟨92,27,2,6259324611130⟩] else [⟨92,27,2,6016088825216⟩]))
private theorem p94_326_block5_221 : Rows 25 5 76 0 221 224 :=
  table_rows p94_326_block5_221_marks (by decide +kernel)
theorem cover5 : Rows 25 5 76 0 101 224 :=
  (add_rows p94_326_block5_101 (add_rows p94_326_block5_106 (add_rows p94_326_block5_111 (add_rows p94_326_block5_116 (add_rows p94_326_block5_121 (add_rows p94_326_block5_126 (add_rows p94_326_block5_131 (add_rows p94_326_block5_136 (add_rows p94_326_block5_141 (add_rows p94_326_block5_146 (add_rows p94_326_block5_151 (add_rows p94_326_block5_156 (add_rows p94_326_block5_161 (add_rows p94_326_block5_166 (add_rows p94_326_block5_171 (add_rows p94_326_block5_176 (add_rows p94_326_block5_181 (add_rows p94_326_block5_186 (add_rows p94_326_block5_191 (add_rows p94_326_block5_196 (add_rows p94_326_block5_201 (add_rows p94_326_block5_206 (add_rows p94_326_block5_211 (add_rows p94_326_block5_216 p94_326_block5_221))))))))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
end
end

/- V14NewAtlasEntryGrid7 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}


private def p94_327_block7_101_marks (i : ℕ) : List Mark :=
  (if i < 103 then (if i < 102 then [⟨66,24,2,90616185623442⟩] else [⟨66,24,2,93189964878722⟩]) else (if i < 104 then [⟨66,24,2,94386830269242⟩] else (if i < 105 then [⟨66,24,2,96543079462370⟩] else [⟨66,24,2,97418541663846⟩])))
private theorem p94_327_block7_101 : Rows 19 7 108 0 101 105 :=
  table_rows p94_327_block7_101_marks (by decide +kernel)

private def p94_327_block7_106_marks (i : ℕ) : List Mark :=
  (if i < 108 then (if i < 107 then [⟨66,24,2,99182060778154⟩] else [⟨66,24,2,99755848094506⟩]) else (if i < 109 then [⟨66,24,2,101146160357606⟩] else (if i < 110 then [⟨66,24,2,101433225085311⟩] else [⟨66,24,2,102470675475581⟩])))
private theorem p94_327_block7_106 : Rows 19 7 108 0 106 110 :=
  table_rows p94_327_block7_106_marks (by decide +kernel)

private def p94_327_block7_111_marks (i : ℕ) : List Mark :=
  (if i < 113 then (if i < 112 then [⟨66,24,2,102487253930876⟩] else [⟨66,24,2,103189135672562⟩]) else (if i < 114 then [⟨66,24,2,102948695827055⟩] else (if i < 115 then [⟨66,24,2,103334794076510⟩] else [⟨66,24,2,102853530123030⟩])))
private theorem p94_327_block7_111 : Rows 19 7 108 0 111 115 :=
  table_rows p94_327_block7_111_marks (by decide +kernel)

private def p94_327_block7_116_marks (i : ℕ) : List Mark :=
  (if i < 118 then (if i < 117 then [⟨66,24,2,102941838272212⟩] else [⟨66,24,2,102234486411779⟩]) else (if i < 119 then [⟨66,24,2,102046589606118⟩] else (if i < 120 then [⟨66,24,2,101131737089036⟩] else [⟨66,24,2,100688431387243⟩])))
private theorem p94_327_block7_116 : Rows 19 7 108 0 116 120 :=
  table_rows p94_327_block7_116_marks (by decide +kernel)

private def p94_327_block7_121_marks (i : ℕ) : List Mark :=
  (if i < 123 then (if i < 122 then [⟨66,24,2,99583946601064⟩] else [⟨66,24,2,98910194851052⟩]) else (if i < 124 then [⟨66,24,2,97638304794962⟩] else (if i < 125 then [⟨66,24,2,96758731594551⟩] else [⟨66,24,2,95341582315539⟩])))
private theorem p94_327_block7_121 : Rows 19 7 108 0 121 125 :=
  table_rows p94_327_block7_121_marks (by decide +kernel)

private def p94_327_block7_126_marks (i : ℕ) : List Mark :=
  (if i < 128 then (if i < 127 then [⟨66,24,2,94284948757099⟩] else [⟨66,24,2,92748753500776⟩]) else (if i < 129 then [⟨66,24,2,91543454704641⟩] else (if i < 130 then [⟨66,24,2,89914068358610⟩] else [⟨66,24,2,88591791948439⟩])))
private theorem p94_327_block7_126 : Rows 19 7 108 0 126 130 :=
  table_rows p94_327_block7_126_marks (by decide +kernel)

private def p94_327_block7_131_marks (i : ℕ) : List Mark :=
  (if i < 133 then (if i < 132 then [⟨66,24,2,86898054989329⟩] else [⟨66,24,2,85489237191997⟩]) else (if i < 134 then [⟨66,24,2,83758383755311⟩] else (if i < 135 then [⟨66,24,2,82294896040036⟩] else [⟨66,24,2,80555406027925⟩])))
private theorem p94_327_block7_131 : Rows 19 7 108 0 131 135 :=
  table_rows p94_327_block7_131_marks (by decide +kernel)

private def p94_327_block7_136_marks (i : ℕ) : List Mark :=
  (if i < 138 then (if i < 137 then [⟨66,24,2,79062996774554⟩] else [⟨66,24,2,77330189521425⟩]) else (if i < 139 then [⟨66,24,2,75822831168350⟩] else (if i < 140 then [⟨66,24,2,74106263126864⟩] else [⟨66,24,2,72593664476664⟩])))
private theorem p94_327_block7_136 : Rows 19 7 108 0 136 140 :=
  table_rows p94_327_block7_136_marks (by decide +kernel)

private def p94_327_block7_141_marks (i : ℕ) : List Mark :=
  (if i < 143 then (if i < 142 then [⟨66,24,2,70899966139134⟩] else [⟨66,24,2,69392125875030⟩]) else (if i < 144 then [⟨66,24,2,67728415590900⟩] else (if i < 145 then [⟨66,24,2,66232480922473⟩] else [⟨66,24,2,64603249695824⟩])))
private theorem p94_327_block7_141 : Rows 19 7 108 0 141 145 :=
  table_rows p94_327_block7_141_marks (by decide +kernel)

private def p94_327_block7_146_marks (i : ℕ) : List Mark :=
  (if i < 148 then (if i < 147 then [⟨66,24,2,63126769082732⟩] else [⟨66,24,2,61537141641798⟩]) else (if i < 149 then [⟨66,24,2,60085213310276⟩] else (if i < 150 then [⟨66,24,2,58538084479095⟩] else [⟨66,24,2,57116386654682⟩])))
private theorem p94_327_block7_146 : Rows 19 7 108 0 146 150 :=
  table_rows p94_327_block7_146_marks (by decide +kernel)

private def p94_327_block7_151_marks (i : ℕ) : List Mark :=
  (if i < 153 then (if i < 152 then [⟨66,24,2,55615304870863⟩] else [⟨66,24,2,54227164175289⟩]) else (if i < 154 then [⟨66,24,2,52773669636095⟩] else (if i < 155 then [⟨66,24,2,51423184905638⟩] else [⟨66,24,2,50019633686745⟩])))
private theorem p94_327_block7_151 : Rows 19 7 108 0 151 155 :=
  table_rows p94_327_block7_151_marks (by decide +kernel)

private def p94_327_block7_156_marks (i : ℕ) : List Mark :=
  (if i < 158 then (if i < 157 then [⟨66,24,2,48708820889866⟩] else [⟨66,24,2,47355704144345⟩]) else (if i < 159 then [⟨66,24,2,46087341908608⟩] else (if i < 160 then [⟨66,24,2,44786022002909⟩] else [⟨66,24,2,43561051987970⟩])))
private theorem p94_327_block7_156 : Rows 19 7 108 0 156 160 :=
  table_rows p94_327_block7_156_marks (by decide +kernel)

private def p94_327_block7_161_marks (i : ℕ) : List Mark :=
  (if i < 163 then (if i < 162 then [⟨66,24,2,42311251327262⟩] else [⟨66,24,2,41131436741587⟩]) else (if i < 164 then [⟨66,24,2,39933758754113⟩] else (if i < 165 then [⟨66,24,2,38799231375525⟩] else [⟨66,24,2,37652858039056⟩])))
private theorem p94_327_block7_161 : Rows 19 7 108 0 161 165 :=
  table_rows p94_327_block7_161_marks (by decide +kernel)

private def p94_327_block7_166_marks (i : ℕ) : List Mark :=
  (if i < 168 then (if i < 167 then [⟨66,24,2,36564524189718⟩] else [⟨66,24,2,35469398190264⟩]) else (if i < 169 then [⟨66,24,2,34426788955759⟩] else (if i < 170 then [⟨66,24,2,33381734719565⟩] else [⟨66,24,2,32385112468737⟩])))
private theorem p94_327_block7_166 : Rows 19 7 108 0 166 170 :=
  table_rows p94_327_block7_166_marks (by decide +kernel)

private def p94_327_block7_171_marks (i : ℕ) : List Mark :=
  (if i < 173 then (if i < 172 then [⟨66,24,2,31389615407277⟩] else [⟨66,24,2,30438062008000⟩]) else (if i < 174 then [⟨66,24,2,29490615664527⟩] else (if i < 175 then [⟨66,24,2,28583907204054⟩] else [⟨66,24,2,27683750381851⟩])))
private theorem p94_327_block7_171 : Rows 19 7 108 0 171 175 :=
  table_rows p94_327_block7_171_marks (by decide +kernel)

private def p94_327_block7_176_marks (i : ℕ) : List Mark :=
  (if i < 178 then (if i < 177 then [⟨66,24,2,26820602093184⟩] else [⟨66,24,2,25965999770591⟩]) else (if i < 179 then [⟨66,24,2,25145883274737⟩] else (if i < 180 then [⟨66,24,2,24335833346312⟩] else [⟨66,24,2,23557229402832⟩])))
private theorem p94_327_block7_176 : Rows 19 7 108 0 176 180 :=
  table_rows p94_327_block7_176_marks (by decide +kernel)

private def p94_327_block7_181_marks (i : ℕ) : List Mark :=
  (if i < 183 then (if i < 182 then [⟨66,24,2,22789924879241⟩] else [⟨67,24,2,22052020852976⟩]) else (if i < 184 then [⟨68,25,1,21326315172869⟩] else (if i < 185 then [⟨68,25,1,20627482178990⟩] else [⟨69,25,1,19941503568090⟩])))
private theorem p94_327_block7_181 : Rows 19 7 108 0 181 185 :=
  table_rows p94_327_block7_181_marks (by decide +kernel)

private def p94_327_block7_186_marks (i : ℕ) : List Mark :=
  (if i < 188 then (if i < 187 then [⟨69,25,1,19280772392103⟩] else [⟨70,25,1,18633283207511⟩]) else (if i < 189 then [⟨71,25,2,19040054366395⟩] else (if i < 190 then [⟨71,25,2,18394646011558⟩] else [⟨72,25,2,17772074626001⟩])))
private theorem p94_327_block7_186 : Rows 19 7 108 0 186 190 :=
  table_rows p94_327_block7_186_marks (by decide +kernel)

private def p94_327_block7_191_marks (i : ℕ) : List Mark :=
  (if i < 193 then (if i < 192 then [⟨73,25,2,17164008572907⟩] else [⟨73,25,2,16576982635312⟩]) else (if i < 194 then [⟨74,26,1,16004372955726⟩,⟨143,38,2,30228576063839⟩] else (if i < 195 then [⟨74,26,1,15451631078725⟩,⟨133,36,2,26680643224808⟩] else [⟨75,26,1,14913114095424⟩,⟨124,34,3,24604368217581⟩])))
private theorem p94_327_block7_191 : Rows 19 7 108 0 191 195 :=
  table_rows p94_327_block7_191_marks (by decide +kernel)

private def p94_327_block7_196_marks (i : ℕ) : List Mark :=
  (if i < 198 then (if i < 197 then [⟨76,26,2,15198608195319⟩,⟨137,37,2,26029224451564⟩] else [⟨76,26,2,14664393316807⟩,⟨126,35,2,22926838139086⟩]) else (if i < 199 then [⟨77,26,2,14148395325849⟩,⟨123,34,2,21117120570251⟩] else (if i < 200 then [⟨78,26,2,13646787171841⟩,⟨124,34,3,21349421927251⟩] else [⟨78,26,2,13162058146947⟩,⟨125,34,3,20597309544332⟩])))
private theorem p94_327_block7_196 : Rows 19 7 108 0 196 200 :=
  table_rows p94_327_block7_196_marks (by decide +kernel)

private def p94_327_block7_201_marks (i : ℕ) : List Mark :=
  (if i < 203 then (if i < 202 then [⟨79,26,2,12691287494533⟩,⟨126,35,2,19867268820914⟩] else [⟨79,26,2,12236491309072⟩,⟨127,35,2,19160984813722⟩]) else (if i < 204 then [⟨80,27,1,11795177768018⟩,⟨128,35,2,18475932689294⟩] else (if i < 205 then [⟨81,27,1,11368670913145⟩,⟨129,35,2,17813169152071⟩] else [⟨81,27,1,10955133151534⟩,⟨130,35,3,17987286296915⟩])))
private theorem p94_327_block7_201 : Rows 19 7 108 0 201 205 :=
  table_rows p94_327_block7_201_marks (by decide +kernel)

private def p94_327_block7_206_marks (i : ℕ) : List Mark :=
  (if i < 208 then (if i < 207 then [⟨82,27,2,11135677309200⟩,⟨131,35,3,17337176923861⟩] else [⟨82,27,2,10727611965086⟩,⟨132,36,2,16707448918778⟩]) else (if i < 209 then [⟨83,27,2,10333244603343⟩,⟨133,36,2,16098323586141⟩] else (if i < 210 then [⟨84,27,2,9951434359006⟩,⟨134,36,2,15508642278482⟩] else [⟨84,27,2,9582597861737⟩,⟨135,36,3,15644196163437⟩])))
private theorem p94_327_block7_206 : Rows 19 7 108 0 206 210 :=
  table_rows p94_327_block7_206_marks (by decide +kernel)

private def p94_327_block7_211_marks (i : ℕ) : List Mark :=
  (if i < 213 then (if i < 212 then [⟨85,27,2,9225734133762⟩,⟨136,36,3,15067140304694⟩] else [⟨85,27,2,8880929228633⟩,⟨137,37,2,14509129880547⟩]) else (if i < 214 then [⟨86,28,1,8547507959155⟩,⟨138,37,2,13969518069410⟩] else (if i < 215 then [⟨87,28,2,8670010379923⟩,⟨139,37,2,13447889038635⟩] else [⟨87,28,2,8342227107982⟩,⟨140,37,3,13551832835693⟩])))
private theorem p94_327_block7_211 : Rows 19 7 108 0 211 215 :=
  table_rows p94_327_block7_211_marks (by decide +kernel)

private def p94_327_block7_216_marks (i : ℕ) : List Mark :=
  (if i < 218 then (if i < 217 then [⟨88,28,2,8025616667211⟩,⟨141,37,3,13042239251698⟩] else [⟨88,28,2,7719793276095⟩,⟨142,37,3,12549911701668⟩]) else (if i < 219 then [⟨89,28,2,7424544045143⟩,⟨143,38,2,12074192641011⟩] else (if i < 220 then [⟨90,28,2,7139500165528⟩] else [⟨90,28,2,6864285250540⟩])))
private theorem p94_327_block7_216 : Rows 19 7 108 0 216 220 :=
  table_rows p94_327_block7_216_marks (by decide +kernel)

private def p94_327_block7_221_marks (i : ℕ) : List Mark :=
  (if i < 223 then (if i < 222 then [⟨91,28,2,6598710979453⟩] else [⟨91,28,2,6342434580815⟩]) else (if i < 224 then [⟨92,29,1,6095245446226⟩] else [⟨92,29,1,5856697392028⟩]))
private theorem p94_327_block7_221 : Rows 19 7 108 0 221 224 :=
  table_rows p94_327_block7_221_marks (by decide +kernel)
theorem cover7 : Rows 19 7 108 0 101 224 :=
  (add_rows p94_327_block7_101 (add_rows p94_327_block7_106 (add_rows p94_327_block7_111 (add_rows p94_327_block7_116 (add_rows p94_327_block7_121 (add_rows p94_327_block7_126 (add_rows p94_327_block7_131 (add_rows p94_327_block7_136 (add_rows p94_327_block7_141 (add_rows p94_327_block7_146 (add_rows p94_327_block7_151 (add_rows p94_327_block7_156 (add_rows p94_327_block7_161 (add_rows p94_327_block7_166 (add_rows p94_327_block7_171 (add_rows p94_327_block7_176 (add_rows p94_327_block7_181 (add_rows p94_327_block7_186 (add_rows p94_327_block7_191 (add_rows p94_327_block7_196 (add_rows p94_327_block7_201 (add_rows p94_327_block7_206 (add_rows p94_327_block7_211 (add_rows p94_327_block7_216 p94_327_block7_221))))))))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
end
end
