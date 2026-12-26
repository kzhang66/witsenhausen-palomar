/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBridge
public import WitsBenchmark.PracPocketPattern

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.PacketEstimate
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Trace TableBound
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
variable {p : Parameters} {T f : ℝ → ℝ} {a b d e k l m n r t u v w x y z : ℝ}

open Geo
def InteriorList (f : ℝ → ℝ) := ∃ C : Finset ℝ, ∀ x, x ∈ C ↔ Center f x ∧ |x| ≤ 4

theorem previous (hc : InteriorList f) (ha : Center f a) (hw : |a| ≤ 4)
    (hleft : Next f b d) (hb : b < -4) (hd : -4 ≤ d) :
    ∃ z, Next f z a := by
  obtain ⟨C,hC⟩ := hc
  let D := (insert b C).filter (fun z => z < a)
  have hn : D.Nonempty := ⟨b,Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,hb.trans_le (abs_le.mp hw).1⟩⟩
  let z := D.max' hn
  have h := Finset.mem_filter.mp (D.max'_mem hn)
  have hz : Center f z := by
    rcases Finset.mem_insert.mp h.1 with he|he
    · exact (show z=b from he).symm ▸ hleft.1
    exact ((hC _).mp he).1
  have hbz : b ≤ z := Finset.le_max' D b (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,hb.trans_le (abs_le.mp hw).1⟩)
  refine ⟨z,hz,ha,h.2,?_⟩
  intro x hx hzx
  by_contra! hxa
  have hdx := hleft.2.2.2 x hx (hbz.trans_lt hzx)
  have hm := (hC x).mpr ⟨hx,abs_le.mpr ⟨hd.trans hdx,hxa.le.trans (abs_le.mp hw).2⟩⟩
  exact (not_le_of_gt hzx) (Finset.le_max' D _ (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem hm,hxa⟩))

theorem following (hc : InteriorList f) (ha : Center f a) (hw : |a| ≤ 4)
    (hright : Next f d b) (hd : d ≤ 4) (hb : 4 < b) :
    ∃ z, Next f a z := by
  obtain ⟨C,hC⟩ := hc
  let D := (insert b C).filter (fun z => a < z)
  have hn : D.Nonempty := ⟨b,Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,(abs_le.mp hw).2.trans_lt hb⟩⟩
  let z := D.min' hn
  have h := Finset.mem_filter.mp (D.min'_mem hn)
  have hz : Center f z := by
    rcases Finset.mem_insert.mp h.1 with he|he
    · exact (show z=b from he).symm ▸ hright.2.1
    exact ((hC _).mp he).1
  have hzb : z ≤ b := Finset.min'_le D b (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,(abs_le.mp hw).2.trans_lt hb⟩)
  refine ⟨z,ha,hz,h.2,?_⟩
  intro x hx hax
  by_contra! hxz
  have hxd : x ≤ d := le_of_not_gt (fun he =>
    (not_le_of_gt (hxz.trans_le hzb)) (hright.2.2.2 _ hx he))
  have hm := (hC x).mpr ⟨hx,abs_le.mpr ⟨(abs_le.mp hw).1.trans hax.le,hxd.trans hd⟩⟩
  exact (not_le_of_gt hxz) (Finset.min'_le D _ (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem hm,hax⟩))
end Wits.Gaussian.V14.PacketEstimate
