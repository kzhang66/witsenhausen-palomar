/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingNearTiedGap
public import WitsBenchmark.V14SavingOuterTiltPrefix

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near

structure Bands (a L A m M β ξ c : ℝ) : Prop where
  range : L ∈ Icc m M
  weight : WeightBand a m β
  labor : ξ ∈ Icc (0:ℝ) 0.25
  radius : RadiusOK a L c
  code : (m=1.9 ∧ M=2.7 ∧ ξ=0.25 ∧ c=0.26 ∧ a<20) ∨
    (m=2.7 ∧ M=3.65 ∧ ξ=0.15 ∧ c=0.35 ∧ a<20) ∨
    ((m=3.65 ∧ a<20 ∨ m=minLength a ∧ 20 ≤ a) ∧ M=maxLength A ∧ ξ=0 ∧ c=0.46)

variable {A L M β ξ c D V : ℝ} {i j k i' : ℕ}

theorem band_select (hi : IncomingData T f r a) (ha : a ≤ A) :
    ∃ m M β ξ c, Bands a (a-r) A m M β ξ c := by
  have hl := hi.length.1
  have hu := hi.length.2.trans (limits_monotone ha)
  by_cases h : a<20
  · rw [minLength,if_pos (show a<25 by linarith)] at hl
    rcases le_or_gt (a-r) 2.7 with hx|hx
    · exact ⟨1.9,2.7,0.125,0.25,0.26,⟨hl,hx⟩,Or.inl ⟨h,Or.inl ⟨rfl,rfl⟩⟩,
        ⟨by norm_num,le_rfl⟩,Or.inl ⟨h,hx,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl,h⟩⟩
    rcases le_or_gt (a-r) 3.65 with hy|hy
    · exact ⟨2.7,3.65,0.175,0.15,0.35,⟨hx.le,hy⟩,Or.inl ⟨h,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,
        ⟨by norm_num,by norm_num⟩,Or.inr (Or.inl ⟨h,hy,rfl⟩),Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,h⟩)⟩
    exact ⟨3.65,maxLength A,0.25,0,0.46,⟨hy.le,hu⟩,Or.inl ⟨h,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩,
      ⟨le_rfl,by norm_num⟩,Or.inr (Or.inr rfl),Or.inr (Or.inr ⟨Or.inl ⟨rfl,h⟩,rfl,rfl,rfl⟩)⟩
  have h' := le_of_not_gt h
  have hw : ∃ β, WeightBand a (minLength a) β := by
    rcases lt_or_ge a 25 with ht|ht
    · exact ⟨0.15,Or.inr (Or.inl ⟨h',ht,if_pos ht,rfl⟩)⟩
    exact ⟨0.20,Or.inr (Or.inr ⟨ht,if_neg (not_lt.mpr ht),rfl⟩)⟩
  obtain ⟨β,hβ⟩ := hw
  exact ⟨minLength a,maxLength A,β,0,0.46,⟨hl,hu⟩,hβ,⟨le_rfl,by norm_num⟩,
    Or.inr (Or.inr rfl),Or.inr (Or.inr ⟨Or.inr ⟨rfl,h'⟩,rfl,rfl,rfl⟩)⟩

theorem grid_box (hi : i < 124) (ha : a ∈ Icc (centerLo i) (centerHi i))
    (hb : Bands a (a-r) (centerHi i) m M β ξ c)
    (hc : TieBox j k i' q D V) :
    Box a q r (centerLo i) (centerHi i) (node k) (node k+0.025) M ξ c := by
  have hl : (48:ℝ) ≤ k := by exact_mod_cast hc.offset.1
  have hu : (k:ℝ) ≤ 229 := by exact_mod_cast hc.offset.2
  refine ⟨ha,end_values hi,Ico_subset_Icc_self hc.qCell,?_,hb.range.2,hb.labor,hb.radius⟩
  unfold node
  constructor <;> linarith only [hl,hu]


end Wits.Gaussian.V14.Geo.OuterTrial
