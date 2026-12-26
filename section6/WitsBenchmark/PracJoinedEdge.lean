/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEdgeIndex

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

structure GEdge (h : ℝ → ℝ) (a z : ℝ) (i j l r : ℤ) : Prop where
  step : 4.6 < z-a
  lo : R h a < 0.16
  hi : R h z < 0.16
  left : 0 ≤ balance h a ∧ balance h a ≤ 0.16
  right : 0 ≤ balance h z ∧ balance h z ≤ 0.16
  one : |site i-a| < 0.04
  two : |site j-z| < 0.04
  span : |site (j-i)-(z-a)| < 0.04
  large : 115 ≤ j-i
  first : 38 ≤ l ∧ l ≤ 88
  second : 38 ≤ r ∧ r ≤ 88
  take1 : ∀ d : ℤ, i < d → (takes h a z (site d) ↔ d ≤ i+l)
  take2 : ∀ d : ℤ, d < j → (takes h z a (site d) ↔ j-r ≤ d)

variable {i j l r d : ℤ}

theorem build_edge (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (haz : a < z) (hG : R h a < 0.16) (hZ : R h z < 0.16)
    {L U : Option ℝ} (hl : Street h a L (some z)) (hr : Street h z (some a) U)
    (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ l r, GEdge h a z (index a t) (index z t) l r ∧
      (∃ k, Counts (territory h a L (some z)) (index a t) k l) ∧
      (∃ k, Counts (territory h z (some a) U) (index z t) r k) := by
  obtain ⟨k,l,hh⟩ := actual_counts hc hm hb hg ha hl hG ht
  obtain ⟨r,m,hk⟩ := actual_counts hc hm hb hg hz hr hZ ht
  have hd := (separation hc hm hb hg ha hz haz.ne').2.2 hG hZ
  rw [abs_of_pos (sub_pos.mpr haz)] at hd
  have h1 := accounted hc hb hg a
  have h2 := accounted hc hb hg z
  have hf := (true_edge hc hm hb hg ha hz haz t).2 hG hZ
  refine ⟨l,r,⟨hd,hG,hZ,⟨h1.1,h1.2.1.trans hG.le⟩,⟨h2.1,h2.2.1.trans hZ.le⟩,
    index_dist a ht,index_dist z ht,gap_error a z t,hf,⟨hh.2.2.1,hh.2.2.2.1⟩,
    ⟨hk.1,hk.2.1⟩,fun d => face_right hh (index_dist a ht),fun d =>
    face_left hk (index_dist z ht)⟩,⟨k,hh⟩,⟨m,hk⟩⟩

theorem GEdge.separate (e : GEdge h a z i j l r) : l+r ≤ j-i-1 := by
  have hf := e.first
  have hs := e.large
  by_contra! hu
  have hh := (e.take1 (i+l) (by omega)).mpr le_rfl
  exact unique_taker hh ((e.take2 (i+l) (by omega)).mpr (by omega))

theorem GEdge.missing (e : GEdge h a z i j l r) (hij : j-i < 200)
    (hl : i+l < d) (hr : d < j-r) :
    betweenCost h a z (site d)=0.45 ∧ 2.72 < |site d-a| ∧ 2.72 < |site d-z| := by
  have h1 := e.first
  have h2 := e.second
  have ha : a < z := by linarith only [e.step]
  have hs : spare h a z (site d) = 0.45 := by
    rw [spare,if_pos]
    rw [abs_of_pos (sub_pos.mpr ha)]
    exact ⟨e.lo,e.hi,(close_edge hij e.span).le⟩
  obtain ⟨hp,hq⟩ := nobody ha.ne
    (fun hh => not_le_of_gt hl ((e.take1 d (by omega)).mp hh))
    (fun hh => not_le_of_gt hr ((e.take2 d (by omega)).mp hh))
  have hh := le_min hp.le hq.le
  rw [pair_cost ha.le,min_eq_right hh,hs]
  rw [hs,bid,if_pos e.lo] at hp
  rw [hs,bid,if_pos e.hi] at hq
  exact ⟨rfl,lt_of_not_ge (fun hu => lt_asymm hp (raw_active e.left.2 (abs_nonneg _) hu)),
    lt_of_not_ge (fun hu => lt_asymm hq (raw_active e.right.2 (abs_nonneg _) hu))⟩

end Wits.Gaussian.Local.Sites
