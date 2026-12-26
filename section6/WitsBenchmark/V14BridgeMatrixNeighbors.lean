/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.SharpContact

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MatrixProof
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
variable {θ a t x y z : ℝ} {v : Fin 14 → ℝ}
open Reference Trace Gain Remote
variable {T : ℝ → ℝ}

/-- The remote jumps and local finiteness provide actual neighbors on both
    sides of every point, regardless of whether that point is a switch. -/
theorem straddling (ht : T ∈ classical.canonical) (x : ℝ) :
    ∃ l r, l ∈ jumps T ∧ r ∈ jumps T ∧ l < x ∧ x < r := by
  have hh := theorem_3_2 (p:=classical) (by norm_num [classical]) (by norm_num [classical]) ht
  obtain ⟨s,hs,⟨r,hr,hj⟩,⟨l,hl,hk⟩⟩ := ((eventually_gt_atTop |x|).and hh).exists
  have hp (u : ℝ) : 0 ≤ 1.075/classical.σ^2*|u| := by positivity
  exact ⟨l,r,show leftSignal T l < T l from sub_pos.mp ((hp _).trans_lt hk),
    show leftSignal T r < T r from sub_pos.mp ((hp _).trans_lt hj),
    hl.2.trans (by linarith only [hs,neg_le_abs x]),((le_abs_self x).trans_lt hs).trans hr.1⟩

theorem finite_jumps (ht : T ∈ classical.canonical) (a b : ℝ) :
    (jumps T ∩ Icc a b).Finite := by
  obtain ⟨C,hC⟩ := Sharp.compact_jumps ht (max |a| |b|)
  refine (C.finite_toSet.image (fun q : jumps T => q.val)).subset ?_
  intro z hz
  refine ⟨⟨z,hz.1⟩,hC ⟨z,hz.1⟩ ?_,rfl⟩
  change |z| ≤ max |a| |b|
  rw [abs_le]
  exact ⟨(neg_le.mpr ((neg_le_abs a).trans (le_max_left _ _))).trans hz.2.1,
    hz.2.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

def Next (T : ℝ → ℝ) (a b : ℝ) :=
  a < b ∧ ∀ x ∈ Ioo a b, x ∉ jumps T

theorem neighbors (ht : T ∈ classical.canonical) (x : ℝ) :
    (∃ l ∈ jumps T, Next T l x) ∧ (∃ r ∈ jumps T, Next T x r) := by
  obtain ⟨l,r,hl,hr,ha,hb⟩ := straddling ht x
  constructor
  · have hf : (jumps T ∩ Ico l x).Finite :=
      (finite_jumps ht l x).subset (inter_subset_inter_right _ Ico_subset_Icc_self)
    obtain ⟨w,hw,hmax⟩ := hf.toFinset.exists_max_image id
      ⟨l,hf.mem_toFinset.mpr ⟨hl,le_rfl,ha⟩⟩
    simp only [Set.Finite.mem_toFinset,id_eq] at hw hmax
    refine ⟨w,hw.1,hw.2.2,?_⟩
    intro z hz hj
    exact not_le_of_gt hz.1 (hmax z ⟨hj,hw.2.1.trans hz.1.le,hz.2⟩)
  have hf : (jumps T ∩ Ioc x r).Finite :=
    (finite_jumps ht x r).subset (inter_subset_inter_right _ Ioc_subset_Icc_self)
  obtain ⟨w,hw,hmin⟩ := hf.toFinset.exists_min_image id
    ⟨r,hf.mem_toFinset.mpr ⟨hr,hb,le_rfl⟩⟩
  simp only [Set.Finite.mem_toFinset,id_eq] at hw hmin
  refine ⟨w,hw.1,hw.2.1,?_⟩
  intro z hz hj
  exact not_le_of_gt hz.2 (hmin z ⟨hj,hz.1,hz.2.le.trans hw.2.2⟩)

theorem next_cont (ht : T ∈ classical.canonical) {a b : ℝ} (he : Next T a b) :
    ContinuousOn T (Ioo a b) := by
  have hm := (target ht).inc.monotone
  intro x hx
  have hh : leftSignal T x ≤ T x := by
    apply csSup_le (Set.Nonempty.image T nonempty_Iio)
    rintro _ ⟨y,hy,rfl⟩
    exact hm (le_of_lt hy)
  have hs : leftSignal T x = T x :=
    hh.antisymm (not_lt.mp (show ¬leftSignal T x < T x from he.2 x hx))
  have hl : Tendsto T (𝓝[<] x) (𝓝 (leftSignal T x)) := hm.tendsto_nhdsLT x
  rw [hs] at hl
  exact (continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp hl,continuousWithinAt_Ioi_iff_Ici.mp
      (ht.2.2 x)⟩).continuousWithinAt
end Wits.Gaussian.V14.MatrixProof
