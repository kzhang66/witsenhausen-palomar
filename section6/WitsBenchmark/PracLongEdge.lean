/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMixedSum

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

variable {i j k' : ℤ} {S : Finset ℤ} {q F : ℤ → ℝ}

theorem separate99 (hij : 200 ≤ j-i) (hk : |k'-i| ≤ 99) : 99 < |k'-j| := by
  rw [abs_le] at hk
  rw [lt_abs]
  omega

theorem opposite_long (h1 : |site (j-i)-(z-a)| < 0.04) (h2 : 200 ≤ j-i)
    (hi : |site i-a| < 0.04) (hk : |k'-i| ≤ 99) :
    3.96 < |site k'-z| := by
  have hd := long_edge h2 h1
  have hv := near99 hi hk
  have hh := abs_sub_le z (site k') a
  rw [abs_sub_comm z (site k')] at hh
  linarith only [hd,hv,hh,le_abs_self (z-a)]

theorem opposite_price (hw : 0 ≤ balance h z) (hx : 3.96 ≤ |x-z|) :
    0.45 < bid h z x := by
  unfold bid
  split
  · rw [rawG,min_eq_right (by linarith : 3.45 ≤ |x-z|)]
    exact (endpoint_row hw).1
  next hD =>
    linarith only [d_lower (d_bin (le_of_not_gt hD)) |x-z|,
      pow_le_pow_left₀ (by norm_num) hx 2]

theorem long_noninterference (hW : 0 ≤ balance h z)
    (h1 : |site (j-i)-(z-a)| < 0.04) (h2 : 200 ≤ j-i)
    (hi : |site i-a| < 0.04) (hk : |k'-i| ≤ 99) :
    ¬takes h z a (site k') := by
  intro hh
  exact not_le_of_gt (opposite_price hW (opposite_long h1 h2 hi hk).le)
    (hh.1.trans (spare_bounds _ _ _ _).2)

def supplement (i j : ℤ) := extra (0.04*((↑|j-i|:ℝ)+1))

theorem price99 (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, Facing h a (site j) w) (hq : ∀ j ∈ S, 0 ≤ q j)
    (hS : ∀ j ∈ S, |j-i| ≤ 99)
    (hh : ∀ j ∈ S, restraint h a (site j) ≤ F j)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hw : 0 ≤ w) :
    budget S q (fun _ => 0.35)+min (0.0145*x) (budget S q (supplement i)) ≤
      budget S q F+y*w := by
  have h0 := budget_le hq (u:=fun _ => 0.35)
    (fun j hj => (restraint_bounds h a (site j)).1.trans (hh j hj))
  have h1 (hu : w < 0.0145) :
      budget S q (fun _ => 0.35) + budget S q (supplement i) ≤ budget S q F := by
    have hl := budget_le hq (u:=fun j => 0.35+supplement i j)
      (fun j hj => (long_payment hG (hf j hj) hi (hS j hj) hu).trans (hh j hj))
    simp only [budget,mul_add,Finset.sum_add_distrib] at hl
    exact hl
  have hm := common_extra hx hxy le_rfl hw h0 h1
  rw [mul_zero,add_zero,sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 0.0145),mul_comm x,min_comm] at hm
  exact hm

theorem two_lengths (hG : R h a < 0.16) (hZ : R h z < 0.16)
    (haz : a < z) (hij : j-i < 200) (he : |site (j-i)-(z-a)| < 0.04) (k : ℤ) :
    0.35+supplement i k ≤ spare h a z (site k) ∧ spare h a z (site k)=0.45 := by
  have hh := close_edge hij he
  rw [spare,abs_of_pos (sub_pos.mpr haz),if_pos ⟨hG,hZ,hh.le⟩]
  exact ⟨by unfold supplement extra;apply le_trans (add_le_add le_rfl (min_le_left _ _));norm_num,rfl⟩

end Wits.Gaussian.Local.Sites
