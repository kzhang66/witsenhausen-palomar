/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem ampBody_bounds (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |ampBody θ i x| ≤ 3 ∧ |dotBody θ i x| ≤ 20 := by
  have hw := wide_mass ht i x
  have hp : |argW θ i x| ≤ 0.37 := by rw [abs_of_pos hw.1];exact hw.2
  have hd : |rateW θ i x| ≤ 1.48 := by
    linarith only [rateW_relative ht hx i,hw.2]
  have he := (phase_sizes ht hx i).2.2.2.2.2
  have hh := (rateE_bound ht hx i).le
  constructor
  · simp only [ampBody,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine le_trans (b:=(0.37:ℝ)*2*4) ?_ (by norm_num)
    gcongr
  rw [dotBody]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine le_trans (b:=(1.48:ℝ)*2*4+0.37*2*10) ?_ (by norm_num)
  gcongr

def ampSeam (θ : ℝ) (k : Fin 12) := sourcePdf (seam θ k)*cutSpeed θ k
def dotSeam (θ : ℝ) (k : Fin 12) :=
  (-seam θ k/25*sourcePdf (seam θ k)*cutSpeed θ k)*cutSpeed θ k+
    sourcePdf (seam θ k)*dotB θ k.succ.castSucc

theorem ampSeam_diff (θ : ℝ) (k : Fin 12) :
    HasDerivAt (fun t => ampSeam t k) (dotSeam θ k) θ :=
  ((source_derivative _).comp θ (argB_diff θ k.succ.castSucc)).mul
    (rateB_diff θ k.succ.castSucc)

theorem ampSeam_bounds (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    |ampSeam θ k| ≤ 1 ∧ |dotSeam θ k| ≤ 1 := by
  have hb := switch_control (disk_real ht) k.succ.castSucc
  have hv : |cutSpeed θ k| ≤ 1.34 := (Complex.abs_re_le_norm _).trans hb.1.le
  have ha : |dotB θ k.succ.castSucc| ≤ 0.02 := (Complex.abs_re_le_norm _).trans hb.2.le
  have hx : |seam θ k| ≤ 50 := by
    have he := (phase_sizes ht (by norm_num : |(1:ℝ)| ≤ 1) k.castSucc).1
    rwa [argX,(phase_endpoints θ k.castSucc).1] at he
  have hp := source_upper (seam θ k)
  have hh := sourcePdf_pos (seam θ k)
  constructor
  · rw [ampSeam,abs_mul,abs_of_pos hh]
    exact (mul_le_mul hp hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [dotSeam]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_div,abs_neg,abs_of_pos hh,abs_of_pos (by norm_num : (0:ℝ)<25)]
  refine le_trans (b:=(50:ℝ)/25*0.08*1.34*1.34+0.08*0.02) ?_ (by norm_num)
  gcongr

end Wits.Gaussian.V13.FixedPath
