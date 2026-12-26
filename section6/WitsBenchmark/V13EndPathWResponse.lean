/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWGaussian_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}

variable {z τ : ℂ} {r : ℕ}

def rowMass (θ y : ℝ) (i : Fin 13) (t : ℝ) :=
  sourceW (phaseCut θ) i t*gauss (y-cellSeries θ i t)
def density0 (θ y : ℝ) := ∑ i, referenceW (rowMass θ y i)
def moment0 (θ y : ℝ) :=
  ∑ i, referenceW (fun t => rowMass θ y i t*cellSeries θ i t)
def fitted0 (θ y : ℝ) := moment0 θ y/density0 θ y
def momentDiff (θ y b : ℝ) (i : Fin 13) (t : ℝ) :=
  rowMass θ y i t*(cellSeries θ i t-b)
def complexDiff (θ y b : ℝ) (i : Fin 13) (z : ℂ) :=
  complexSource (phaseCut θ) i z*complexPhi (y-signalDisk i θ z)*(signalDisk i θ z-b)

theorem disk_receiver (ht : |θ-pinned| ≤ 0.000000035) (hz : ‖z‖ ≤ 3.5) (hb : |b| ≤ 45)
    (i : Fin 13) (y : ℝ) :
    ‖signalDisk i θ z-(b:ℂ)‖ ≤ 92 ∧
      ‖complexPhi (y-signalDisk i θ z)‖ < 2.1 := by
  have hh := disk_signal ht hz i
  have hk : ‖(b:ℂ)‖ ≤ 45 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  refine ⟨(norm_sub_le _ _).trans ((add_le_add hh.1 hk).trans (by norm_num)),(phi_bound ?_).2⟩
  simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using hh.2

theorem real_source (t : Fin 14 → ℝ) (i : Fin 13) (x : ℝ) :
    complexSource t i x = ((sourceW t i x:ℝ):ℂ) := by
  have he : complexNode t i x = ((pointW t i x:ℝ):ℂ) := by
    simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  rw [complexSource,he,sourceW,sourceShape,←mul_assoc]
  push_cast
  rfl

theorem real_phi (x : ℝ) : complexPhi x = ((gauss x:ℝ):ℂ) := by
  rw [complexPhi,gauss];push_cast;rfl

theorem difference_disk (ht : |θ-pinned| ≤ 0.000000035) (hb : |b| ≤ 45) (y : ℝ) (i : Fin 13) :
    DiskBound (momentDiff θ y b i) (complexDiff θ y b i) 11600 where
  diff := by
    have hh : Differentiable ℂ (signalDisk i θ) :=
      fun z => (signal_calculus i θ z).2.2.1.differentiableAt
    unfold complexDiff complexSource complexNode complexPhi
    fun_prop
  bound := by
    intro z hz
    have ha : ‖complexSource (phaseCut θ) i z‖ ≤ 60 :=
      (physical_disk (ht.trans (by norm_num)) i).bound z hz
    obtain ⟨he,hp⟩ := disk_receiver ht hz hb i y
    rw [complexDiff,norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul ha hp.le (norm_nonneg _) (by norm_num))
      he (norm_nonneg _) (by norm_num)).trans (by norm_num)
  agrees := by
    intro x _
    rw [complexDiff,real_source,profile_extension,←Complex.ofReal_sub,real_phi,
      ←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_mul,Complex.ofReal_re]
    rfl

end Wits.Gaussian.V13.FixedPath
