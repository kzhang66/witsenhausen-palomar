/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABCertificates

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def phaseOk (τ : ℂ) := ‖τ-(pinned:ℂ)‖ ≤ 0.004

theorem phase_origin : |pinned-pinned| ≤ 0.000000035 := by norm_num

theorem diskNode_real (i : Fin 13) (θ x : ℝ) :
    diskNode i θ x = ((pointW (phaseCut θ) i x:ℝ):ℂ) := by
  rw [diskNode,node_extension]
  simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]

theorem small_motion {a : ℝ} (ha : ‖Z-(a:ℂ)‖ ≤ b) (hh : |a| ≤ r) :
    ‖Z‖ ≤ b+r ∧ |Z.re| ≤ b+r ∧ |Z.im| ≤ b := by
  have hz := (norm_sub_norm_le Z (a:ℂ)).trans ha
  rw [Complex.norm_real,Real.norm_eq_abs] at hz
  have hZ : ‖Z‖ ≤ b+r := by linarith only [hz,hh]
  have hi := (Complex.abs_im_le_norm (Z-a)).trans ha
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  exact ⟨hZ,(Complex.abs_re_le_norm Z).trans hZ,hi⟩

theorem phase_node_bounds (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖diskNode i τ x‖ ≤ 50 ∧ |(diskNode i τ x).im| ≤ 0.00536 ∧
    ‖signalDisk i τ x‖ ≤ 45 ∧ |(signalDisk i τ x).im| ≤ 0.00556 ∧
    ‖diskLength i τ-(phaseLength pinned i:ℂ)‖ ≤ 0.00536 := by
  obtain ⟨hn,hl,hs⟩ := phase_changes ht hx i
  rw [diskNode_real,funext switch_zero] at hn
  have hh := phase_point phase_origin i hx
  have hg := (original_geometry phase_origin hh).2.1.1
  rw [from_cell phase_origin] at hg
  rw [profile_extension] at hs
  have h1 := small_motion hn (point_radius hx i)
  have h2 := small_motion hs hg.le
  unfold phaseOk at ht
  have he : diskLength i pinned = (phaseLength pinned i:ℂ) := length_extension _ _
  rw [he] at hl
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [ht,h1.1,h1.2.2,h2.1,h2.2.2,hl]

theorem length_disk_bound (ht : phaseOk τ) (i : Fin 13) :
    6.57 ≤ ‖diskLength i τ‖ ∧ ‖diskLength i τ‖ ≤ 9.05 := by
  have h := (phase_node_bounds ht (by norm_num : |(0:ℝ)| ≤ 1) i).2.2.2.2
  have hb := (abs_norm_sub_norm_le _ _).trans h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (width_pos phase_origin i)] at hb
  constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,
    (lengths phase_origin i).1,(lengths phase_origin i).2]

end Wits.Gaussian.V13.FixedPath
