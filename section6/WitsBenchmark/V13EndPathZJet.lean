/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZEntireWidth

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

def diskLength (i : Fin 13) (τ : ℂ) := phaseOp (intervalRow i) (phaseT τ)
def lengthRate (i : Fin 13) (τ : ℂ) := phaseOp (intervalRow i) (phaseD τ)
def diskNode (i : Fin 13) (τ z : ℂ) := nodeOp i (phaseT τ) z
def nodeRate (i : Fin 13) (τ z : ℂ) := nodeOp i (phaseD τ) z
def ell (i : Fin 13) (τ z : ℂ) :=
  velocityDisk i τ z-nodeRate i τ z*slopeDisk i τ z*2/diskLength i τ

theorem disk_derivatives (i : Fin 13) (τ z : ℂ) :
    HasDerivAt (diskLength i) (lengthRate i τ) τ ∧
    HasDerivAt (lengthRate i) (phaseOp (intervalRow i) (phaseS τ)) τ ∧
    HasDerivAt (fun a => diskNode i a z) (nodeRate i τ z) τ ∧
    HasDerivAt (fun a => nodeRate i a z) (nodeOp i (phaseS τ) z) τ :=
  ⟨phaseOp_diff (g:=phaseT) _ (ph_first τ),phaseOp_diff (g:=phaseD) _ (ph_second τ),
    node_diff (g:=phaseT) (ph_first τ) _ _,node_diff (g:=phaseD) (ph_second τ) _ _⟩

theorem phase_disk_geometry (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (hx : |x| ≤ 1)
    (i : Fin 13) :
    ‖deriv (fun a => diskNode i a x) τ‖ < 1.34 ∧
    ‖deriv (diskLength i) τ‖ < 1.34 ∧
    ‖deriv (fun a => signalDisk i a x) τ‖ < 1.39 ∧
    ‖deriv (deriv (fun a => diskNode i a x)) τ‖ < 0.02 ∧
    ‖deriv (deriv (diskLength i)) τ‖ < 0.02 ∧
    ‖deriv (deriv (fun a => signalDisk i a x)) τ‖ < 0.02 := by
  have hn : deriv (fun a => diskNode i a x) = (fun a => nodeRate i a x) :=
    funext fun a => (disk_derivatives i a x).2.2.1.deriv
  have hl : deriv (diskLength i) = lengthRate i :=
    funext fun a => (disk_derivatives i a x).1.deriv
  have hs : deriv (fun a => signalDisk i a x) = (fun a => velocityDisk i a x) :=
    funext fun a => (signal_calculus i a x).1.deriv
  rw [hn,hl,hs,(disk_derivatives i τ x).2.2.2.deriv,(disk_derivatives i τ x).2.1.deriv,
    (signal_calculus i τ x).2.1.deriv]
  exact ⟨node_real_bound (g:=phaseD τ) (fun j => (switch_control ht j).1) hx i,
    (span_control ht i).1,(analytic_velocity ht hx i).1,
    node_real_bound (g:=phaseS τ) (fun j => (switch_control ht j).2) hx i,
    (span_control ht i).2,(analytic_velocity ht hx i).2⟩

theorem norm_length (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    6.58 < ‖diskLength i θ‖ ∧ ‖diskLength i θ‖ < 9.04 := by
  have hh := length_full ht i
  rw [diskLength,length_extension,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < phaseLength θ i)]
  exact hh

theorem ell_limit (ht : |θ-pinned| ≤ 0.004) (hz : ‖z‖ ≤ 3.5) (i : Fin 13) :
    ‖ell i θ z‖ < 4 := by
  obtain ⟨_,hv,hs,_⟩ := analytic_cell (disk_real ht) hz i
  have hn : ‖nodeRate i θ z‖ < 3.7 := node_complex_bound (disk_real ht) hz i
  have hl := (norm_length ht i).1
  rw [ell]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_div,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have h₀ : ‖nodeRate i θ z‖*‖slopeDisk i θ z‖*2/‖diskLength i θ‖ ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < ‖diskLength i θ‖)]
    linarith [mul_le_mul hn.le hs.le (norm_nonneg _) (by norm_num)]
  linarith

end Wits.Gaussian.V13.FixedPath
