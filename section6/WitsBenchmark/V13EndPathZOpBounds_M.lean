/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathZOperator

@[expose] public section

/-! ### V13EndPathZOpBounds -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

theorem numerical_limit {a : ℝ} {m n : ℕ} (ha : a ≤ (m:ℝ)/arcScale)
    (hw : 100*m < n*arcScale) : a < (n:ℝ)/100 := by
  have he : 100*(m:ℝ) < n*arcScale := by exact_mod_cast hw
  refine ha.trans_lt ?_
  rw [div_lt_div_iff₀ arith_scale (by norm_num)]
  linarith

theorem switch_control (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (j : Fin 14) :
    ‖phaseOp (indexCut j) (phaseD τ)‖ < 1.34 ∧
    ‖phaseOp (indexCut j) (phaseS τ)‖ < 0.02 := by
  obtain ⟨_,hd,hs⟩ := phase_controls ht
  obtain ⟨h₁,h₂⟩ := cut_disk_check j
  exact ⟨(numerical_limit (norm_phaseOp _ hd) h₁).trans_le (by norm_num),
    (numerical_limit (norm_phaseOp _ hs) h₂).trans_le (by norm_num)⟩

theorem span_control (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (i : Fin 13) :
    ‖phaseOp (intervalRow i) (phaseD τ)‖ < 1.34 ∧
    ‖phaseOp (intervalRow i) (phaseS τ)‖ < 0.02 := by
  obtain ⟨_,hd,hs⟩ := phase_controls ht
  obtain ⟨h₁,h₂⟩ := interval_disk_check i
  exact ⟨(numerical_limit (norm_phaseOp _ hd) h₁).trans_le (by norm_num),
    (numerical_limit (norm_phaseOp _ hs) h₂).trans_le (by norm_num)⟩

def offT (z : ℂ) (k : ℕ) := if k = 0 then 0 else rowT z k

theorem off_control (hz : ‖z‖ ≤ 3.5) : boundedZ (offT z) bandT := by
  intro k
  by_cases h : k = 0
  · simp [offT,bandT,h]
  · simp only [offT,bandT,if_neg h]
    exact T_major (hz.trans (by norm_num)) _

theorem off_constant (g : ℕ → ℂ) (i : Fin 13) (z : ℂ) :
    doubleOp i g (rowT z) - phaseOp (indexU i 0) g = doubleOp i g (offT z) := by
  unfold doubleOp
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (n:=10)]
  simp only [offT,rowT,Fin.val_zero,Fin.val_succ,if_true,Nat.succ_ne_zero,if_false,
    Tdisk,mul_zero,mul_one,zero_add,add_sub_cancel_left]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathZOpDiff -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

theorem sArg_deriv (τ : ℂ) : HasDerivAt sArg 250 τ := by
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' τ).sub_const (pinned:ℂ)).div_const (0.004:ℂ))) (Eq.symm ?_)
  norm_num

theorem ph_first (τ : ℂ) (k : ℕ) : HasDerivAt (fun a => phaseT a k) (phaseD τ k) τ :=
  (first_T k (sArg τ)).comp τ (sArg_deriv τ)

theorem ph_second (τ : ℂ) (k : ℕ) : HasDerivAt (fun a => phaseD a k) (phaseS τ k) τ :=
  ((second_T k (sArg τ)).comp τ (sArg_deriv τ)).mul_const _

theorem phaseOp_diff {g : ℂ → ℕ → ℂ} {dg : ℕ → ℂ} (a : ℕ → ℤ)
    (hg : ∀ k, HasDerivAt (fun t => g t k) (dg k) τ) :
    HasDerivAt (fun t => phaseOp a (g t)) (phaseOp a dg) τ :=
  (HasDerivAt.sum (u:=Finset.range 21) (A:=fun j t => (a j:ℂ)*g t j)
    (fun j _ => (hg j).const_mul (a j:ℂ))).div_const _

theorem phase_diff {g : ℂ → ℕ → ℂ} {dg : ℕ → ℂ} (h : ℕ → ℂ)
    (hg : ∀ k, HasDerivAt (fun t => g t k) (dg k) τ) (i : Fin 13) :
    HasDerivAt (fun t => doubleOp i (g t) h) (doubleOp i dg h) τ :=
  HasDerivAt.sum (u:=Finset.univ) (A:=fun k : Fin 11 => fun t =>
    phaseOp (indexU i k) (g t)*h k.val)
    (fun k _ => (phaseOp_diff (g:=g) (indexU i k) hg).mul_const (h k.val))

theorem row_diff {h : ℂ → ℕ → ℂ} {dh : ℕ → ℂ} (g : ℕ → ℂ)
    (hh : ∀ k, HasDerivAt (fun t => h t k) (dh k) z) (i : Fin 13) :
    HasDerivAt (fun t => doubleOp i g (h t)) (doubleOp i g dh) z :=
  HasDerivAt.sum (u:=Finset.univ) (A:=fun k : Fin 11 => fun t =>
    phaseOp (indexU i k) g*h t k.val)
    (fun k _ => (hh k.val).const_mul _)

def signalDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseT τ) (rowT z)
def velocityDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseD τ) (rowT z)
def accelerationDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseS τ) (rowT z)
def slopeDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseT τ) (rowD z)
def curveDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseT τ) (rowS z)
def mixedDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseD τ) (rowD z)

theorem signal_calculus (i : Fin 13) (τ z : ℂ) :
    HasDerivAt (fun a => signalDisk i a z) (velocityDisk i τ z) τ ∧
    HasDerivAt (fun a => velocityDisk i a z) (accelerationDisk i τ z) τ ∧
    HasDerivAt (signalDisk i τ) (slopeDisk i τ z) z ∧
    HasDerivAt (slopeDisk i τ) (curveDisk i τ z) z ∧
    HasDerivAt (fun a => slopeDisk i a z) (mixedDisk i τ z) τ :=
  ⟨phase_diff (g:=phaseT) (rowT z) (ph_first τ) i,
    phase_diff (g:=phaseD) (rowT z) (ph_second τ) i,
    row_diff (h:=rowT) (phaseT τ) (dh:=rowD z) (fun k => first_T k z) i,
    row_diff (h:=rowD) (phaseT τ) (dh:=rowS z) (fun k => second_T k z) i,
    phase_diff (g:=phaseT) (rowD z) (ph_first τ) i⟩

end Wits.Gaussian.V13.FixedPath
end
end
