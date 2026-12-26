/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZProfileBounds
public import WitsBenchmark.V13EndPathZAnalyticSource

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

def nodeOp (i : Fin 13) (g : ℕ → ℂ) (z : ℂ) :=
  phaseOp (intervalRow i) g/2*z+
    (phaseOp (indexCut i.succ) g+phaseOp (indexCut i.castSucc) g)/2

theorem interval_op (i : Fin 13) (g : ℕ → ℂ) :
    phaseOp (intervalRow i) g =
      phaseOp (indexCut i.succ) g-phaseOp (indexCut i.castSucc) g := by
  simp only [phaseOp,intervalRow,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,sub_div]

theorem length_extension (i : Fin 13) (θ : ℝ) :
    phaseOp (intervalRow i) (phaseT θ) = (phaseLength θ i:ℂ) := by
  rw [interval_op,indexCut,indexCut,original_extension,original_extension,phaseLength,Complex.ofReal_sub]
  rfl

theorem node_extension (i : Fin 13) (θ : ℝ) (z : ℂ) :
    nodeOp i (phaseT θ) z = complexNode (phaseCut θ) i z := by
  rw [nodeOp,length_extension,indexCut,indexCut,original_extension,original_extension]
  unfold complexNode phaseCut phaseLength spanW
  push_cast
  rfl

theorem node_diff {g : ℂ → ℕ → ℂ} {dg : ℕ → ℂ}
    (hg : ∀ k, HasDerivAt (fun t => g t k) (dg k) τ) (i : Fin 13) (z : ℂ) :
    HasDerivAt (fun a => nodeOp i (g a) z) (nodeOp i dg z) τ := by
  have ha := phaseOp_diff (g:=g) (indexCut i.succ) hg
  have hb := phaseOp_diff (g:=g) (indexCut i.castSucc) hg
  have hc := phaseOp_diff (g:=g) (intervalRow i) hg
  exact ((hc.div_const 2).mul_const z).add ((ha.add hb).div_const 2)

theorem node_real_bound {g : ℕ → ℂ} {a : ℝ}
    (hg : ∀ j, ‖phaseOp (indexCut j) g‖ < a) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖nodeOp i g x‖ < a := by
  have h₁ : 0 ≤ (1+x)/2 := by linarith [(abs_le.mp hx).1]
  have h₂ : 0 ≤ (1-x)/2 := by linarith [(abs_le.mp hx).2]
  have he : nodeOp i g x = phaseOp (indexCut i.succ) g*(((1+x)/2:ℝ):ℂ)+
      phaseOp (indexCut i.castSucc) g*(((1-x)/2:ℝ):ℂ) := by
    rw [nodeOp,interval_op];push_cast;ring
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg h₁,abs_of_nonneg h₂]
  let m := max ‖phaseOp (indexCut i.succ) g‖ ‖phaseOp (indexCut i.castSucc) g‖
  have hm : m < a := max_lt (hg _) (hg _)
  exact (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h₁)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h₂)).trans_lt
    (show m*((1+x)/2)+m*((1-x)/2) < a by linarith)

theorem node_complex_bound (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004)
    (hz : ‖z‖ ≤ 3.5) (i : Fin 13) : ‖nodeOp i (phaseD τ) z‖ < 3.7 := by
  rw [nodeOp]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,norm_div,norm_div,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have he := mul_le_mul (div_le_div_of_nonneg_right (span_control ht i).1.le
    (by norm_num : (0:ℝ) ≤ 2)) hz (norm_nonneg _) (by norm_num)
  have hh := (norm_add_le _ _).trans (add_le_add (switch_control ht i.succ).1.le
    (switch_control ht i.castSucc).1.le)
  linarith

end Wits.Gaussian.V13.FixedPath
