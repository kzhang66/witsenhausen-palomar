/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundWindow

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem shift_bound {v : Data} (hn : n ≠ 0) (hf : dataOk v n = true)
    (hd : d ∈ Icc (lo v) (hi v)) :
    0 < d ∧ mass v ∈ Icc (0:ℝ) 1 ∧
    ∀ z, minA v ≤ shiftDen d (mass v) ((1-mass v)/d) (param v) (slope v) z := by
  simp only [dataOk,if_neg hn,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨_,⟨⟨hl,hm,ht⟩,he⟩,hs⟩ := hf
  have hl' : 0 < lo v := by unfold lo; positivity
  have hd' := hl'.trans_le hd.1
  have hm' : mass v ∈ Icc (0:ℝ) 1 := by
    unfold mass num
    exact ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast hm)⟩
  have ht' : slope v ∈ Icc (0:ℝ) 1 := by
    unfold slope num
    exact ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast ht)⟩
  have he' : exp (d^2/2) ≤ (v.expTop:ℝ)/10^9 :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hd'.le hd.2 2) (by norm_num))).trans (top_upper v he)
  simp only [sguard,Bool.and_eq_true] at hs
  have hr := pos_eval hs.1 (x:=0) (by norm_num) 0
  have hu := pos_eval hs.2 (x:=0) (by norm_num) 0
  simp only [q_sub,q_mul,q_val,q_wide] at hr hu
  change 0 < param v-slope v*hi v-minA v at hr
  have h1 : param v-slope v*hi v-minA v ≤ param v-slope v*d-minA v :=
    by linarith only [mul_le_mul_of_nonneg_left hd.2 ht'.1]
  refine ⟨hd',hm',offset_safe hd' hm' ht' he' (hr.le.trans h1) ?_⟩
  apply le_trans _ (mul_le_mul hd.1 h1 hr.le hd'.le)
  unfold lo param slope hi minA mass num
  norm_num at hu
  linarith only [hu]

end Wits.Gaussian.Local.Low.Probe
