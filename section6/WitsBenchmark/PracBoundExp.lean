/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundGuard
public import WitsBenchmark.PracBoundOps
public import WitsBenchmark.PracBasis_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem power_upper (a b u : ℕ) (h : powerTest a b u = true) :
    exp (64*((a:ℝ)/b)) ≤ (u:ℝ)/10^9 := by
  unfold powerTest at h
  dsimp only at h
  obtain ⟨hb,ha,hu⟩ := of_decide_eq_true h
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  have hq : (a:ℝ)/b ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast ha)
  have he : exp (64*((a:ℝ)/b)) = (exp ((a:ℝ)/b))^64 := by
    exact_mod_cast Real.exp_nat_mul ((a:ℝ)/b) 64
  rw [he]
  apply (pow_le_pow_left₀ (Real.exp_pos _).le (expo_le (by positivity) hq) 64).trans
  have hid : expo ((a:ℝ)/b) =
      (96*b^4+96*(a:ℝ)*b^3+48*(a:ℝ)^2*b^2+16*(a:ℝ)^3*b+5*(a:ℝ)^4)/(96*b^4) := by
    unfold expo
    field_simp
    ring
  rw [hid,div_pow,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (10^9:ℝ)]
  exact_mod_cast hu

theorem middle_upper (v : Data)
    (h : powerTest ((v.left+v.right)^2) (64*4000000000000) v.expMid = true) :
    exp (center v ^ 2) ≤ (v.expMid:ℝ)/10^9 := by
  have he := power_upper _ _ _ h
  push_cast at he
  rw [show center v ^ 2 = 64*(((v.left:ℝ)+v.right)^2/256000000000000) by
    unfold center;ring]
  exact he

def lo (v : Data) := (v.left:ℝ)/1000000
def hi (v : Data) := (v.right:ℝ)/1000000

theorem top_upper (v : Data)
    (h : powerTest (v.right^2) (128*1000000000000) v.expTop = true) :
    exp (hi v ^ 2/2) ≤ (v.expTop:ℝ)/10^9 := by
  have he := power_upper _ _ _ h
  push_cast at he
  rw [show hi v ^ 2/2 = 64*((v.right:ℝ)^2/128000000000000) by
    unfold hi;ring]
  exact he

theorem exp_gap (v : Data) (h : exp (center v^2) ≤ (v.expMid:ℝ)/10^9) (y : ℝ) :
    exp (y^2)*(1+center v^2-y^2) ≤ (v.expMid:ℝ)/10^9 := by
  rw [show 1+center v^2-y^2 = center v^2-y^2+1 by ring]
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans
  rwa [← Real.exp_add,add_sub_cancel]

end Wits.Gaussian.Local.Low.Probe
