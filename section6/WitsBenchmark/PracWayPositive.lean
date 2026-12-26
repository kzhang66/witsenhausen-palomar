/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayFloor_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data}
def tiltNeed (n : ℕ) (d : ℝ) := if n=0 then 0.28*d else 0.65

theorem e_positive (hs : wayFloor v 2 = true) (hd : d ∈ Icc (lo v) (hi v))
    (ht : slope v ∈ Icc (0:ℝ) 1) (hp : 0 < d) :
    slope v ≤ 0.35*d ∧ ∀ z, minA v ≤ effortDen d (param v) (slope v) z := by
  simp only [wayFloor,ite_true,Bool.and_eq_true] at hs
  have he := pos_eval hs.1 (x:=0) (by norm_num) 0
  have hn := pos_eval hs.2 (x:=0) (by norm_num) 0
  simp only [q_sub,q_mul,q_val] at he hn
  have h1 : slope v ≤ 0.35*d := by
    norm_num at hn
    have h2 := hd.1
    unfold lo at h2
    unfold slope num
    linarith only [h2,hn]
  change 0 < param v-slope v*hi v-minA v at he
  exact ⟨h1,effort_bound ht.1 (by linarith only [hp,h1])
    (by linarith only [he,mul_le_mul_of_nonneg_left hd.2 ht.1])⟩

theorem s_positive (hs : wayFloor v n = true) (hmode : n ≠ 2)
    (hd : d ∈ Icc (lo v) (hi v)) (ht : slope v ∈ Icc (0:ℝ) 1) (hp : 0 < d) :
    tiltNeed n d ≤ 1-slope v ∧ ∀ z, minA v ≤ shiftDen d 1 0 (param v) (slope v) z := by
  simp only [wayFloor,if_neg hmode,Bool.and_eq_true] at hs
  obtain ⟨⟨he,hc⟩,hn⟩ := hs
  constructor
  · unfold tiltNeed
    split at hn
    · rename_i h
      have h1 := pos_eval hn (x:=0) (by norm_num) 0
      simp only [q_sub,q_mul,q_val,q_unity] at h1
      norm_num at h1
      rw [if_pos h]
      have h2 := hd.2
      unfold hi at h2
      unfold slope num
      linarith only [h1,h2]
    rename_i h
    have h1 := pos_eval hn (x:=0) (by norm_num) 0
    simp only [q_sub,q_val,q_unity] at h1
    norm_num at h1
    rw [if_neg h]
    unfold slope num
    linarith only [h1]
  have he' : exp (d^2/2) ≤ (v.expTop:ℝ)/10^9 :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hp.le hd.2 2) (by norm_num))).trans (top_upper v he)
  have h1 : param v-slope v*hi v-minA v ≤ param v-slope v*d-minA v :=
    by linarith only [mul_le_mul_of_nonneg_left hd.2 ht.1]
  split at hc <;> simp only [Bool.and_eq_true] at hc
  · have hr := pos_eval hc.1 (x:=0) (by norm_num) 0
    have hu := pos_eval hc.2 (x:=0) (by norm_num) 0
    simp only [q_sub,q_mul,q_val,q_wide] at hr hu
    change 0 < param v-slope v*hi v-minA v at hr
    have ht' : 0.37*(1*((v.expTop:ℝ)/10^9)-slope v) ≤ d*(param v-slope v*d-minA v) := by
      apply le_trans _ (mul_le_mul hd.1 h1 hr.le hp.le)
      unfold lo param slope hi minA num
      norm_num at hu
      linarith only [hu]
    simpa only [sub_self,zero_div] using offset_safe hp (by norm_num : (1:ℝ) ∈ Icc 0 1)
      ht he' (hr.le.trans h1) ht'
  have hr := pos_eval hc.1.1 (x:=0) (by norm_num) 0
  have hu := pos_eval hc.1.2 (x:=0) (by norm_num) 0
  have hv := pos_eval hc.2 (x:=0) (by norm_num) 0
  simp only [q_sub,q_mul,q_val,q_wide,q_add,q_unity] at hr hu hv
  change 0 < param v-slope v*hi v-minA v at hr
  apply small_offset hp ht he' _ (hr.le.trans h1)
  · apply le_trans _ h1
    unfold param slope hi minA num
    linarith only [hv]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right hd.1 1) ht.1)
  exact (sub_pos.mp hu).le

end Wits.Gaussian.Local.Low.Probe
