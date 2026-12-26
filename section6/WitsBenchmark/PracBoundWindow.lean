/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundExp
public import WitsBenchmark.PracBoundReal_M
public import WitsBenchmark.PracBend_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

def num (n : ℕ) := (n:ℝ)/1000000
def param (v : Data) := num v.ell
def mass (v : Data) := num v.mix
def slope (v : Data) := num v.tilt
def minA (v : Data) := num v.base

structure Window (v : Data) (x : ℝ) : Prop where
  small : |x| ≤ 1
  gap : 0 < 1+center v^2-disp v x^2
  exp : Real.exp (center v^2) ≤ (v.expMid:ℝ)/10^9
  pos : 0 < minA v
  param_pos : 0 < param v

theorem data_window {v : Data} (hf : dataOk v n = true) (hd : d ∈ Icc (lo v) (hi v)) :
    ∃ x, Window v x ∧ disp v x = d := by
  simp only [dataOk,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨hl,hp,hb,hu⟩,he⟩,_⟩ := hf
  have hl' : (v.left:ℝ) < v.right := by exact_mod_cast hl
  have hu' : (4:ℝ)*v.right^2 < 4000000000000+((v.left:ℝ)+v.right)^2 := by exact_mod_cast hu
  have h0 : 0 < (v.right:ℝ)-v.left := sub_pos.mpr hl'
  let x := (2000000*d-v.left-v.right)/((v.right:ℝ)-v.left)
  have hx : |x| ≤ 1 := by
    rw [abs_le]
    unfold x
    constructor
    · rw [le_div_iff₀ h0]
      unfold lo hi at hd
      linarith only [hd.1]
    rw [div_le_iff₀ h0]
    unfold lo hi at hd
    linarith only [hd.2]
  have h1 : disp v x = d := by
    simp only [disp,delta,pe,Int.ofNat_eq_natCast,Int.cast_natCast,Nat.cast_add,
      Nat.cast_sub hl.le,mul_zero,add_zero]
    unfold x
    field_simp; (push_cast; ring)
  refine ⟨x,⟨hx,?_,middle_upper _ he,?_,?_⟩,h1⟩
  · rw [h1]
    have h2 : 0 ≤ lo v := by unfold lo; positivity
    have h3 := pow_le_pow_left₀ (h2.trans hd.1) hd.2 2
    unfold hi at h3
    unfold center
    linarith only [hu',h3]
  · unfold minA num
    positivity
  unfold param num
  positivity

theorem cguard_bound {v : Data} (h : cguard v (val n) = true) :
    minA v ≤ baseCap (param v) (slope v) (num n) := by
  dsimp only [cguard] at h
  have h1 := pos_eval h (x:=0) (by norm_num) 0
  simp only [q_sub,q_mul,q_val,ev_div,q_sqr] at h1
  unfold baseCap minA param slope num
  norm_num at h1 ⊢
  linarith only [h1]

theorem curve_bound {v : Data} (hf : dataOk v 0 = true) (hd : d ∈ Icc (lo v) (hi v))
    (hp : 0 < param v) (z : ℝ) : minA v ≤ curveDen d (param v) (slope v) z := by
  simp only [dataOk,ite_true,Bool.and_eq_true] at hf
  exact bend_floor hp hd.1 hd.2 (cguard_bound hf.2.1) (cguard_bound hf.2.2) z

end Wits.Gaussian.Local.Low.Probe
