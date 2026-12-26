/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeQuadSem

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
variable {s : Bool} {j : Col} {a b x y : ℝ} {l w : ℕ}
theorem signal_cont (s : Bool) : Continuous (signal s) := by
  have hh (xs : List ℝ) (k : ℕ) : Continuous (fun t => Outer.evaluate t id k xs) := by
    induction xs generalizing k with
    | nil => exact continuous_const
    | cons d ds ih => exact ((Outer.Rows.Thirteen.cheb_cont k).mul continuous_const).add (ih (k+1))
  have hc (p : Piece) : Continuous (Rebase.continued94 p) := by
    unfold Rebase.continued94
    exact (hh _ 0).comp (by fun_prop)
  cases s <;> exact (hc _).sub continuous_const

theorem target_cont (s : Bool) (j : Col) : Continuous (target s j) := by
  have hh := signal_cont s
  unfold target
  cases j <;> simp only [eval,InlineTransfer.N,InlineTransfer.N₁,InlineTransfer.A] <;>
    fun_prop

theorem excess_cont (s : Bool) (j : Col) : Continuous (excess s j) := by
  have hh := target_cont s j
  unfold excess weight
  fun_prop

def grid (l : ℕ) : ℝ := (l:ℝ)/1000000
def chart (a b x : ℝ) := (2*x-(a+b))/(b-a)
def sumOn (s : Bool) (j : Col) (x y : ℝ) :=
  (∫ z in Ioc x y, (S:ℝ)*excess s j z)*1000000

theorem grid_le (l w : ℕ) : grid l ≤ grid (l+w) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..)) (by norm_num)
theorem step (l w : ℕ) : grid (l+w)-grid l = (w:ℝ)/1000000 := by
  unfold grid;push_cast;ring

theorem chart_limit (hx : x ∈ Ioc a b) : |chart a b x| ≤ 1 := by
  have h := sub_pos.mpr (hx.1.trans_le hx.2)
  rw [chart,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul,abs_le]
  constructor <;> linarith only [hx.1,hx.2]

theorem enc_point (hx : x ∈ Ioc (grid l) (grid (l+w))) :
    Enc (point l w) (chart (grid l) (grid (l+w)) x) x := by
  have hd := sub_pos.mpr (hx.1.trans_le hx.2)
  rw [step] at hd
  have hw : (w:ℝ) ≠ 0 := by linarith only [hd]
  rw [Enc,point,chart,step]
  simp only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_zero]
  apply le_of_eq
  rw [abs_eq_zero]
  unfold grid S
  push_cast
  field_simp
  ring

theorem centroid (hab : a ≤ b) :
    (∫ x in Ioc a b, chart a b x) = 0 := by
  have h₁ : IntegrableOn (fun x : ℝ => 2*x) (Ioc a b) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have h₂ : IntegrableOn (fun _ : ℝ => a+b) (Ioc a b) :=
    continuous_const.integrableOn_Ioc
  unfold chart
  rw [integral_div,integral_sub h₁ h₂,integral_const_mul,←intervalIntegral.integral_of_le hab,
    integral_id,setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul]
  rw [show 2*((b^2-a^2)/2)-(b-a)*(a+b)=0 by ring,zero_div]

theorem enc_le (h : guard s (point l w) = true)
    (hd : Ioc (grid l) (grid (l+w)) ⊆ domain s)
    (hx : x ∈ Ioc (grid l) (grid (l+w))) :
    let v := integrand s j (point l w)
    (S:ℝ)*excess s j x ≤ (v.a:ℝ)+v.r+v.b*chart (grid l) (grid (l+w)) x := by
  have hq := (abs_le.mp (at_point (j:=j) (enc_point hx) (chart_limit hx) (hd hx) h)).2
  dsimp only
  exact (sub_le_iff_le_add.mp hq).trans_eq (by ring)

theorem inner_piece (h : guard s (point l w) = true)
    (hd : Ioc (grid l) (grid (l+w)) ⊆ domain s) (j : Col) :
    sumOn s j (grid l) (grid (l+w)) ≤ (inner (integrand s j (point l w)) w:ℝ) := by
  let v := integrand s j (point l w)
  let f := fun x => (v.a:ℝ)+v.r+v.b*chart (grid l) (grid (l+w)) x
  have hh := grid_le l w
  have hc : Continuous (chart (grid l) (grid (l+w))) := by
    unfold chart
    exact (Continuous.sub (continuous_const.mul continuous_id) continuous_const).div_const _
  have hu : Continuous (fun x => (v.b:ℝ)*chart (grid l) (grid (l+w)) x) :=
    continuous_const.mul hc
  have he : (∫ x in Ioc (grid l) (grid (l+w)), f x) = (w:ℝ)/1000000*(v.a+v.r) := by
    unfold f
    rw [integral_add (continuous_const.integrableOn_Ioc) hu.integrableOn_Ioc,
      integral_const_mul,centroid hh,mul_zero,add_zero,setIntegral_const,
      Real.volume_real_Ioc_of_le hh,step,smul_eq_mul]
  unfold sumOn
  have hm : (∫ x in Ioc (grid l) (grid (l+w)), (S:ℝ)*excess s j x) ≤
      ∫ x in Ioc (grid l) (grid (l+w)), f x :=
    setIntegral_mono_on (continuous_const.mul (excess_cont s j)).integrableOn_Ioc
      (continuous_const.add hu).integrableOn_Ioc measurableSet_Ioc (fun _ => enc_le h hd)
  rw [he] at hm
  apply (mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 1000000)).trans_eq
  change _ = (inner v w:ℝ)
  simp only [inner,Int.cast_mul,Int.cast_add,Int.cast_natCast]
  ring

end Wits.Gaussian.V14.CheckedQuad
