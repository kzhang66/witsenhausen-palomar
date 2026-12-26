/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeV14RowCurvature

@[expose] public section

/- Converting a bound on the local conditional cost into a bound on
   the actual coupled receiver difference. No conditional risk cap. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x y u v : ℝ}

def line (T : ℝ → ℝ) (x v : ℝ) :=
  row (classical.k^2) (R (classical.fit T)) x v

def loss (T : ℝ → ℝ) (x : ℝ) := line T x (I94 x) - line T x (T x)
def pair (T : ℝ → ℝ) (x : ℝ) :=
  ∫ z, (compare T (classical.fit T) (x,z))^2 ∂noise

theorem loss_nn (ht : T ∈ classical.canonical) (x : ℝ) : 0 ≤ loss T x :=
  sub_nonneg.mpr (best ht x _)

theorem small_signal (ht : T ∈ classical.canonical) (hx : x ∉ outside) : |T x| ≤ 100 := by
  have h₀ : |x| ≤ 49.4 := le_of_not_gt hx
  have hh := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  rw [sq_abs] at hh
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  linarith only [(signal_and_risk ht x).1,hh]

theorem estimate (ht : T ∈ classical.canonical) (hx : x ∉ outside) (hu : |u| ≤ 45) :
    line T x u ≤ 3500 := by
  have hr : R (classical.fit T) u ≤ (2+53)^2 := by
    rw [← major_mean]
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (major_integrable 53)
    filter_upwards with z
    exact major_bound (by norm_num : (0:ℝ) ≤ 53)
      (show |u-classical.fit T (u+z)| ≤ 2*|z|+53 by linarith only [residual ht u z,hu])
  have ha : |x| ≤ 49.4 := le_of_not_gt hx
  have hc : |u-x| ≤ 94.4 := (abs_sub u x).trans (by linarith only [hu,ha])
  have hq := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hq
  rw [line,row,show classical.k^2 = 0.04 by norm_num [classical]]
  linarith only [hr,hq]

theorem unit_separation (hu : |u| ≤ 45) (hv : ¬ |v| ≤ 46) : 1 ≤ (u-v)^2 := by
  have h : 1 ≤ |u-v| := by
    linarith only [hu,lt_of_not_ge hv,abs_sub_abs_le_abs_sub v u,abs_sub_comm u v]
  simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2

theorem charge_loss (ht : T ∈ classical.canonical) (hx : x ∉ outside)
    (hi : |I94 x| ≤ 45) (y : ℝ) :
    loss T x ≤ 4000*(I94 x - T y)^2 + 12*|x-y| := by
  by_cases hy : |T y| ≤ 46
  · have hh := upper_row ht (hi.trans (by norm_num)) hy
    have hm := best ht y (T x)
    have he := exchange 0.04 (R (classical.fit T)) x y (I94 x) (T x)
    have hd : |I94 x-T x| ≤ 150 := (abs_sub _ _).trans
      (by linarith only [hi,small_signal ht hx])
    have ha := mul_le_mul_of_nonneg_left hd (abs_nonneg (x-y))
    rw [← abs_mul] at ha
    unfold loss line
    rw [show classical.k^2 = 0.04 by norm_num [classical]] at hm ⊢
    rw [sq_abs] at hh
    linarith only [he,hh,hm,(abs_le.mp ha).1]
  have hn : 0 ≤ line T x (T x) :=
    add_nonneg (mul_nonneg classical.Kpos.le (sq_nonneg _)) (R_nn _ _)
  unfold loss
  linarith only [hn,estimate ht hx hi,unit_separation hi hy,abs_nonneg (x-y)]

theorem first_by_rows (T : ℝ → ℝ) (x : ℝ) :
    firstError T x ^ 2 ≤ 50*(line T x (T x) + line T x (I94 x)) := by
  unfold firstError line row
  rw [show classical.k^2 = 0.04 by norm_num [classical]]
  linarith only [sq_nonneg (I94 x + T x - 2*x),R_nn (classical.fit T) (I94 x),
    R_nn (classical.fit T) (T x)]

theorem norm_row (x u v : ℝ) : (v-x)^2 ≤ 26*(0.04*(u-x)^2 + (u-v)^2) := by
  linarith only [sq_nonneg (u-x+25*(u-v))]

theorem second_by_rows (ht : T ∈ classical.canonical) (x : ℝ) :
    pair T x ≤ 52*(line T x (T x) + line T x (I94 x)) := by
  let h := classical.fit T
  let e := fun u z : ℝ => 0.04*(u-x)^2 + (u-h (u+z))^2
  have he (u : ℝ) : Integrable (e u) noise :=
    (integrable_const _).add (R_integrable (fit_cont ht) (by norm_num : (0:ℝ) ≤ 8)
      (fun y => (posterior ht y).2.2.2) u)
  have hh (u : ℝ) : (∫ z, e u z ∂noise) = line T x u := by
    have hr := R_integrable (fit_cont ht) (by norm_num : (0:ℝ) ≤ 8)
      (fun y => (posterior ht y).2.2.2) u
    change Integrable (fun z => (u-h (u+z))^2) noise at hr
    unfold e
    rw [integral_add (integrable_const _) hr,integral_const,probReal_univ,one_smul,
      line,row,show classical.k^2 = 0.04 by norm_num [classical]]
    rfl
  apply le_trans (b := ∫ z, 52*(e (T x) z + e (I94 x) z) ∂noise)
  · apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (((he _).add (he _)).const_mul _)
    refine .of_forall fun z => ?_
    change (h (T x+z)-h (I94 x+z))^2 ≤ 52*(e (T x) z+e (I94 x) z)
    unfold e
    linarith only [norm_row x (T x) (h (T x+z)),norm_row x (I94 x) (h (I94 x+z)),
      sq_nonneg (h (T x+z)+h (I94 x+z)-2*x)]
  rw [integral_const_mul,integral_add (he _) (he _),hh,hh]

end Wits.Gaussian.V14.Inward
