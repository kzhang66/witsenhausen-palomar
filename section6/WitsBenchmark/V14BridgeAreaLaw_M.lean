/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeAreaSlope

@[expose] public section

/-! ### V14BridgeAreaLaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Source
open Parameters Reference Central Outer Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
variable {x a b c u v r : ℝ} {n : ℕ} {p q : Scores} {j : Bin}

theorem aff_meas (p : Scores) : Measurable (affine p) := by
  have h : Monotone cell := by
    intro x y hxy
    exact min_le_min (Nat.floor_mono (by linarith)) le_rfl
  have hc := h.measurable
  have hm : Measurable part :=
    (measurable_const.mul (measurable_id.sub measurable_const)).sub ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc)
  have ha : Measurable (fun x => p (cell x)) := (measurable_of_countable p).comp hc
  have hb : Measurable (fun x => p (cell x+1)) := (measurable_of_countable (fun k : ℕ => p (k+1))).comp hc
  exact measurable_const.max ((((measurable_const.sub hm).mul ha).add (hm.mul hb)).sub measurable_const)

theorem pay_meas (j : Bin) (p q : Scores) : Measurable (payable j p q) := by
  have ha := aff_meas p
  have hb := aff_meas q
  unfold payable
  by_cases hj : j.val < 1000
  · simp only [payable,if_pos hj]
    exact Measurable.ite measurableSet_Iio ha
      (Measurable.ite measurableSet_Iic (ha.min hb) hb)
  simp only [payable,if_neg hj]
  exact Measurable.ite measurableSet_Iio ha measurable_const

def maximum (p : Scores) := (Finset.range 241).sup' (by simp) (fun k => max 0 (p k))
theorem max_bound (p : Scores) (n : ℕ) (h : n < 241) : max 0 (p n) ≤ maximum p :=
  Finset.le_sup' (fun k => max 0 (p k)) (Finset.mem_range.mpr h)
theorem max_nonneg (p : Scores) : 0 ≤ maximum p :=
  (le_max_left ..).trans (max_bound p 0 (by decide))

theorem aff_bound (p : Scores) (hx : x ∈ states true) : affine p x ≤ maximum p := by
  obtain ⟨h,hp,_⟩ := source_cell hx
  have a := (le_max_right ..).trans (max_bound p (cell x) (by omega))
  have b := (le_max_right ..).trans (max_bound p (cell x+1) (by omega))
  exact max_le (max_nonneg _) (by
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left b hp.1])

theorem payment_nonneg (j : Bin) (p q : Scores) (x : ℝ) : 0 ≤ payable j p q x := by
  unfold payable affine
  split_ifs <;> simp [le_max_left]

theorem payment_bdd (j : Bin) (p q : Scores) (hx : x ∈ states true) :
    payable j p q x ≤ max (maximum p) (maximum q) := by
  rcases le_total (edge j) x with h|h
  · exact (payable_high h).trans ((aff_bound q hx).trans (le_max_right ..))
  exact (payable_low (fun _ => by linarith)).trans ((aff_bound p hx).trans (le_max_left ..))

def weighted (j : Bin) (p q : Scores) (x : ℝ) := dens classical x * payable j p q x

theorem payment_int (j : Bin) (p q : Scores) :
    IntegrableOn (weighted j p q) (states true) := by
  have hd : Integrable (dens classical) := integrable_gaussianPDFReal _ _
  apply (hd.mul_const (max (maximum p) (maximum q))).integrableOn.mono'
  · exact ((show Continuous (dens classical) by unfold dens gaussianPDFReal;fun_prop).measurable.mul
      (pay_meas j p q)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (states_meas true)] with x hx
  have he : 0 ≤ dens classical x := gaussianPDFReal_nonneg ..
  rw [Real.norm_eq_abs,weighted,abs_of_nonneg (mul_nonneg he (payment_nonneg j p q x))]
  exact mul_le_mul_of_nonneg_left (payment_bdd j p q hx) he

theorem payment_eq (j : Bin) (p q : Scores) :
    (∫ x in states true, payable j p q x ∂classical.source) =
    ∫ x in states true, weighted j p q x := by
  rw [← integral_indicator (states_meas true),source,
    integral_gaussianReal_eq_integral_smul classical.Vpos,← integral_indicator (states_meas true)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,weighted,dens,indicator]
  split <;> simp
end Wits.Gaussian.V14.RayProof.Midpoint.Source
end
end

/-! ### V14BridgeAreaLine -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Source
open Parameters Reference Central Outer Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
variable {x a b c u v r : ℝ} {n : ℕ} {p q : Scores} {j : Bin}
def left (n : ℕ) : ℝ := 49.4+n/1000
def center (n : ℕ) := left n + 0.0005
def sample (p : Scores) (n : ℕ) (x : ℝ) :=
  blend (40*(x-49.4) - (↑(n/25):ℝ)) (p (n/25)) (p (n/25+1)) - 0.00000625

theorem step (n : ℕ) : left (n+1) = left n + 0.001 := by
  simp only [left,Nat.cast_add,Nat.cast_one]
  ring

theorem segment {n : ℕ} (hn : n < 6000) (hx : x ∈ Ioo (left n) (left (n+1))) :
    cell x = n/25 := by
  have h₁ : (25:ℝ)*↑(n/25:ℕ) ≤ n := by exact_mod_cast (show 25*(n/25) ≤ n by omega)
  have h₂ : (n:ℝ)+1 ≤ 25*(↑(n/25:ℕ)+1:ℝ) := by exact_mod_cast (show n+1 ≤ 25*(n/25+1) by omega)
  rw [step] at hx
  simp only [mem_Ioo,left] at hx
  unfold cell
  have he : ⌊40*(x-49.4)⌋₊ = n/25 := by
    exact (Nat.floor_eq_iff (by linarith only [hx.1,h₁, Nat.cast_nonneg (α:=ℝ) (n/25)])).mpr
      ⟨by linarith only [hx.1,h₁],by linarith only [hx.2,h₂]⟩
  rw [he,min_eq_left (show n/25 ≤ 239 by omega)]

theorem affine_line (p : Scores) (hn : n < 6000) (hx : x ∈ Ioo (left n) (left (n+1))) :
    line (sample p n (left n)) (sample p n (left (n+1))) (center n) x ≤ affine p x := by
  refine le_trans ?_ (le_max_right _ _)
  rw [part,segment hn hx,step]
  unfold sample line center blend
  exact (show _ = _ by ring).le

theorem line_mono {u' v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') (hx : |x-c| ≤ 0.0005) :
    line u v c x ≤ line u' v' c x := by
  have h₁ := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 1/2-1000*(x-c) by linarith only [(abs_le.mp hx).2])
  have h₂ := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 1/2+1000*(x-c) by linarith only [(abs_le.mp hx).1])
  unfold line
  linarith only [h₁,h₂]

def nodePrice (j : Bin) (p q : Scores) (n : ℕ) (x : ℝ) :=
  if n < j.val then sample p n x
  else if j.val < 1000 then
    if n = j.val then min (sample p n x) (sample q n x) else sample q n x
  else 0

theorem near_center (hx : x ∈ Ioo (left n) (left (n+1))) : |x-center n| ≤ 0.0005 := by
  rw [step] at hx
  unfold center
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem below (j : Bin) (p q : Scores) (hn : n < 6000) (hx : x ∈ Ioo (left n) (left (n+1))) :
    line (nodePrice j p q n (left n)) (nodePrice j p q n (left (n+1))) (center n) x ≤
      payable j p q x := by
  have hleft : Monotone left := fun _ _ h =>
    add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  unfold nodePrice payable
  by_cases h : n < j.val
  · have hx' : x < edge j := hx.2.trans_le (hleft h)
    rw [if_pos h,if_pos h,if_pos hx']
    exact affine_line p hn hx
  have hx' : ¬ x < edge j := not_lt.mpr ((hleft (le_of_not_gt h)).trans hx.1.le)
  rw [if_neg h,if_neg h,if_neg hx']
  by_cases hj : j.val < 1000
  · rw [if_pos hj,if_pos hj,if_pos hj]
    by_cases he : n = j.val
    · subst n
      have hh : x ≤ edge j+0.001 := by
        rw [step] at hx
        exact hx.2.le
      rw [if_pos hh,if_pos rfl,if_pos rfl]
      exact le_min ((line_mono (min_le_left ..) (min_le_left ..) (near_center hx)).trans
        (affine_line p hn hx)) ((line_mono (min_le_right ..) (min_le_right ..) (near_center hx)).trans
        (affine_line q hn hx))
    have hh : ¬ x ≤ edge j+0.001 := by
      change ¬ x ≤ left j.val+0.001
      rw [←step]
      exact not_le.mpr ((hleft (show j.val+1 ≤ n by omega)).trans_lt hx.1)
    rw [if_neg he,if_neg he,if_neg hh]
    exact affine_line q hn hx
  rw [if_neg hj,if_neg hj,if_neg hj]
  simp [line]
end Wits.Gaussian.V14.RayProof.Midpoint.Source
end
end
