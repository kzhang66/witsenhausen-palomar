/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseNodeCap_T
public import WitsBenchmark.V14PhaseRounded

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option exponentiation.threshold 1000
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11
variable {θ z : ℝ} {v : Fin 14 → ℝ}

theorem sharper_lower_ratio (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z| ≤ 1) (i : Fin 13) :
    0.99535 < sourceW (displaced θ v) i z/sourceW cutRef i z := by
  obtain ⟨hx,hl⟩ := lifted_motion ht hv hz i
  have hd := exponent_motion (point_radius hz i) hx
  have hu : 1-2*0.00200011/6.58 ≤ spanW (displaced θ v) i/spanW cutRef i := by
    rw [le_div_iff₀ (nominal_width i)]
    norm_num
    linarith only [(abs_le.mp hl).1,(show 6.581 ≤ spanW cutRef i from (width_center i).1)]
  have hy : 1-50*0.00200011/25 ≤
      Real.exp (-(pointW (displaced θ v) i z^2/50)- -(pointW cutRef i z^2/50)) := by
    linarith only [(abs_le.mp hd).1, Real.add_one_le_exp
      (-(pointW (displaced θ v) i z^2/50)- -(pointW cutRef i z^2/50))]
  rw [exact_factor]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul hu hy (by norm_num)
    (le_trans (by norm_num) hu))

theorem rounded_mass_error {m : ℤ} (hm : mass64 m = true) (hp : 0 < m) :
    1/10^28 < val430 m ∧
    |rounded64 m-val430 m| < val430 m/10^13 := by
  simp only [mass64,Bool.and_eq_true,decide_eq_true_eq] at hm
  have he := hm.2
  obtain ⟨hl,hh⟩ := he.resolve_left hp.ne'
  have h₁ : (d430:ℝ) < (m:ℝ)*10^28 := by
    exact_mod_cast (show (d430:ℤ) < m*10^28 from hl)
  have h₂ : |((decode64 (word64 m)-m:ℤ):ℝ)| *10^13 < (m:ℝ) := by
    rw [←Int.cast_abs,←Nat.cast_natAbs]
    have h₃ : (((decode64 (word64 m)-m).natAbs:ℝ)*10^13) < (m.toNat:ℝ) := by
      exact_mod_cast hh
    rw [←Int.cast_natCast (R:=ℝ) m.toNat,Int.toNat_of_nonneg hp.le] at h₃
    exact h₃
  constructor
  · rw [val430,div_lt_div_iff₀ (by norm_num) d430_pos,one_mul]
    exact h₁
  rw [rounded64,val430,val430,←sub_div,←Int.cast_sub,abs_div,abs_of_pos d430_pos,
    lt_div_iff₀ (by norm_num : (0:ℝ)<10^13),div_mul_eq_mul_div,
    div_lt_div_iff_of_pos_right d430_pos]
  exact h₂

theorem rounded_node_error (i : Fin 13) (j : Fin 48) :
    |rounded64 (weight430 pinned i j)-nodeWeight pinned i j| <
      nodeWeight pinned i j/10^12 := by
  have hraw := interior_bits i j
  simp only [fields64,Bool.and_eq_true] at hraw
  have hm := hraw.2
  have hp : 0 < weight430 pinned i j := by
    rw [panelM]
    exact (by decide +kernel : ∀ (i : Fin 13) (j : Fin 48),
      0 < lineMass (phaseLine i j)) i j
  obtain ⟨hl,hh⟩ := rounded_mass_error hm hp
  have he := node_weight_error (θ:=pinned) (by norm_num) i j
  refine (abs_sub_le _ (val430 (weight430 pinned i j)) _).trans_lt ?_
  linarith only [hh,he,hl,(abs_le.mp he).2,eps430_tiny]

/-- These exact scale factors include the displacement, the source
integer approximation and the conversion to binary64. -/
theorem moved_mass_bits (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) (j : Fin 48) :
    0.9953*rounded64 (weight430 pinned i j) < moveM θ v (i,j) ∧
    moveM θ v (i,j) < 1.0047*rounded64 (weight430 pinned i j) := by
  have hp : 0 < sourceW cutRef i (ruleNode j) := by
    have := nominal_width i
    have := norm_pos
    unfold sourceW sourceShape
    positivity
  have hu := (div_lt_iff₀ hp).mp (sharper_ratio ht hv (nodes_checked j).2.le i)
  have hl := (lt_div_iff₀ hp).mp (sharper_lower_ratio ht hv (nodes_checked j).2.le i)
  have hi : nodeWeight pinned i j = ruleCoeff j * sourceW cutRef i (ruleNode j) := by
    have hs : phaseCut pinned = cutRef := funext switch_zero
    simp only [nodeWeight,sourceW,sourcePdf,nodePoint,phaseLength,spanW,hs,mul_assoc]
  have hr : 0 < ruleCoeff j := lt_trans (by norm_num) (nodes_checked j).1
  have h₁ := mul_lt_mul_of_pos_left hl hr
  have h₂ := mul_lt_mul_of_pos_left hu hr
  rw [mul_left_comm (ruleCoeff j) (0.99535:ℝ),←hi] at h₁
  rw [mul_left_comm (ruleCoeff j) (1.00465:ℝ),←hi] at h₂
  obtain ⟨ha,hb⟩ := abs_lt.mp (rounded_node_error i j)
  change 0.9953*rounded64 (weight430 pinned i j) <
    ruleCoeff j * sourceW (displaced θ v) i (ruleNode j) ∧
    ruleCoeff j * sourceW (displaced θ v) i (ruleNode j) <
    1.0047*rounded64 (weight430 pinned i j)
  constructor <;> linarith only [h₁,h₂,ha,hb]

end Wits.Gaussian.V14.Phase
