/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracFarDensity_M

@[expose] public section

/-! ### PracFarCorner -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def plane (A P v w : ℝ) :=
  5*(scale:ℝ)+(if 0 ≤ A then A*P*(2*v-P) else A*v^2)-1600000*w*v

theorem cast_plane (A P v w : ℤ) :
    (val A P v w:ℝ) = plane A P v w := by
  unfold val plane
  split <;> rename_i h
  · rw [if_pos (by exact_mod_cast h)];push_cast;rfl
  rw [if_neg (by exact_mod_cast h)];push_cast;rfl

theorem along_z {A P v z₀ z₁ : ℝ} (hz : z ∈ Icc z₀ z₁)
    (h₁ : b ≤ plane A P v z₀) (h₂ : b ≤ plane A P v z₁) : b ≤ plane A P v z := by
  unfold plane at *
  rcases le_total 0 v with h|h
  · linarith only [h₂,mul_le_mul_of_nonneg_right hz.2 h]
  linarith only [h₁,mul_le_mul_of_nonpos_right hz.1 h]

theorem along_v {A P v : ℝ} (hv : v ∈ Icc l u)
    (h₁ : b ≤ plane A P l z) (h₂ : b ≤ plane A P u z) : b ≤ plane A P v z := by
  rcases (hv.1.trans hv.2).eq_or_lt with he|he
  · rwa [le_antisymm (hv.2.trans_eq he.symm) hv.1]
  have h := mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)
  have hf := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hv.2)
  have hg := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hv.1)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  by_cases ha : 0 ≤ A
  · simp only [plane,if_pos ha] at hf hg ⊢
    linarith only [hf,hg]
  simp only [plane,if_neg ha] at hf hg ⊢
  linarith only [hf,hg,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (mul_nonneg (sub_nonneg.mpr he.le) h)]

theorem plane_lower (P : ℝ) {A : ℝ} (ha : A ≤ b) (v w : ℝ) :
    plane A P v w ≤ 5*(scale:ℝ)+b*v^2-1600000*w*v := by
  unfold plane
  split
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg v),mul_nonneg h (sq_nonneg (v-P))]
  exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (sq_nonneg v))) le_rfl

theorem box_floor (i n : ℕ) {v w : ℝ}
    (hv : v ∈ Icc (bottom i n:ℝ) (top i n:ℝ)) (hw : w ∈ Icc (edge n:ℝ) (edge (n+1):ℝ))
    (ha : (coeff n:ℝ) ≤ b) :
    (raw i n:ℝ) ≤ 5*(scale:ℝ)+b*v^2-1600000*w*v := by
  apply le_trans _ (plane_lower (vertex i n) ha _ _)
  apply along_v hv <;> apply along_z hw <;>
    simp only [raw,Int.cast_min,cast_plane] <;>
    first | exact le_trans (min_le_left _ _) (min_le_left _ _) | exact le_trans (min_le_left _ _) (min_le_right _ _) | exact le_trans (min_le_right _ _) (min_le_left _ _) | exact le_trans (min_le_right _ _) (min_le_right _ _)

end Wits.Gaussian.Local.Low.Far
end
end

/-! ### PracFarIntegral -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def GoodCell (f : ℝ → ℝ) (g : ℕ → ℤ) (B : ℝ) (n : ℕ) :=
  ∃ v : ℝ, 0 ≤ v ∧ (∀ z ∈ Icc (wall n) (wall (n+1)), v ≤ f z) ∧
    (g n:ℝ)/B ≤ v*((weight n:ℝ)/10^9)

theorem add_row (g : ℕ → ℤ) (n : ℕ) : tabSum g (n+1) = tabSum g n + g n := by
  simp [tabSum,List.range_succ]

theorem partial_integral {f : ℝ → ℝ} {g : ℕ → ℤ} {B : ℝ}
    (hi : Integrable (fun z => f z * TableBound.bell z))
    (hc : ∀ n < 320, GoodCell f g B n) (hn : n ≤ 320) :
    (tabSum g n:ℝ)/B ≤ ∫ z in (wall 0)..(wall n), f z*TableBound.bell z := by
  induction n with
  | zero => simp [tabSum]
  | succ n ih =>
    rw [add_row,Int.cast_add,add_div,← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=wall n)) hi.intervalIntegrable]
    apply add_le_add (ih (by omega))
    obtain ⟨v,hv,h1,h2⟩ := hc n hn
    have he : wall (n+1)-wall n = 1/40 := by
      unfold wall
      push_cast
      ring
    apply h2.trans
    have hh : v*((weight n:ℝ)/10^9) = ∫ _z in (wall n)..(wall (n+1)), v*(40*((weight n:ℝ)/10^9)) := by
      rw [intervalIntegral.integral_const,he,smul_eq_mul];ring
    rw [hh]
    apply intervalIntegral.integral_mono_on (by linarith only [he])
      intervalIntegrable_const hi.intervalIntegrable
    intro z hz
    exact mul_le_mul (h1 z hz) (weight_floor hn hz) (by positivity) (hv.trans (h1 z hz))

theorem integrate_rows {f : ℝ → ℝ} {g : ℕ → ℤ} {B : ℝ}
    (hi : Integrable f noise) (hc : ∀ n < 320, GoodCell f g B n)
    (ht : ∀ z, 4 ≤ |z| → 0 ≤ f z) :
    (tabSum g 320:ℝ)/B ≤ ∫ z, f z ∂noise := by
  have hI := (Resolution.unit_pdf _).1.mp hi
  rw [(Resolution.unit_pdf _).2]
  apply le_trans (partial_integral hI hc le_rfl)
  rw [show wall 0 = -4 by norm_num [wall],show wall 320 = 4 by norm_num [wall],
    intervalIntegral.integral_of_le (by norm_num),← integral_indicator measurableSet_Ioc]
  apply integral_mono (hI.indicator measurableSet_Ioc) hI
  intro z
  by_cases hz : z ∈ Ioc (-4:ℝ) 4
  · exact le_of_eq (indicator_of_mem hz _)
  rw [indicator_of_notMem hz]
  apply mul_nonneg _ (gaussianPDFReal_nonneg ..)
  apply ht z
  exact le_of_not_gt (fun h => hz ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩)

end Wits.Gaussian.Local.Low.Far
end
end
