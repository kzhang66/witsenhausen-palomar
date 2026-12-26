/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracFarDiv

@[expose] public section

/-! ### PracFarDensity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem density_round (n : ℕ) (hn : n ≤ 160) (hz : |z| ≤ (n:ℝ)/40) :
    40*((density n:ℝ)/10^9) ≤ TableBound.bell z := by
  have hb : 0.39894 ≤ unitFactor := by
    have h := TableBound.normal_box.1
    norm_num [TableBound.prec,TableBound.cLow] at h
    linarith only [h]
  have hh : exp (z^2/2) ≤ amount (expUpper (n*n) 3200) := by
    apply le_trans _ (exp_upper _ _ (by decide) ((Nat.mul_le_mul hn hn).trans (by decide)))
    rw [Nat.cast_mul,Nat.cast_ofNat]
    apply Real.exp_le_exp.mpr
    have h := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at h
    linarith only [h]
  have h1 := floor_below (9973500*unit) (expUpper (n*n) 3200)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h1
  change (density n:ℝ)*_ ≤ _ at h1
  rw [TableBound.bell_eq,Quad.shape,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  apply le_trans _ hb
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [amount,← mul_div_assoc,div_le_iff₀ unit_r]
  linarith only [h1]

theorem wall_eq (i : ℕ) : (edge i:ℝ) = 40*wall i := by
  rw [edge,wall,Int.ofNat_eq_natCast]
  push_cast
  ring

theorem weight_floor (hn : n < 320) (hz : z ∈ Icc (wall n) (wall (n+1))) :
    40*((weight n:ℝ)/10^9) ≤ TableBound.bell z := by
  apply density_round
  · unfold edge
    simp only [Int.ofNat_eq_natCast]
    omega
  rw [Nat.cast_max,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,wall_eq,wall_eq,abs_le]
  have h1 := (abs_le.mp (le_max_left |40*wall n| |40*wall (n+1)|)).1
  have h2 := (abs_le.mp (le_max_right |40*wall n| |40*wall (n+1)|)).2
  constructor <;> linarith only [h1,h2,hz.1,hz.2]

end Wits.Gaussian.Local.Low.Far
end
end

/-! ### PracFarHigh -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem rise_cost (n : ℕ) (hn : n ≤ 140) :
    topField (knot n) ≤ (ceilH n:ℝ)/10000 := by
  let E := expUpper (n*n) 3200
  let F := expUpper (115*n+1058) 10000
  let k := (200-n)^2
  have he : exp (knot n ^ 2 / 2) ≤ amount E := by
    have h := exp_upper (n*n) 3200 (by decide)
      ((Nat.mul_le_mul hn hn).trans (by decide))
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    rwa [show knot n^2/2 = (n:ℝ)*n/3200 by unfold knot;ring]
  have hf : exp (0.46*knot n+0.46^2/2) ≤ amount F := by
    have h := exp_upper (115*n+1058) 10000 (by decide) (by omega)
    push_cast at h
    rwa [show 0.46*knot n+0.46^2/2 = (115*(n:ℝ)+1058)/10000 by unfold knot;ring]
  have hp : 0 ≤ knot n := by unfold knot;positivity
  have hg : (n:ℝ) ≤ 140 := by exact_mod_cast hn
  have hr : 0 < 1-0.2*knot n := by unfold knot;linarith only [hg]
  have h1 := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ knot n+0.607)
  have h2 := add_le_add (le_refl (0.2/(1-0.2*knot n)^2))
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 0.0071))
  unfold topField
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul h2 hf (Real.exp_pos _).le (by have := amount_nonneg E;positivity)) (by norm_num))
  let v := (8000*10000000*unit+71*(25*n+607)*E*k)*F*1000
  let w := k*10000000*unit^2
  have hk : 0 < k := pow_pos (by omega) _
  have hw : 0 < w := Nat.mul_pos (Nat.mul_pos hk (by decide)) (pow_pos unit_pos _)
  have h3 := floor_above v hw
  have h4 : (ceilH n:ℝ) = 1 + ((v/w:ℕ):ℝ) := by
    change ((1+v/w:ℕ):ℝ) = _
    rw [Nat.cast_add,Nat.cast_one]
  rw [h4]
  apply le_trans _ (div_le_div_of_nonneg_right h3 (by norm_num))
  have hk' : (k:ℝ) = (200-(n:ℝ))^2 := by
    unfold k
    rw [Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_ofNat]
  unfold v w amount knot
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,hk']
  have h5 : 0 < 200-(n:ℝ) := by linarith only [hg]
  have h6 := unit_r
  apply le_of_eq
  rw [show 1-0.2*((n:ℝ)/40) = (200-n)/200 by ring,div_pow]
  field_simp
  ring

end Wits.Gaussian.Local.Low.Far
end
end

/-! ### PracFarLow -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def limits (h : ℝ → ℝ) (a : ℝ) :=
  Monotone h ∧ (∀ y ∈ Icc (0:ℝ) 3.5, h (a+y)-a ≤ topField y) ∧
    ∀ y, -1.45 ≤ y → -0.46-4.2/(1+1.30*exp (4.2*(y+1.45))) ≤ h (a+y)-a

theorem actual_limits (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hb : 25 ≤ a) (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hl : r ≤ a-2.5) (hw : a-T r ≤ 0.46) (hx : Reaches (R (p.fit T)) a)
    (hj : 4.2 ≤ T r-Trace.leftSignal T r) (hu : R (p.fit T) (T r) ≤ 0.24) :
    limits (p.fit T) a := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have htr : T r ≤ a := ordered (by norm_num) (by linarith only [hl] : r < a) (ho r) (basic_center ht ha)
  refine ⟨post_mono _,?_,fun _ hy => eq_S4_20 ht hj hu htr hw hy⟩
  intro y hy
  have h1 := eq_S4_19 ht hs hk hb ha hr hl hw hx y
  rw [max_eq_right hy.1] at h1
  exact h1.trans (far_estimate hs hy.1 hy.2)

theorem exp_down (n : ℕ) (hy : (n:ℝ)/40 ≤ y+1.45) :
    (1+21*(n:ℝ)/12800)^64 ≤ exp (4.2*(y+1.45)) := by
  rw [add_comm]
  apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 64).trans
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [hy]

theorem low_field {h : ℝ → ℝ} (hs : limits h a) (n : ℕ) (hy : (n:ℝ)/40 ≤ y+1.45) :
    -((floorH n:ℝ)/10000) ≤ h (a+y)-a := by
  apply le_trans _ (hs.2.2 y (by linarith only [hy,Nat.cast_nonneg (α:=ℝ) n]))
  have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4.2)
    (by positivity) (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (exp_down n hy)
      (show (0:ℝ) ≤ 1.30 by norm_num)))
  linarith only [low_round n,hh]

end Wits.Gaussian.Local.Low.Far
end
end
