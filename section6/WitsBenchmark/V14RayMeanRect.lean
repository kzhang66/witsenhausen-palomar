/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RaySubset_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

namespace Box
variable {p : Row} {a b l r lo wid count : ℕ} {u z : ℝ}

def meanTop (r : ℕ) := max (meanQuick false r) (meanQuick true r)
def meanCharge (a b l r : ℕ) :=
  harmCode (normalQuick (spread a b l r)) (floorCode l r) 63541143410104 *
    (10000*a-meanTop r)^2
def meanBill (a b lo wid count : ℕ) :=
  wid * fold (fun j => meanCharge (444900+10*a) (444900+10*b)
    (380000+20*(lo+j*wid)) (380000+20*(lo+j*wid+wid))) count

theorem quick_eq (i : Bool) (r : ℕ) : meanQuick i r = meanCode i r := by
  simp only [meanQuick,meanCode,nearQuick,nearBase,upperQuick,upperM,largeQuick_eq,smallQuick_eq]

theorem meanTop_le (i : Bool) (hz : 38 ≤ z) (hr : z ≤ coord r) :
    upperMean (rates i) z ≤ (meanTop r:ℝ)/10^8 := by
  refine (mean_rise i hz hr).trans ((mean_bound i _).trans ?_)
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by norm_num)
  rw [←quick_eq,meanTop]
  cases i
  · exact le_max_left ..
  exact le_max_right ..

theorem join_units {r s : ℕ} {X Y : ℝ}
    (hr : (r:ℝ)/10^13 ≤ X) (hs : (s:ℝ)/10^8 ≤ Y) :
    (↑(r*s^2:ℕ):ℝ)/10^29 ≤ X*Y^2 := by
  refine le_trans ?_ (mul_le_mul hr (pow_le_pow_left₀ (by positivity) hs 2)
    (sq_nonneg _) (le_trans (by positivity) hr))
  push_cast
  exact le_of_eq (by ring)

theorem meanCharge_le (hv : u ∈ Icc (coord a) (coord b))
    (hz : z ∈ Icc (coord l) (coord r)) (hz' : z-0.002 ∈ Icc (coord l) (coord r))
    (hc : z-0.001 ∈ Icc (coord l) (coord r)) (h₀ : 38 ≤ z) (i : Bool) :
    0.002*0.99992/10^29 * (meanCharge a b l r:ℝ) ≤ lowTerm i shareAll u z := by
  have ha := code_le (spread a b l r)
  rw [←smallQuick_eq] at ha
  have he : (normalQuick (spread a b l r):ℝ)/10^13 ≤ φ u (z-0.001) :=
    ha.trans (lower_normal (bound_gap hv hc))
  have hp : (floorCode l r:ℝ)/10^36 ≤ floor (rates i) z := by
    unfold floor
    refine le_trans ?_ (le_add_of_nonneg_right (near_pos _))
    rw [mul_min_of_nonneg _ _ (rates_ok i).1.le]
    exact le_min (lower_core (loc_l i) hz i) (lower_core (loc_u i) hz' i)
  have hh := raw_le _ _ 63541143410104 (phi_pos ..) (floor_positive i z) he hp
  have hd : (↑(10000*a-meanTop r:ℕ):ℝ)/10^8 ≤ max 0 (u-upperMean (rates i) z) := by
    rcases le_total (meanTop r) (10000*a) with h|h
    · rw [Nat.cast_sub h]
      push_cast
      refine le_trans ?_ (le_max_right _ _)
      have hb := hv.1
      unfold coord at hb
      linarith only [meanTop_le i h₀ hz.2,hb]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
    exact le_max_left _ _
  rw [div_mul_eq_mul_div,mul_div_assoc]
  conv_rhs => rw [lowTerm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (join_units hh hd) (by norm_num)

theorem meanBill_le (ha : a ≤ n) (hb : n ≤ b) (hs : lo + count*wid ≤ 7500) (i : Bool) :
    (0.002*0.99992/10^29) * (meanBill a b lo wid count:ℝ) ≤ lowBill i n := by
  unfold meanBill lowBill bill
  refine cover _ _ ?_ hs ?_
  · intro j
    unfold lowTerm
    exact mul_nonneg (mul_nonneg (by norm_num)
      (harm_pos (fun _ => floor_positive i _) (by norm_num [shareAll]) _ _).le)
      (sq_nonneg _)
  intro j _ k hk
  have h₁ := ylow (δ:=0) (by norm_num) (lo+j*wid) hk
  rw [sub_zero] at h₁
  exact meanCharge_le (vlow ha hb) h₁
    (ylow (δ:=0.002) (by norm_num) (lo+j*wid) hk)
    (ylow (δ:=0.001) (by norm_num) (lo+j*wid) hk)
    (by unfold mesh; exact le_add_of_nonneg_right (by positivity)) i

theorem corner (i : Bool) :
    L i 0 + 3725 ≤ 93288851 ∧ L i 40 + 3725 ≤ 133459971 ∧
    rises (L i) 44850 0 = false := by cases i <;> decide +kernel

theorem left_peak (i : Bool) (hn : n ≤ 360) : peak (L i) (44490+n) 40 = 0 := by
  apply at_first (low_shape i)
  have h := (corner i).2.2
  simp only [rises,decide_eq_false_iff_not] at h ⊢
  omega

def beforeOK (a b lo wid count : ℕ) :=
  decide (lo + count*wid ≤ 7500 ∧ b ≤ 360 ∧
    93288851*lowDen ≤ 4*(4910-b)^2*lowDen + 99992*meanBill a b lo wid count)

def afterOK (a b lo wid count : ℕ) :=
  decide (lo + count*wid ≤ 7500 ∧ 410 ≤ a ∧ b ≤ 5010 ∧
    133459971*lowDen ≤ 4*(5910-b)^2*lowDen + 99992*meanBill a b lo wid count)

theorem before_span (h : beforeOK a b lo wid count = true) : span lowGoal a b := by
  intro n ha hb i
  unfold beforeOK at h
  obtain ⟨hs,hb',ht⟩ := of_decide_eq_true h
  rw [left_peak i (hb.trans hb')]
  have hc := cap_charge (v:=44490+n) (corner i).1 (by unfold dist;omega) ht
  have he := real_charge hc (by norm_num [lowDen])
  refine le_trans ?_ (meanBill_le ha hb hs i)
  unfold lowDen at he
  push_cast at he
  linarith only [he]

theorem after_span (h : afterOK a b lo wid count = true) : span lowGoal a b := by
  intro n ha hb i
  unfold afterOK at h
  obtain ⟨hs,ha',hb',ht⟩ := of_decide_eq_true h
  rw [low_peak i (ha'.trans ha)]
  have hc := cap_charge (v:=44490+n) (corner i).2.1 (by unfold dist;omega) ht
  have he := real_charge hc (by norm_num [lowDen])
  refine le_trans ?_ (meanBill_le ha hb hs i)
  unfold lowDen at he
  push_cast at he
  linarith only [he]
end Box
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
