/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWBand48
public import WitsBenchmark.BWCP48BandOneC
public import WitsBenchmark.V14AdjacentTrace_M
public import WitsBenchmark.V14GeoNormal
public import WitsBenchmark.V14InlineTransferMills
public import WitsBenchmark.PracBlockCore_M

@[expose] public section

-- V14NewBandTest d3a963f9a5c9b66495ff194c6064b35a6a521a3c8f77e8b27bf692f32d0ef665
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem pack_ok : packTest 860 = true := by decide +kernel
theorem row134 : bill (107100+134*5) 5 1 9409638302 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandSpec a88fa245269d6aff751073474384c2436a7ffd20c0441bb8503211935d769262
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Window
open Parameters Adjacent
namespace EndpointGrid.NoiseMesh

def leastTilt (l b D : ℝ) : ℝ :=
  let t := max D (l/(1-l*b))
  (1-l*b)*t^2 - 2*l*t

def fraction (d p a : ℝ) :=
  p*((d-0.601)*a+0.595)/(1+p*a)

def floorF (d p : ℝ) := min (fraction d p 1) (fraction d p 1.26)

def cellMass (y b : ℝ) := 13290000 * Real.exp (-(y-44.599)*(b+(y-44.599)/2))

def edge (j : ℕ) : ℝ := -5.8 + j/200

def coarsePrice (v l : ℝ) (F : ℕ → ℝ) :=
  0.04*(v-49.4)^2-0.08*l*(v-49.4) +
  ∑ j ∈ Finset.range 860, (TableBound.Q (edge j)-TableBound.Q (edge (j+1))) *
    leastTilt l (edge (j+1)) (traceFloor (F j) (-edge (j+1)))

def packetFloor (x y : ℝ) (j : ℕ) :=
  floorF (x-44.618) (cellMass y (edge (j+1)))

def bandTable (x y l : ℝ) := coarsePrice x l (packetFloor x y)

end EndpointGrid.NoiseMesh
open EndpointGrid EndpointGrid.NoiseMesh

def GridPrices (n : ℕ) (x h l c : ℝ) : Prop :=
  ∀ i < n, c ≤ bandTable (x+i*h) (x+((i:ℝ)+1)*h) l

def BandTables := GridPrices 82 53.14 0.005 0 0.9408 ∧
  GridPrices 240 53.55 0.0025 0.125 0.9409638302

end Wits.Gaussian.V14.Inward.Reach.Joint.Window

end
end

-- V14NewBandExp 88c96e8f7677292c3b51c36a66dacd4d49a5360d23e6e686efb7d60ad77299b4
section
noncomputable section
namespace Wits.Gaussian.V14.EndBand
open Inward.Reach.Joint.Window.EndpointGrid.NoiseMesh
open Real (exp)
set_option maxHeartbeats 9000000
set_option maxRecDepth 45000
set_option Elab.async false

def value (n : ℕ) : ℝ := (n:ℝ)/S
theorem sp : 0 < S := by decide
theorem sr : (0:ℝ) < S := by exact_mod_cast sp
theorem val_nn (n : ℕ) : 0 ≤ value n := by
  unfold value
  exact div_nonneg (Nat.cast_nonneg _) sr.le

theorem val_mul (a b : ℕ) : value (a*b/S) ≤ value a * value b := by
  unfold value
  rw [div_le_iff₀ sr]
  refine (Geo.down_ratio _ _ sp).trans ?_
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp [sr.ne']; (try ring))

theorem repeat_le (v j : ℕ) : value (repeatSquare v j) ≤ (value v)^(2^j:ℕ) := by
  induction j with
  | zero => simp [repeatSquare]
  | succ j ih =>
    rw [pow_succ,pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (val_nn _) ih 2)
    rw [repeatSquare,sq]
    exact val_mul _ _

theorem raise_exp (v : ℕ) {x : ℝ} (hv : value v ≤ 1+x/(2^30:ℕ)) :
    value (repeatSquare v 30) ≤ exp x := by
  have he : value v ≤ exp (x/(2^30:ℕ)) :=
    hv.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
  have hu := pow_le_pow_left₀ (val_nn _) he (2^30:ℕ)
  rw [←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : ((2^30:ℕ):ℝ) ≠ 0)] at hu
  exact (repeat_le v 30).trans hu

theorem plus_exp (a b : ℕ) (hb : 0 < b) :
    value (ep a b) ≤ exp ((a:ℝ)/b) := by
  apply raise_exp
  have ha := Geo.down_ratio (S*a) (b*2^30) (by positivity)
  rw [Nat.cast_mul,Nat.cast_mul] at ha
  unfold value
  rw [Nat.cast_add,div_le_iff₀ sr]
  refine (add_le_add_right ha (S:ℝ)).trans_eq ?_
  field_simp [sr.ne']
  (try ring)

theorem minus_exp (a b : ℕ) (hb : 0 < b) :
    value (en a b) ≤ exp (-((a:ℝ)/b)) := by
  unfold en
  rcases le_total S (S*a/(b*2^30)+1) with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    refine (repeat_le 0 30).trans ?_
    simp [value,(Real.exp_pos _).le]
  apply raise_exp
  have ha := Geo.up_bound (S*a) (by positivity : 0 < b*2^30)
  rw [Nat.cast_mul,Nat.cast_mul] at ha
  unfold value
  rw [Nat.cast_sub h,div_le_iff₀ sr]
  have ht := (div_le_iff₀ (by positivity : 0 < (b:ℝ)*((2^30:ℕ):ℝ))).mpr ha
  refine (sub_le_sub_left ht _).trans_eq ?_
  field_simp
  (try ring)

theorem initial {z : ℕ} (hz : z ≤ 23180) :
    value (start z) ≤ exp ((z:ℝ)*(23180-z)/8000000) := by
  have h := plus_exp (z*(23180-z)) 8000000 (by decide)
  simpa only [Nat.cast_mul,Nat.cast_sub hz,Nat.cast_ofNat,start] using h

theorem update (z v : ℕ) {t : ℝ} (hv : value v ≤ exp t) :
    value (v*ratio z/S) ≤ exp (t-(z:ℝ)/400000) := by
  rw [sub_eq_add_neg,Real.exp_add]
  apply (val_mul v (ratio z)).trans
  apply mul_le_mul hv _ (val_nn _) (Real.exp_pos _).le
  simpa only [ratio,Nat.cast_ofNat] using minus_exp z 400000 (by decide)

theorem bell_floor (j : ℕ) : value (bellCode j) ≤
    0.3989422 / 200 * exp (-((((2*(B j:ℝ)+1)^2+1)/320000))) := by
  have hh := minus_exp ((2*B j+1)^2+1) 320000 (by decide)
  push_cast at hh
  unfold bellCode value
  apply (div_le_div_of_nonneg_right (Geo.down_ratio _ _ (by decide : 0 < 2000000000)) sr.le).trans
  rw [Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 0.3989422/200))
  unfold value
  push_cast
  exact le_of_eq (by ring)
end Wits.Gaussian.V14.EndBand

end
end

-- V14NewBandGap ca67ea5783c0eb299cd2e1cf67b08f530a84a5464d49c73448bf270e2454434a
section
noncomputable section
namespace Wits.Gaussian.V14.EndBand
open Inward.Reach.Joint.Window.EndpointGrid.NoiseMesh
open Real (exp)
set_option maxHeartbeats 6500000
set_option maxRecDepth 42000
set_option Elab.async false

theorem frac_mono {d p q a : ℝ} (hd : 0.601 ≤ d) (hp : 0 ≤ p)
    (hq : p ≤ q) (ha : 0 ≤ a) : fraction d p a ≤ fraction d q a := by
  have h0 := hp.trans hq
  unfold fraction
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : 0 ≤ (d-0.601)*a+0.595 := by have := sub_nonneg.mpr hd; positivity
  linarith only [mul_le_mul_of_nonneg_right hq hb]

theorem estimate_le {d : ℕ} (hd : 1202 ≤ d) (p c : ℕ) :
    (estimate d p c:ℝ)/H ≤ fraction (d/2000:ℝ) (value p) (c/100:ℝ) := by
  have hr : (0:ℝ) < S := sr
  have hh : (0:ℝ) < H := by norm_num [H]
  have hn := Geo.down_ratio (p*((d-1202)*c+119000)*H) (2000*(100*S+p*c))
    (by have := sp; positivity)
  apply (div_le_div_of_nonneg_right hn hh.le).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd]
  push_cast
  unfold fraction value
  apply le_of_eq
  field_simp
  (try ring)

theorem gap_le {x v : ℕ} (hx : 90438 ≤ x) {p : ℝ} (hp : value v*13290000 ≤ p) :
    (gap x v:ℝ)/H ≤ floorF (x/2000-44.618) p := by
  have hd : 1202 ≤ x-89236 := by omega
  have h : ((x-89236:ℕ):ℝ)/2000 = x/2000-44.618 := by
    rw [Nat.cast_sub (by omega : 89236 ≤ x)]
    push_cast
    ring
  have hl : (0.601:ℝ) ≤ x/2000-44.618 := by
    have : (90438:ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have hv : value (13290000*v) ≤ p := by
    refine le_trans ?_ hp
    unfold value
    push_cast
    exact le_of_eq (by ring)
  have hg (c : ℕ) (hc : gap x v ≤ estimate (x-89236) (13290000*v) c) :
      (gap x v:ℝ)/H ≤ fraction (x/2000-44.618) p (c/100:ℝ) := by
    have h₁ := estimate_le hd (13290000*v) c
    rw [h] at h₁
    apply le_trans _ (h₁.trans (frac_mono (a:=((c:ℝ)/100)) hl (val_nn (13290000*v)) hv (div_nonneg (Nat.cast_nonneg c) (by norm_num))))
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)
  have h₁ := hg 100 (min_le_left _ _)
  have h₂ := hg 126 (min_le_right _ _)
  rw [show ((100:ℕ):ℝ)/100 = 1 by norm_num] at h₁
  rw [show ((126:ℕ):ℝ)/100 = 1.26 by norm_num] at h₂
  exact le_min h₁ h₂

theorem b_eq {j : ℕ} (hj : j < 860) : edge (j+1) = -(B j:ℝ)/200 := by
  unfold B edge
  rw [Nat.cast_sub (by omega : j ≤ 1159)]
  push_cast
  ring

def exponent (z j : ℕ) : ℝ := (z:ℝ)*(23180-z)/8000000 - j*(z:ℝ)/400000

theorem packet_le {x h v j : ℕ} (hx : 98800 ≤ x)
    (hv : value v ≤ exp (exponent (x+h-89198) j)) :
    (gap x v:ℝ)/H ≤ packetFloor (x/2000) (((x:ℝ)+h)/2000) j := by
  apply gap_le (by omega)
  unfold cellMass
  have hz : exponent (x+h-89198) j =
      -(((x:ℝ)+h)/2000-44.599)*(edge (j+1)+(((x:ℝ)+h)/2000-44.599)/2) := by
    unfold exponent edge
    rw [Nat.cast_sub (by omega : 89198 ≤ x+h)]
    push_cast
    ring
  rw [← hz,mul_comm (value v)]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)
end Wits.Gaussian.V14.EndBand

end
end

-- V14NewBandTilt 3976033bcefe3a90bb0f81124cb1a21004bfdc2ef0ba9ffbba2010af3e5a935c
section
noncomputable section
namespace Wits.Gaussian.V14.EndBand
open Inward.Reach.Joint.Window.EndpointGrid.NoiseMesh Adjacent
set_option maxHeartbeats 9000000
set_option maxRecDepth 42000
set_option Elab.async false

theorem shifted_nn {l b : ℝ} (hl : 0 ≤ l) (hb : b ≤ 0) (y : ℝ) :
    0 ≤ (1-l*b)*y^2-2*l*y+l^2 := by
  linarith only [sq_nonneg (y-l),mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hl hb) (sq_nonneg y)]

theorem from_threshold {l b f a : ℝ} (hl : l ∈ Set.Icc (0:ℝ) 0.125)
    (hb : b ∈ Set.Icc (-5.8:ℝ) (-1.5)) (ha : 1 ≤ (-b)*a) (hf : a ≤ f) :
    (1-l*b)*a^2-2*l*a+l^2 ≤ leastTilt l b (traceFloor f (-b))+l^2 := by
  have hb' : 0 < -b := by linarith only [hb.2]
  have hh : l ≤ a := by
    have : (-b)*l ≤ (-b)*a := le_trans (mul_le_mul (by linarith only [hb.1] : -b ≤ 5.8)
      hl.2 hl.1 (by norm_num)) (le_trans (by norm_num) ha)
    exact le_of_mul_le_mul_left this hb'
  have hf' := ha.trans (mul_le_mul_of_nonneg_left hf hb'.le)
  have htt : a ≤ traceFloor f (-b) := by
    unfold traceFloor
    rw [max_eq_right (sub_nonpos.mpr hf')]
    apply le_max_of_le_left
    simpa using hf
  let y := max (traceFloor f (-b)) (l/(1-l*b))
  have hy : a ≤ y := htt.trans (le_max_left _ _)
  have h₁ : 0 ≤ (y-a)*(y+a-2*l) := mul_nonneg (sub_nonneg.mpr hy) (by linarith only [hy,hh])
  have h₂ := mul_nonneg (mul_nonneg hl.1 hb'.le)
    (sub_nonneg.mpr (pow_le_pow_left₀ (hl.1.trans hh) hy 2))
  change _ ≤ (1-l*b)*y^2-2*l*y+l^2
  linarith only [h₁,h₂]

def denom : ℝ := 1600*(H:ℝ)^2

theorem denom_pos : 0 < denom := by norm_num [denom,H]

theorem tariff_le {j L a : ℕ} (hj : j < 860) (hl : L ≤ 1)
    {f : ℝ} (hf : (a:ℝ)/H ≤ f) :
    (tariff L (B j) a:ℝ)/denom ≤
      leastTilt (L/8) (edge (j+1)) (traceFloor f (-edge (j+1))) + ((L:ℝ)/8)^2 := by
  have hL : (L:ℝ) ≤ 1 := by exact_mod_cast hl
  have hl' : (L:ℝ)/8 ∈ Set.Icc (0:ℝ) 0.125 := ⟨by positivity,by linarith only [hL]⟩
  have hb : edge (j+1) ∈ Set.Icc (-5.8:ℝ) (-1.5) := by
    have : (j:ℝ) ≤ 859 := by exact_mod_cast (show j ≤ 859 by omega)
    unfold edge
    push_cast
    constructor <;> linarith only [this,Nat.cast_nonneg (α:=ℝ) j]
  have hb' : edge (j+1) ≤ 0 := hb.2.trans (by norm_num)
  unfold tariff
  split
  next ha =>
    have ha' : (200:ℝ)*H ≤ (B j:ℝ)*a := by exact_mod_cast ha
    have hh : (0:ℝ) < H := by norm_num [H]
    have hv : 1 ≤ -edge (j+1)*((a:ℝ)/H) := by
      rw [b_eq hj]
      field_simp
      first | exact ha' | exact (one_le_div (by positivity : (0:ℝ) < 200*H)).mpr ha'
    refine le_trans ?_ (from_threshold hl' hb hv hf)
    rw [b_eq hj]
    let p := (1600+L*B j)*a*a+25*L*L*H*H
    let q := 400*L*a*H
    have he : ((p:ℝ)-q)/denom =
        (1-L/8*(-(B j:ℝ)/200))*((a:ℝ)/H)^2-2*(L/8)*(a/H)+(L/8)^2 := by
      unfold p q denom
      push_cast
      field_simp
      (try ring)
    have hp : q ≤ p := by
      have hpos : 0 ≤ ((p:ℝ)-q)/denom := by
        rw [he]
        apply shifted_nn hl'.1
        rw [b_eq hj] at hb'
        exact hb'
      have h' : (q:ℝ) ≤ p := sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ denom_pos).mp hpos)
      exact_mod_cast h'
    change ((p-q:ℕ):ℝ)/denom ≤ _
    rw [Nat.cast_sub hp,he]
  next =>
    rw [Nat.cast_zero,zero_div]
    exact shifted_nn hl'.1 hb' _
end Wits.Gaussian.V14.EndBand

end
end

-- V14NewBandMass 3b82a6b5773f4bd7a4ef33d9d36cd8f22788d6d2d93453643e67dea4b5c1cede
section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.EndBand
open Parameters TableBound InlineTransfer
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem unit_bounds :
    0.3989422 ≤ unitFactor ∧ unitFactor ≤ 0.399 := by
  obtain ⟨ha,hb⟩ := normal_box
  norm_num [cLow,cHigh,prec] at ha hb
  constructor <;> linarith only [ha,hb]

theorem shortMass {b : ℝ} (hb : b ∈ Icc (-5.8 : ℝ) (-1.5)) :
    0.3989422 / 200 * Real.exp (-((b-0.0025)^2)/2-1/320000) ≤
      TableBound.Q (b-0.005) - TableBound.Q b := by
  let u := b-0.0025
  let P := -(u^2)/2-1/320000
  have hab : b-0.005 ≤ b := by
    obtain ⟨_,h⟩ := hb
    linarith only [h]
  have hi : Integrable bell := integrable_gaussianPDFReal _ _
  have hQ : TableBound.Q (b-0.005) - TableBound.Q b =
      ∫ x in b-0.005..b, bell x := by
    rw [← rem₀,← rem₀,intervalIntegral.integral_of_le hab]
    simp only [InlineTransfer.rem,pow_zero,div_one]
    rw [← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi hi.integrableOn hi.integrableOn,add_sub_cancel_right]
  rw [hQ]
  calc
    _ = ∫ x in b-0.005..b, 0.3989422 * Real.exp P * (1+u^2-u*x) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_const.fun_mul continuous_id').intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, integral_id]
      unfold P u
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab
        (Continuous.intervalIntegrable (by fun_prop) _ _) hi.intervalIntegrable
      intro x hx
      have hE : P + (-u*(x-u)) ≤ -(x^2/2) := by
        unfold P u
        linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
      have hL : 1+u^2-u*x ≤ Real.exp (-u*(x-u)) := by
        linarith only [Real.add_one_le_exp (-u*(x-u))]
      rw [bell_eq,Quad.shape,mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right unit_bounds.1 (Real.exp_pos _).le)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 0.3989422)
      apply (mul_le_mul_of_nonneg_left hL (Real.exp_pos P).le).trans
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hE

theorem tailMass : TableBound.Q (-5.8) - TableBound.Q (-1.5) ≤ 0.071 := by
  have hc : (0:ℝ) < 1.5 := by norm_num
  have hsmall : 1.5^2 * InlineTransfer.rem 4 1.5 ≤ InlineTransfer.rem 2 1.5 := by
    unfold InlineTransfer.rem
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((rem_int 4 hc).const_mul _) (rem_int 2 hc)
      measurableSet_Ioi
    intro x hx
    have hp := hc.trans hx
    have hn : 0 ≤ bell x := gaussianPDFReal_nonneg ..
    have hz := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hx.le 2) hn
    convert div_le_div_of_nonneg_right hz (show 0 ≤ x^4 by positivity) using 1
    all_goals field_simp
    all_goals ring
  have he : 3.05 ≤ Real.exp ((1.5:ℝ)^2/2) := by
    rw [show (1.5:ℝ)^2/2=1+0.125 by norm_num, Real.exp_add]
    linarith only [mul_le_mul Real.exp_one_gt_d9.le (Real.add_one_le_exp 0.125)
      (by norm_num) (Real.exp_pos 1).le]
  have hbell : bell 1.5 ≤ 0.131 := by
    rw [bell_eq,Quad.shape,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [he,unit_bounds.2]
  rw [Q_neg,Q_neg,← rem₀ 1.5]
  have h0 := rem_step 0 hc
  have h2 := rem_step 2 hc
  norm_num at h0 h2
  linarith only [h0,h2,hsmall,hbell,Q_nn 5.8]

end Wits.Gaussian.V14.EndBand

end
end

-- V14NewBandWeight 2ad610bd153cd28385a8531bc90c0949af1326e65dd5ee5bfdf5a686951172e7
section
noncomputable section
namespace Wits.Gaussian.V14.EndBand
open Inward.Reach.Joint.Window.EndpointGrid.NoiseMesh Adjacent
open Real (exp)
set_option maxHeartbeats 10500000
set_option maxRecDepth 54000
set_option Elab.async false

theorem from_pack (n : ℕ) (h : packTest n = true) : ∀ j < n, load j ≤ bellCode j := by
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [packTest,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
    · exact h.2
    exact ih h.1 j hl

def prob (j : ℕ) := TableBound.Q (edge j)-TableBound.Q (edge (j+1))

theorem weight_le {j : ℕ} (hj : j < 860) : value (load j) ≤ prob j := by
  have hh : edge (j+1) ∈ Set.Icc (-5.8:ℝ) (-1.5) := by
    have : (j:ℝ) ≤ 859 := by exact_mod_cast (show j ≤ 859 by omega)
    unfold edge
    push_cast
    constructor <;> linarith only [this,Nat.cast_nonneg (α:=ℝ) j]
  have h := shortMass hh
  rw [show edge (j+1)-0.005 = edge j by unfold edge; push_cast; ring] at h
  refine le_trans ?_ h
  have ho : value (load j) ≤ value (bellCode j) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (from_pack 860 pack_ok j hj)) sr.le
  apply (ho.trans (bell_floor j)).trans_eq
  rw [b_eq hj]
  congr 2
  ring

def tilted (x h L j : ℕ) :=
  leastTilt (L/8) (edge (j+1))
    (traceFloor (packetFloor (x/2000) (((x:ℝ)+h)/2000) j) (-edge (j+1)))

theorem pay {x h L j v : ℕ} (hx : 98800 ≤ x) (hL : L ≤ 1) (hj : j < 860)
    (hv : value v ≤ exp (exponent (x+h-89198) j)) :
    (tariff L (B j) (gap x v) * load j:ℕ)/(denom*S : ℝ) ≤
      prob j * (tilted x h L j + ((L:ℝ)/8)^2) := by
  have hp := weight_le hj
  have hq := tariff_le hj hL (packet_le (h:=h) hx hv)
  have ht := mul_le_mul hp hq
    (div_nonneg (Nat.cast_nonneg _) denom_pos.le) ((val_nn _).trans hp)
  refine le_trans ?_ ht
  rw [Nat.cast_mul]
  unfold value
  apply le_of_eq
  ring

def billSum (x h L j : ℕ) := prob j * (tilted x h L j + ((L:ℝ)/8)^2)

theorem run_le {x h L : ℕ} (hx : 98800 ≤ x) (hL : L ≤ 1) (n j v : ℕ)
    (hj : j+n ≤ 860) (hv : value v ≤ exp (exponent (x+h-89198) j)) :
    (run x L (ratio (x+h-89198)) n j v:ℝ)/(denom*S) ≤
      ∑ k ∈ Finset.range n, billSum x h L (j+k) := by
  induction n generalizing j v with
  | zero => simp [run]
  | succ n ih =>
    rw [run,Nat.cast_add,add_div,Finset.sum_range_succ',Nat.add_zero,add_comm (∑ _ ∈ _, _)]
    apply add_le_add (pay (h:=h) hx hL (by omega) hv)
    have hq := update (x+h-89198) v hv
    rw [show exponent (x+h-89198) j-((x+h-89198:ℕ):ℝ)/400000 =
        exponent (x+h-89198) (j+1) by unfold exponent; push_cast; ring] at hq
    refine (ih (j+1) _ (by omega) hq).trans_eq ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show j+1+k = j+(k+1) by omega]

end Wits.Gaussian.V14.EndBand

end
end

-- V14NewBandSound 9d087f12ea2c60aa3a962290099b4aa86f15e20792a29ac55a2a442b1bc6baee
section
noncomputable section
namespace Wits.Gaussian.V14.EndBand
open Inward.Reach.Joint.Window EndpointGrid.NoiseMesh Adjacent
set_option maxHeartbeats 8000000
set_option maxRecDepth 42000
set_option Elab.async false

theorem mass_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, prob j = TableBound.Q (edge 0)-TableBound.Q (edge n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,prob]
    ring

theorem bill_sum (x h L : ℕ) :
    ∑ j ∈ Finset.range 860, billSum x h L j ≤
    (∑ j ∈ Finset.range 860, prob j * tilted x h L j) + 0.071*((L:ℝ)/8)^2 := by
  simp only [billSum,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass_sum]
  gcongr
  rw [show edge 0 = -5.8 by norm_num [edge],show edge 860 = -1.5 by norm_num [edge]]
  exact tailMass

theorem charge {x h L c : ℕ} (hx : 98800 ≤ x) (ht : bill x h L c = true) :
    (c:ℝ)/10^10 ≤ (code x h L:ℝ)/(denom*S) + 0.04*(x/2000-49.4)^2 -
      0.08*(L/8)*(x/2000-49.4) - 0.071*((L:ℝ)/8)^2 := by
  unfold bill at ht
  dsimp only at ht
  rw [decide_eq_true_eq] at ht
  have hr := Nat.cast_le (α:=ℝ) |>.mpr ht
  rw [Nat.cast_add,Nat.cast_mul (_ + _),Nat.cast_mul (_ ^ _)] at hr
  push_cast [Nat.cast_sub hx] at hr
  have hS : (0:ℝ) < (S:ℝ) := Nat.cast_pos.mpr (by decide +kernel)
  have hH : (0:ℝ) < (H:ℝ) := Nat.cast_pos.mpr (by decide +kernel)
  have hD : (0:ℝ) < (S:ℝ)*1600*(H:ℝ)^2 := by positivity
  have h2 : ((c:ℝ) + 50000*L*(x-98800)+11093750*L*L - 100*(x-98800)*(x-98800)) ≤ 10^10*(code x h L:ℝ)/((S:ℝ)*1600*(H:ℝ)^2) := by
    rw [le_div_iff₀ hD]
    linarith only [hr]
  have h3 : (code x h L:ℝ)/(denom*S) = (10^10*(code x h L:ℝ)/((S:ℝ)*1600*(H:ℝ)^2))/10^10 := by
    rw [denom,div_div,div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [h3]
  linarith only [h2]

theorem row_sound {x h L c : ℕ} (hx : 98800 ≤ x) (hu : x+h ≤ 112378)
    (hl : L ≤ 1) (ht : bill x h L c = true) :
    (c:ℝ)/10^10 ≤ bandTable (x/2000) (((x:ℝ)+h)/2000) (L/8) := by
  have h0 : value (start (x+h-89198)) ≤ Real.exp (exponent (x+h-89198) 0) := by
    rw [exponent,Nat.cast_zero,zero_mul,zero_div,sub_zero]
    exact initial (by omega)
  have h₁ : (code x h L:ℝ)/(denom*S) ≤ ∑ j ∈ Finset.range 860, billSum x h L j := by
    simpa only [Nat.zero_add,code] using run_le hx hl 860 0 _ (by decide) h0
  have h₂ := h₁.trans (bill_sum x h L)
  change _ ≤ 0.04*((x:ℝ)/2000-49.4)^2-0.08*(L/8)*(x/2000-49.4) +
    ∑ j ∈ Finset.range 860, prob j * tilted x h L j
  linarith only [charge hx ht,h₂]

theorem bills_of_rows {x h L c : ℕ} (n k : ℕ) (hr : rows x h L c k n = true) :
    ∀ i, k ≤ i → i < k+n → bill (x+i*h) h L c = true := by
  induction n generalizing k with
  | zero => intros; omega
  | succ n ih =>
    rw [rows,Bool.and_eq_true] at hr
    intro i hi hu
    rcases hi.eq_or_lt with rfl|hl
    · exact hr.1
    exact ih (k+1) hr.2 i hl (by omega)

theorem grid_sound {n x h L c : ℕ} (hx : 98800 ≤ x) (hu : x+n*h ≤ 112378)
    (hl : L ≤ 1) (hr : rows x h L c 0 n = true) :
    GridPrices n (x/2000) (h/2000) (L/8) (c/10^10) := by
  intro i hi
  have he : x+i*h+h ≤ 112378 := by
    rw [Nat.add_assoc,←Nat.succ_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _).trans hu
  have hh := row_sound (x:=x+i*h) (by omega) he hl
    (bills_of_rows n 0 hr i (Nat.zero_le _) (by omega))
  push_cast at hh
  rw [show (x:ℝ)/2000+i*(h/2000) = (x+i*h)/2000 by ring,
      show (x:ℝ)/2000+((i:ℝ)+1)*(h/2000) = (x+i*h+h)/2000 by ring]
  exact hh

end Wits.Gaussian.V14.EndBand

end
end

-- V14NewBandTables 41c61807aaf54ef9d8cfe52c4060fad0554563a7cd3a45d1bf1ce7a7fd9cb7b7
section
noncomputable section
namespace Wits.Gaussian.V14.EndBand
open Inward.Reach.Joint.Window EndpointGrid.NoiseMesh
set_option maxHeartbeats 9000000
set_option maxRecDepth 52000
set_option Elab.async false

theorem band_tables : BandTables := by
  have h₁ := grid_sound (x:=106280) (h:=10) (n:=82) (L:=0) (c:=9408000000)
    (by decide) (by decide) (by decide) step0_82
  have h₂ := grid_sound (x:=107100) (h:=5) (n:=240) (L:=1) (c:=9409638302)
    (by decide) (by decide) (by decide) step1_240
  constructor
  · convert h₁ using 1 <;> norm_num
  · convert h₂ using 1 <;> norm_num

end Wits.Gaussian.V14.EndBand

end
end
