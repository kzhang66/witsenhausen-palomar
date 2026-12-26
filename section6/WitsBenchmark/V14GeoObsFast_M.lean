/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoCoupling

@[expose] public section

/-! ### V14GeoObsFast -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet

theorem debit_bound (hn : 4.69 ≤ (n:ℝ)/2000) :
    debit ((n:ℝ)/2000) ≤ 800*(bellUpper (50*n):ℝ)/prec := by
  have ht : 0 < (n:ℝ)/2000 := by linarith
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤3600) (by norm_num : (0:ℝ)<4.69) hn
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤240)
    (by norm_num : (0:ℝ)<4.69^2) (pow_le_pow_left₀ (by norm_num) hn 2)
  have h3 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤8)
    (by norm_num : (0:ℝ)<4.69^3) (pow_le_pow_left₀ (by norm_num) hn 3)
  have hh : 3600/(n/2000:ℝ)+240/(n/2000:ℝ)^2+8/(n/2000:ℝ)^3 ≤ 800 := by
    exact (add_le_add (add_le_add h1 h2) h3).trans (by norm_num)
  have hb := (bell_bounds (50*n)).2
  rw [show point (50*n) = (n:ℝ)/2000 by unfold point unit;push_cast;ring] at hb
  apply le_trans (mul_le_mul_of_nonneg_left hh (show 0 ≤ bell ((n:ℝ)/2000) from (phi_pos 0 _).le))
  rw [le_div_iff₀ precision_pos]
  linarith only [hb]

def tailBill (V : ℕ) := 80000*(bellUpper (50*(V-3000))+bellUpper (50*(28000-V)))

theorem tail_cost (hv : 12380 ≤ n) (hu : n ≤ 14800) :
    debit ((n:ℝ)/2000-1.5)+debit (14-(n:ℝ)/2000) ≤ (tailBill n:ℝ)/(100*prec) := by
  have h1 : (n:ℝ)/2000-1.5 = ((n-3000:ℕ):ℝ)/2000 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h2 : 14-(n:ℝ)/2000 = ((28000-n:ℕ):ℝ)/2000 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hp : 12380 ≤ (n:ℝ) := by exact_mod_cast hv
  have hq : (n:ℝ) ≤ 14800 := by exact_mod_cast hu
  rw [h1,h2]
  refine le_trans (add_le_add (debit_bound (by linarith)) (debit_bound (by linarith))) ?_
  unfold tailBill
  rw [Nat.cast_mul (m:=80000),Nat.cast_add]
  exact le_of_eq (by norm_num;ring)

def obsBill (old : ℕ) (H : ℕ → ℕ) (i j : ℕ) :=
  rangeBill (signalN i j) (qLower40 (r40 i j)) (packedFee old H i j) + tailBill (signalN i j)

theorem obs_fast (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (hi : 40 ≤ i) (hi' : i ≤ 113) (hj : 60 ≤ j) (hj' : j ≤ 167)
    {H : ℕ → ℕ} (hH : Ready H j) {old : ℕ} (ho : stripe oldPrice 1250 = old) :
    obsTable p (((i:ℝ)+1)/10) (((j:ℝ)+1)/40) (sendTo i j) ≤
      (obsBill old H i j:ℝ)/(100*prec) := by
  have he := tail_cost (by unfold signalN;omega : 12380 ≤ signalN i j) (by unfold signalN;omega)
  rw [signal_exact] at he
  rw [obsBill,Nat.cast_add,add_div _ _ (100*(prec:ℝ)),obsTable,add_assoc]
  exact add_le_add (obs_core hp hQ hs hi hi' hj hj' hH ho) he

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoObsOrder -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet
variable {A Q L U : ℝ}

theorem increasing_weight (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hl : L ≤ U) (hu : U ≤ Q) : weight p a q L U ≤ weight p A Q L U := by
  rw [weight_eq p a q hl,weight_eq p A Q hl]
  exact block_mono hp ha hq hu

theorem increasing_slab (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (h0 : 0 ≤ q) (h1 : Q ≤ 4.2) (hy : 1.5 ≤ y) (n : ℕ) :
    slab p a q y n ≤ slab p A Q y n := by
  have hh : q ∈ Icc (0:ℝ) 4.2 := ⟨h0,hq.trans h1⟩
  have hH : Q ∈ Icc (0:ℝ) 4.2 := ⟨h0.trans hq,h1⟩
  have hx := (knot_le hh n).2
  have hX := (knot_le hH n).2
  have hr : knot q (n+1) ≤ knot Q (n+1) := min_le_min le_rfl hq
  have ht := (knot_le hH (n+1)).1
  have hg := gamma_order.monotoneOn
    ⟨(knot_le hh (n+1)).1.1,hr.trans (ht.2.trans h1)⟩ ⟨ht.1,ht.2.trans h1⟩ hr
  have hu := (gamma_spec (show knot Q (n+1) ∈ Icc (0:ℝ) 4.2 from
    ⟨ht.1,ht.2.trans h1⟩)).1.2
  have hw : weight p a q (knot q n) (knot q (n+1)) ≤ weight p A Q (knot Q n) (knot Q (n+1)) := by
    rcases le_total ((n:ℝ)/10) q with h|h
    · refine le_trans (increasing_weight hp ha hq hx (hr.trans ht.2)) ?_
      rw [weight_eq p A Q hx,weight_eq p A Q hX]
      have he : knot q n = knot Q n := (min_eq_left h).trans (min_eq_left (h.trans hq)).symm
      rw [he]
      exact div_le_div_of_nonneg_right (measureReal_mono
        (Ioc_subset_Ioc le_rfl (add_le_add_right hr _))) (tpos p _).le
    have he : knot q n = knot q (n+1) := by
      unfold knot
      rw [min_eq_right h,min_eq_right (by push_cast;linarith)]
    rw [weight_eq p a q hx,he,Ioc_self,measureReal_empty,zero_div]
    exact weight_nn p A Q hX
  exact mul_le_mul hw (bell_order (by linarith only [hu,hy]) (sub_le_sub_left hg _))
    (phi_pos 0 _).le (weight_nn p A Q hX)

theorem envelope_increases (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (h0 : 0 ≤ q) (h1 : Q ≤ 4.2) (hy : 1.5 ≤ y) :
    envelope p a q y ≤ envelope p A Q y := by
  rw [envelope_sum,envelope_sum]
  have ht : tail p (A+Q) ≤ tail p (a+q) := measureReal_mono (Ioi_subset_Ioi (add_le_add ha hq))
  exact add_le_add (add_le_add
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (phi_pos 0 _).le) (tpos p _) ht)
    (mul_le_mul_of_nonneg_right (increasing_weight hp ha hq (by norm_num) (h0.trans hq))
      (phi_pos 0 _).le))
    (Finset.sum_le_sum fun n _ => increasing_slab hp ha hq h0 h1 hy n)

end Wits.Gaussian.V14.Geo
end
end
