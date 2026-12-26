/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBoxCode_M
public import WitsBenchmark.V14GeoObsFast_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet
variable {I J X Y : ℕ}

structure Sector (i j I J : ℕ) : Prop where
  lowI : 40 ≤ i
  upI : I ≤ 113
  lowJ : 60 ≤ j
  upJ : J ≤ 166
  sameI : i ≤ I
  sameJ : j ≤ J

theorem debit_mono (hx : 0 < x) (hy : x ≤ y) : debit y ≤ debit x := by
  have h : 0 < y := hx.trans_le hy
  exact mul_le_mul (bell_order hx.le hy) (add_le_add (add_le_add
    (div_le_div_of_nonneg_left (by norm_num) hx hy)
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hx _) (pow_le_pow_left₀ hx.le hy _)))
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hx _) (pow_le_pow_left₀ hx.le hy _)))
    (by positivity) (phi_pos 0 _).le

theorem box_tail {L U V : ℕ} (hl : 12380 ≤ L) (hu : U ≤ 14800) (hv : V ∈ Icc L U) :
    debit ((V:ℝ)/2000-1.5)+debit (14-(V:ℝ)/2000) ≤
      ((80000*(bellUpper (50*(L-3000))+bellUpper (50*(28000-U))) : ℕ) : ℝ)/(100*prec) := by
  have h1 : (L:ℝ)/2000-1.5 = ((L-3000:ℕ):ℝ)/2000 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h2 : 14-(U:ℝ)/2000 = ((28000-U:ℕ):ℝ)/2000 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hp : 12380 ≤ (L:ℝ) := by exact_mod_cast hl
  have hq : (U:ℝ) ≤ 14800 := by exact_mod_cast hu
  have h3 : (L:ℝ) ≤ V := by exact_mod_cast hv.1
  have h4 : (V:ℝ) ≤ U := by exact_mod_cast hv.2
  refine le_trans (add_le_add (le_trans (debit_mono (x:=((L-3000:ℕ):ℝ)/2000)
    (by linarith) (by linarith)) (debit_bound (by linarith)))
      (le_trans (debit_mono (x:=((28000-U:ℕ):ℝ)/2000)
    (by linarith) (by linarith)) (debit_bound (by linarith)))) ?_
  rw [Nat.cast_mul (m:=80000),Nat.cast_add]
  exact le_of_eq (by norm_num;ring)

theorem box_upper (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (h : Sector i j I J) (hx : X ∈ Icc i I) (hy : Y ∈ Icc j J) :
    obsTable p (((X:ℝ)+1)/10) (((Y:ℝ)+1)/40) (sendTo X Y) ≤
      (boxCode i j I J:ℝ)/(100*prec) := by
  obtain ⟨hi,hI,hj,hJ,_,_⟩ := h
  obtain ⟨hx,hX⟩ := hx
  obtain ⟨hy,hY⟩ := hy
  have hl : 12380 ≤ signalN i j := by unfold signalN;omega
  have hu : signalN I J ≤ 14800 := by unfold signalN;omega
  have hv : signalN X Y ∈ Icc (signalN i j) (signalN I J) := by
    unfold signalN
    constructor <;> omega
  have hr := box_tail hl hu hv
  rw [signal_exact] at hr
  dsimp only [boxCode]
  rw [Nat.cast_add,add_div _ _ (100*(prec:ℝ)),obsTable,add_assoc]
  refine add_le_add ?_ hr
  rw [← old_correct,serial_sum,Nat.cast_sum,
    le_div_iff₀ (by have := precision_pos;positivity),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  have ht := Finset.mem_range.mp hn
  have hw : widen J ≤ 167 := by unfold widen;omega
  rw [fee_unpacked (book_ready J) hQ hI hw ht]
  have hq := (tail_bitmap hQ (cap40 hI hw)).1
  have h1 := (scaled_envelope hp hQ (by omega : 40 ≤ X) (by omega)
    (by omega : Y ≤ 167) n).1
  have h2 := (scaled_envelope hp hQ (by omega : 40 ≤ I) hI hw n).2
  have ha : (X:ℝ) ≤ I := by exact_mod_cast hX
  have hb : (Y:ℝ) ≤ widen J := by exact_mod_cast (by unfold widen;omega : Y ≤ widen J)
  have hc : (widen J:ℝ) ≤ 167 := by exact_mod_cast hw
  have hd := envelope_increases hp (by linarith only [ha] : ((X:ℝ)+1)/10 ≤ ((I:ℝ)+1)/10)
    (by linarith only [hb] : ((Y:ℝ)+1)/40 ≤ ((widen J:ℝ)+1)/40) (show 0 ≤ ((Y:ℝ)+1)/40 from div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by norm_num))
      (show ((widen J:ℝ)+1)/40 ≤ 4.2 by linarith only [hc]) (obs_lo n)
  have he := box_scalar hs hl hu hv
    (show sight n ∈ Icc (150:ℕ) 1399 by unfold sight;constructor <;> omega) hq h1
    ((mul_le_mul_of_nonneg_left hd (mul_nonneg (Nat.cast_nonneg _) precision_pos.le)).trans h2)
  dsimp only at he
  rw [near_exact,signal_exact,y_exact] at he
  change (prec:ℝ)*obsCap p (((X:ℝ)+1)/10) (((Y:ℝ)+1)/40) (sendTo X Y) (obs n) ≤ _ at he
  exact le_trans (le_of_eq (by ring)) he

end Wits.Gaussian.V14.Geo
