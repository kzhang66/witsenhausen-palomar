/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterFine
public import WitsBenchmark.V14SavingOuterPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Parameters Local Local.Low TableBound Real
open Trace Packet Central Saving.Near
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def readD (z : ℕ) := (z:ℝ)/denom

theorem dpos : 0 < (denom:ℝ) := by
  unfold denom
  rw [Nat.cast_mul]
  exact mul_pos (by norm_num) qpos

theorem unit_rounded (a : F) : a.val ≤ (units a:ℝ)/1000000 := by
  rw [F.val,div_le_div_iff₀ (bottom_pos a) (by norm_num),mul_comm (units a:ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ (a.top*1000000) a.pos).le

theorem read_sum (a b : ℕ) : readD (a+b) = readD a + readD b := by
  rw [readD,Nat.cast_add,add_div];rfl

theorem read_db (a i : ℕ) : readD (a * db i) = (a:ℝ)/1000000 * (density i).val := by
  rw [readD,denom,db,density,val_times,val_g,val_frac _ (by decide)]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem covering_val (i v : ℕ) :
    coverB (pt v) (obs i) ≤ readD (1000000 * db (sepB v (tick i))) := by
  rw [read_db,Nat.cast_ofNat,div_self (by norm_num : (1000000:ℝ) ≠ 0),one_mul]
  have eq (a b : ℕ) : pt (a-b) = max 0 (pt a-pt b) := by
    rcases le_total b a with h|h
    · rw [delta_val h,max_eq_right]
      apply sub_nonneg.mpr
      unfold pt
      gcongr
    rw [Nat.sub_eq_zero_of_le h,max_eq_left]
    · norm_num [pt]
    apply sub_nonpos.mpr
    unfold pt
    gcongr
  have eq₂ (a b : ℕ) : pt (max a b) = max (pt a) (pt b) := by
    unfold pt;rw [Nat.cast_max,max_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
  have h := bell_val (sepB v (tick i))
  unfold sepB at h
  rw [eq₂,eq,eq,sum_val,tick_value,show pt 10=0.01 by norm_num [pt]] at h
  unfold coverB
  convert h using 2 <;> first | rfl | ac_rfl

theorem drop_bound {x y p b r s : ℝ}
    (hx : 7 ≤ x) (hy : 3.3 ≤ y)
    (hp : 0 < p) (hb : 0 < b)
    (hr : p ≤ r) (hs : b ≤ s) (ht : 0.70*(r+s) ≤ x*s) :
    obsCap 0.46 x p b y ≤ x^2 * harm r s := by
  have hm := Charge.harmonic_mono hp.le hb.le hr hs
  have hr' := hp.trans_le hr
  have hs' := hb.trans_le hs
  have hx' : 0 < x := by linarith
  unfold obsCap
  split
  · exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  next h =>
    have hy' : 2/y ≤ 0.61 := by rw [div_le_iff₀ (by linarith : 0 < y)];linarith
    rw [max_eq_right hy'] at h
    have ht' : x*harm p b ≤ 0.61*r := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 0.61))
      convert mul_le_mul_of_nonneg_right (not_lt.mp h) hp.le using 1
      unfold harm
      ring
    have hu : 0.70*r ≤ x*harm r s := by
      rw [harm,←mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left ht hr'.le]
    have he : 0.61*(x+0.46)^2 ≤ 0.70*x^2 := by
      nlinarith only [hx,sq_nonneg (x-7)]
    apply le_of_mul_le_mul_left _ hx'
    calc
      _ = (x+0.46)^2 * (x * harm p b) := by ring
      _ ≤ (x+0.46)^2 * (0.61*r) := mul_le_mul_of_nonneg_left ht' (sq_nonneg _)
      _ ≤ x^2 * (0.70*r) := by linarith only [mul_le_mul_of_nonneg_right he hr'.le]
      _ ≤ x^2 * (x * harm r s) := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := by ring

theorem price_val {P B v y : ℕ} {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b)
    (hr : p ≤ readD P) (hs : b ≤ readD B) (hv : 7000 ≤ v) :
    0.01 * obsCap 0.46 (pt v) p b (pt y) ≤
      (finePrice v y P B : ℝ)/(100000000*(denom:ℝ)) := by
  let w := if 3300 ≤ y ∧ 700*(P+B) ≤ v*B then v else v+460
  have hv' : 7 ≤ pt v := by
    unfold pt
    have h : (7000:ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have hd := dpos
  have h₁ : obsCap 0.46 (pt v) p b (pt y) ≤ (pt w)^2 * harm (readD P) (readD B) := by
    unfold w
    split
    next h =>
      apply drop_bound hv' _ hp hb hr hs
      · have h₂ : (700:ℝ)*(P+B) ≤ (v:ℝ)*B := by exact_mod_cast h.2
        unfold readD pt
        rw [←add_div,←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right hd]
        linarith only [h₂]
      have h₃ : (3300:ℝ) ≤ y := by exact_mod_cast h.1
      unfold pt
      linarith
    unfold obsCap
    rw [sum_val,show pt 460=0.46 by norm_num [pt]]
    have hh := Charge.harmonic_mono hp.le hb.le hr hs
    split
    · exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) hh
        (sum_harm hp hb.le).1 (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  have hP : 0 < (P:ℝ) := by
    have hh := hp.trans_le hr
    rw [readD,lt_div_iff₀ hd,zero_mul] at hh
    exact hh
  have hPB : 0 < P+B := Nat.add_pos_left (by exact_mod_cast hP) B
  have ht : (w:ℝ)*w*P*B ≤ ((P:ℝ)+B)*(finePrice v y P B:ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (w*w*P*B) hPB).le
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 0.01))
  rw [harm,readD,readD,←add_div]
  have he : (P:ℝ)/denom * ((B:ℝ)/denom) / (((P:ℝ)+B)/denom) =
      (P:ℝ)*B/((P:ℝ)+B)/denom := by
    field_simp [hd.ne']
  rw [he,←mul_div_assoc,←mul_div_assoc,←div_div,div_le_div_iff_of_pos_right hd]
  rw [pt,div_pow,div_mul_div_comm,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [ht]

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
