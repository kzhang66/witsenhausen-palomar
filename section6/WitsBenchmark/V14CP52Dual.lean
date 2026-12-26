/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP52Price

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 16000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s b i j k l u h z t d g a x A n K : ℕ} {β y w : ℝ}

private theorem rectify (P n : ℝ) (hp : 0 < P) (hn : 0 < n) :
    1 * (n*P)/(n*P+1) = n*((1/n)*P/(P+1/n)) := by
  field_simp

theorem scale_rows (hz : 0 < z) (hn : 0 < n) :
    feeRows (Numeric.trial (n*z)) β 1 i l =
      n * feeRows (Numeric.trial z) β (1/(n:ℝ)) i l := by
  have hs : Numeric.trial (n*z) = n * Numeric.trial z := by
    unfold Numeric.trial
    rw [Nat.cast_mul, mul_div_assoc]
  have hf (r : ℕ) (D : ℝ) : feeRect (Numeric.trial (n*z)) D 1 r =
      n * feeRect (Numeric.trial z) D (1/(n:ℝ)) r := by
    have ho : baseOdds (Numeric.trial (n*z)) D (edge r) =
        n * baseOdds (Numeric.trial z) D (edge r) := by rw [hs,baseOdds,baseOdds,mul_assoc]
    have he : 0 < baseOdds (Numeric.trial z) D (edge r) :=
      mul_pos (Numeric.positive hz) (Real.exp_pos _)
    unfold feeRect
    dsimp only
    rw [ho,rectify _ _ he (by positivity),mul_left_comm]
  unfold feeRows rectangles
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [hf,mul_div_assoc]

def Dual (a x b t l u h z n K : ℕ) : Prop :=
  width b < origin a ∧ 0 < z ∧ 0 < n ∧
  Numeric.Certified (25*(origin a-width b)) (25*(origin a+x)) z ∧
  (n*t*t+250000)*Outer.Gap.unit ≤
    625*((n*(l-h)^2+400*(n-1)*K)*Outer.Gap.unit+(5*l-(h+1))^2*sumFee (n*z) b l u)

instance (a x b t l u h z n K : ℕ) : Decidable (Dual a x b t l u h z n K) := by
  unfold Dual
  infer_instance

private theorem realDual {T N D G U C K : ℝ} (hu : 0 < U)
    (h : (N*T*T+250000)*U ≤ 625*((N*D^2+400*(N-1)*K)*U+G^2*C)) :
    N*(0.04*(T/1000)^2)+0.01 ≤
      N*(0.04*(D/40)^2)+(N-1)*(K/100)+(G/200)^2*(C/U) := by
  field_simp
  linarith only [h]

theorem dual_test {M B : ℕ} (hp : p.σ=5) (hs : a ≤ s) (hj : x ≤ j)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hh : j ≤ h) (hk : K ≤ k)
    (hd : Dual a x b t l u h z n K) (hb : Calc.Quick.Bill s b j M B t)
    (hn : Necessary p false s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) y w) : False := by
  obtain ⟨hw,hz,hN,hc,hbill⟩ := hd
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hN
  have hn0 : 0 < (n:ℝ) := by positivity
  have hm : 0 < (width b:ℝ)/40 := by unfold width;split_ifs <;> norm_num
  have hM := (Numeric.mass (p:=p) (s:=a) (w:=width b) (j:=x) (z:=z) hp hw le_rfl hc).trans
    (north hp hs hj hm)
  have he := (hn.pressure _ (1/(n:ℝ)) _ hM (Numeric.positive hz)
    (start_point hl hi rfl) (by positivity)).2
  have hv := sum_le (β:=((b:ℝ)/40)) (z:=n*z) hl hi hu (b:=b) rfl (by positivity)
  rw [scale_rows hz hN] at hv
  have hg : ((5*l-(h+1):ℕ):ℝ)/200 ≤ gapFloor i j := by
    rw [←gap_equal (hl.trans hi) hn.indices.2.2.2.2.1]
    have hx : 10*(5*l-(h+1)) ≤ exactGap i j := by unfold exactGap; split_ifs <;> omega
    have hy := Nat.cast_le (α:=ℝ) |>.mpr hx
    rw [Nat.cast_mul,Nat.cast_ofNat] at hy
    linarith only [hy]
  have hv' := mul_le_mul_of_nonneg_left he hn0.le
  rw [mul_sub,←mul_assoc (n:ℝ) (1/(n:ℝ)),mul_one_div,div_self hn0.ne',one_mul] at hv'
  have hg' := mul_le_mul (pow_le_pow_left₀ (by positivity) hg 2) hv
    (by unfold Outer.Gap.val; positivity) (sq_nonneg _)
  have h₁ : ((l-h:ℕ):ℝ)/40 ≤ max (max (floorD i j) (-floorD i j-0.025)) 0 := by
    exact le_trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (show l-h ≤ base i j by unfold base;omega)) (by norm_num)) (distance i j)
  have h₂ : 0.04*(((l-h:ℕ):ℝ)/40)^2 ≤ minEffort i j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hn0.le
  have h₄ := mul_le_mul_of_nonneg_left (show (K:ℝ)/100 ≤ floorV k from
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)) (sub_nonneg.mpr hn')
  have h₅ := mul_lt_mul_of_pos_left (price hp hb hn) hn0
  have h₆ := mul_le_mul_of_nonneg_left (show floorV k + minEffort i j ≤ minPrice i j k
    from le_max_right _ _) hn0.le
  have hr := Nat.cast_le (α:=ℝ) |>.mpr hbill
  push_cast at hr
  rw [Nat.cast_sub hN,Nat.cast_one] at hr
  have ht := realDual Outer.Gap.unit_pos hr
  unfold Calc.pt at h₅
  unfold Outer.Gap.val at hg'
  linarith only [h₃,h₄,h₅,h₆,ht,hg',hv']
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
