/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GateSweep
public import WitsBenchmark.BWCP46BackII

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 32000000
set_option maxRecDepth 56000
set_option Elab.async false
variable {p : Parameters} {s b i j k l u h z t d g a x A : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}
theorem north (hp : p.σ=5) (hs : a ≤ s) (hj : l ≤ j) (hm : 0 < m) :
    floorProb p a l m ≤ floorProb p s j m := by
  have ha : centerLo a ≤ centerLo s := by
    have he := Nat.cast_le (α:=ℝ) |>.mpr hs
    unfold centerLo
    linarith only [he]
  have hb : node l ≤ node j :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num)
  have hd : 0 < m+node l := by unfold node;positivity
  have hx := (PacketEstimate.tail_ratio hp hd).antitone
    (sub_le_sub_right ha m)
  rw [show centerLo s-m+(m+node l)=centerLo s+node l by ring,
      show centerLo a-m+(m+node l)=centerLo a+node l by ring] at hx
  rw [div_le_div_iff₀ (tpos p _) (tpos p _)] at hx
  unfold floorProb
  apply sub_le_sub _ le_rfl
  rw [div_le_div_iff₀ (tpos p _) (tpos p _)]
  have hv := tail_antitone p (add_le_add_right hb (centerLo s))
  linarith only [hx,mul_le_mul_of_nonneg_left hv (tpos p (centerLo a-m)).le]

theorem distance (i j : ℕ) :
    (base i j : ℝ)/40 ≤ max (max (floorD i j) (-floorD i j-0.025)) 0 := by
  apply le_max_of_le_left
  by_cases h : j ≤ i
  · apply le_max_of_le_left
    rw [base,Nat.sub_eq_zero_of_le (show j ≤ i+1 by omega),Nat.add_zero,Nat.cast_sub h]
    unfold floorD node
    linarith
  apply le_max_of_le_right
  rw [base,Nat.sub_eq_zero_of_le (show i ≤ j by omega),Nat.zero_add,
    Nat.cast_sub (show i+1 ≤ j by omega)]
  unfold floorD node
  push_cast
  linarith

def exactGap (i j : ℕ) := 50*i-(if j < 120 then 9 else 10)*(j+1)

theorem gap_equal (hi : 101 ≤ i) (hj : j ≤ 229) :
    (exactGap i j:ℝ)/2000 = gapFloor i j := by
  unfold exactGap gapFloor slopeEdge Saving.Near.rate node
  by_cases h : j < 120
  · have h' : (j:ℝ) ≤ 119 := by exact_mod_cast (show j ≤ 119 by omega)
    rw [if_pos h,if_pos (by linarith only [h'] : (j:ℝ)/40+0.025 ≤ 3),Nat.cast_sub (by omega)]
    push_cast
    ring
  have h' : (120:ℝ) ≤ j := by exact_mod_cast (show 120 ≤ j by omega)
  rw [if_neg h,if_neg (by linarith only [h'] : ¬(j:ℝ)/40+0.025 ≤ 3),Nat.cast_sub (by omega)]
  push_cast
  ring

def width (b : ℕ) := if b=7 then 108 else if b=10 then 146 else if b=8 then 100 else 76
namespace Numeric
open Calc
variable {w : ℕ}
def tilt (l t : ℕ) := (5*(l+12)*(5*(l+12)-4*t)+3)/4
theorem tilt_bound :
    val (ar (tilt l t)) ≤
      Real.exp (-(((l:ℝ)+12)/40)*(-((t:ℝ)/100)+(((l:ℝ)+12)/40)/2)) := by
  apply (ar_bound _).trans
  apply Real.exp_le_exp.mpr
  have h : 5*(l+12)*(5*(l+12)-4*t) ≤ 4 * tilt l t := by unfold tilt; omega
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hu : 5*((l:ℝ)+12)-4*t ≤ ((5*(l+12)-4*t:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 5*(l+12) ≤ (5*(l+12)-4*t)+4*t by omega)
  linarith only [h',mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 5*((l:ℝ)+12) by positivity)]

def trial (z : ℕ) := (z:ℝ)/1000

theorem positive (hz : 0 < z) : 0 < trial z := by unfold trial;positivity

def Certified (i l z : ℕ) : Prop :=
  below (frac (1000+z) 1000 * hiM l * hiH i * fall i l) (Calc.k 25)

instance (i l z : ℕ) : Decidable (Certified i l z) := by
  unfold Certified below
  infer_instance

theorem reverse (hp : p.σ=5) (hi : 0 < i) (hl : i ≤ l) (h : Certified i l z) :
    (1000+(z:ℝ))/1000 < tail p (pt i) / tail p (pt l) := by
  have hh := below_val h
  rw [val_k,val_times,val_times,val_times,val_frac _ (by positivity),Nat.cast_add] at hh
  push_cast at hh
  have hd : difference l i = -difference i l := by unfold difference;ring
  have h₁ : (1000+(z:ℝ))/1000 * (tail p (pt l) / tail p (pt i)) < 1 := by
    rw [ratio_eq hp,hd,←mul_assoc,←mul_assoc,←mul_assoc]
    have H := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left (high_mass hp (hi.trans_le hl))
        (by positivity : 0 ≤ (1000+(z:ℝ))/1000)) (high_rate hp hi)
        (positive_rate p _).le (mul_nonneg (by positivity) (nonneg _)))
      (fall_upper hl) (exp_pos _).le
      (mul_nonneg (mul_nonneg (by positivity) (nonneg _)) (nonneg _))
    linarith only [H,hh]
  rw [←mul_div_assoc,div_lt_iff₀ (tpos p _),one_mul] at h₁
  exact (lt_div_iff₀ (tpos p _)).2 h₁

theorem mass (hp : p.σ=5) (hw : w < origin s) (hm : (w:ℝ)/40 ≤ m)
    (hh : Certified (25*(origin s-w)) (25*(origin s+j)) z) :
    trial z ≤ floorProb p s j m := by
  have H := reverse hp (by omega) (by omega) hh
  have h₁ : pt (25*(origin s-w)) = centerLo s - (w:ℝ)/40 := by
    unfold pt centerLo
    rw [Nat.cast_mul,Nat.cast_sub hw.le,origin]
    push_cast
    ring
  have h₂ : pt (25*(origin s+j)) = centerLo s + node j := by
    unfold pt centerLo node origin
    push_cast
    ring
  rw [h₁,h₂] at H
  have hv := H.le.trans (div_le_div_of_nonneg_right
    (tail_antitone p (sub_le_sub_left hm _)) (tpos p _).le)
  unfold trial floorProb
  linarith only [hv]

def odds (z l t : ℕ) := z * ar (tilt l t) / 1000
def share (z l t : ℕ) := odds z l t * unit / (unit+odds z l t)
theorem share_lower {P : ℝ} (h : val (odds z i t) ≤ P) :
    val (share z i t) ≤ P/(1+P) := by
  have hz := val_nonneg (odds z i t)
  have hp := hz.trans h
  refine le_trans ?_ (show val (odds z i t) / (1+val (odds z i t)) ≤ P/(1+P) from ?_)
  · have hm := lower_div (odds z i t*unit) (unit+odds z i t)
    rw [Nat.cast_add,Nat.cast_mul] at hm
    have hu := unit_pos
    unfold val share
    rw [show (1:ℝ)+odds z i t/(unit:ℝ) = (unit+odds z i t)/(unit:ℝ) by
      rw [add_div,div_self hu.ne'],div_div_div_cancel_right₀ hu.ne',
      div_le_div_iff₀ hu (by positivity)]
    exact hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]
def count (l : ℕ) := min 520 ((5*l-415)/2)
theorem usable (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) :
    1.275 - baseP i β ≤ edge (80+count (i+b)) := by
  have h : 2*(80+count (i+b))+255 ≤ 5*(i+b) := by unfold count;omega
  have hx := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hx
  unfold edge baseP node
  push_cast
  linarith only [hw,hx]

theorem matched (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (odds z (i+b-10) t) ≤ baseOdds (trial z) (baseP i β+0.05) (edge t) := by
  have he : baseP i β+0.05 = (((i+b-10:ℕ):ℝ)+12)/40 := by
    rw [Nat.cast_sub (by omega)]
    unfold baseP node
    push_cast
    linarith only [hw]
  rw [baseOdds,edge,he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (tilt_bound (l:=i+b-10) (t:=t)) (positive hz).le)
  have hx := lower_div (z*ar (tilt (i+b-10) t)) 1000
  rw [Nat.cast_mul] at hx
  push_cast at hx
  rw [trial,val,val,←mul_div_assoc,div_le_div_iff_of_pos_right unit_pos,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact hx

end Numeric
private theorem quadratic {X Y D G C U H N : ℝ} (hc : 0 ≤ C) (hu : 0 < U) (hn : 0 ≤ N)
    (hd : 0 ≤ D) (hg : 0 ≤ G) (hs : D+G ≤ X+Y) (hy : G ≤ Y)
    (h : H*(U+C) ≤ 25*N*C*(D+G)^2 ∨
      U*D ≤ C*G ∧ U*H ≤ 25*N*(U*D^2+C*G^2)) :
    U*H ≤ 25*N*(U*X^2+C*Y^2) := by
  rcases h with hh|⟨hh,hv⟩
  · have ha := pow_le_pow_left₀ (add_nonneg hd hg) hs 2
    have hb : H*(U+C) ≤ 25*N*C*(X+Y)^2 :=
      hh.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    have hl := mul_le_mul_of_nonneg_left hb hu.le
    apply le_of_mul_le_mul_right _ (show 0 < U+C by positivity)
    linarith only [hl,mul_nonneg hn (sq_nonneg (U*X-C*Y))]
  apply hv.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_nonneg hu.le (sq_nonneg (X-D)),mul_nonneg hc (sq_nonneg (Y-G)),
    mul_nonneg (mul_nonneg hu.le hd) (sub_nonneg.mpr hs),
    mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hy)]

def atom (z l t : ℕ) : ℕ :=
  3989 * ar ((t+1)^2) * Numeric.share z (l-10) t / (1000000*unit)

private theorem scale {x t q u : ℝ} (hu : 0 < u) (hh : x * (1000000 * u) ≤ 3989*q*t) :
    100*(x/u) ≤ 0.3989*(q/u)*(t/u) := by
  rw [←mul_div_assoc,←mul_div_assoc (0.3989:ℝ),div_mul_div_comm]
  rw [div_le_div_iff₀ hu (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hu.le]

theorem single (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (atom z (i+b) t) ≤ feeRect (Numeric.trial z) (baseP i β+0.05) 1 t / 100 := by
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * Numeric.share z (i+b-10) t) (1000000*unit)
  push_cast at he
  apply le_trans (scale unit_pos he)
  have hy : |-edge (t+1)| ≤ tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  have hs := Numeric.share_lower (Numeric.matched (t:=t) hi hw hz)
  have hw₁ := bell_floor hy
  unfold feeRect
  dsimp only
  rw [one_mul,add_comm _ (1:ℝ)]
  exact mul_le_mul hw₁ hs (val_nonneg _) (gaussianPDFReal_nonneg ..)

private theorem add_one (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]

private theorem transfer (hm : 0 < Numeric.trial z) (hi : i ≤ u)
    (ht : 1.275-baseP i β ≤ edge t) :
    baseOdds (Numeric.trial z) (baseP u β+0.05) (edge t) ≤
      baseOdds (Numeric.trial z) (baseP i β+0.05) (edge t) := by
  have hd : baseP i β+0.05 ≤ baseP u β+0.05 := by
    have hv : (i:ℝ) ≤ u := by exact_mod_cast hi
    unfold baseP node
    linarith only [hv]
  have he : 0 ≤ edge t + (baseP i β+0.05) := by linarith only [ht]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hm.le
  linarith only [mul_nonneg (sub_nonneg.mpr hd) he,
    sq_nonneg ((baseP u β+0.05)-(baseP i β+0.05))]

private theorem row_mono (hz : 0 < z) (hi : i ≤ u)
    (ht : 1.275-baseP i β ≤ edge t) :
    feeRect (Numeric.trial z) (baseP u β+0.05) 1 t ≤
      feeRect (Numeric.trial z) (baseP i β+0.05) 1 t := by
  have hm := Numeric.positive hz
  have he := transfer hm hi ht
  have hp (v : ℕ) : 0 < baseOdds (Numeric.trial z) (baseP v β+0.05) (edge t) :=
    mul_pos hm (exp_pos _)
  unfold feeRect
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg ..)
  rw [div_le_div_iff₀ (by have := hp u; positivity) (by have := hp i; positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (1:ℝ))]

theorem start_point (hl : 101 ≤ l) (hi : l ≤ i) (hw : β=(b:ℝ)/40) :
    1.275-baseP i β ≤ edge (80+Numeric.count (l+b)) := by
  apply le_trans _ (Numeric.usable hl hw)
  have hv : (l:ℝ) ≤ i := by exact_mod_cast hi
  unfold baseP node
  linarith only [hv]


def sumFee (z b l u : ℕ) := block (fun v => atom z (u+b) v) (80+Numeric.count (l+b))

theorem sum_le (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (sumFee z b l u) ≤
      feeRows (Numeric.trial z) β 1 i (Numeric.count (l+b)) := by
  apply add_one (80+Numeric.count (l+b)) (fun v => atom z (u+b) v)
    (fun v => feeRect (Numeric.trial z) (baseP i β+0.05) 1 (0+v)/100)
  intro v hv
  rw [Nat.zero_add]
  have ht := (start_point hl hi hw).trans (edge_order _ _ hv.le)
  have hx := single (t:=v) (by omega : 101 ≤ u) hw hz
  exact hx.trans (div_le_div_of_nonneg_right (row_mono hz hu ht) (by norm_num))

def bonus (h : ℕ) := if h < 120 then 102 else 0

def Enough (t z b l u h d g : ℕ) : Prop :=
  let H := 4*(t^2+250000)
  let C := sumFee z b l u
  d+g+20 ≤ 40*l+bonus h ∧ g+10*(h+1) ≤ 50*l+bonus h ∧
  (H*(unit+C) ≤ 25*C*(d+g)^2 ∨ unit*d ≤ C*g ∧ unit*H ≤ 25*(unit*d^2+C*g^2))

instance (t z b l u h d g : ℕ) : Decidable (Enough t z b l u h d g) := by
  unfold Enough
  infer_instance

private theorem convert_price {U X Y C T : ℝ} (hu : 0 < U)
    (h : U*(4*(T^2+250000)) ≤ 25*1*(U*(10*X)^2+C*Y^2)) :
    0.04*(T/1000)^2+0.01 ≤ 0.04*(X/40)^2+(Y/2000)^2*(C/U) := by
  field_simp
  linarith only [h]

theorem allowance (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hj' : 101 ≤ j) (hw : β=(b:ℝ)/40) (hz : 0 < z) (ht : Enough t z b l u h d g)
    (hn : Necessary p next s i j k m L β ξ c y w) :
    0.04*(Calc.pt t)^2 + 0.01 ≤ minEffort i j +
      (gapFloor i j)^2*feeRows (Numeric.trial z) β 1 i (Numeric.count (l+b)) := by
  obtain ⟨hs,hg,hq⟩ := ht
  have hs' : (d:ℝ)+g ≤ 10*(base i j:ℝ)+exactGap i j := by
    exact_mod_cast (show d+g ≤ 10*base i j+exactGap i j by
      unfold base exactGap; unfold bonus at hs; split_ifs at hs ⊢ <;> omega)
  have hg' : (g:ℝ) ≤ exactGap i j := by
    exact_mod_cast (show g ≤ exactGap i j by
      unfold exactGap; unfold bonus at hg; split_ifs at hg ⊢ <;> omega)
  have hm : unit*(4*(t^2+250000)) ≤ 25*1*(unit*(10*base i j)^2+sumFee z b l u*(exactGap i j)^2) := by
    have hv := quadratic (H:=((4*(t^2+250000):ℕ):ℝ)) (Nat.cast_nonneg (sumFee z b l u))
      unit_pos (show (0:ℝ) ≤ 1 by norm_num) (Nat.cast_nonneg d) (Nat.cast_nonneg g) hs' hg'
      (by rw [mul_one];exact_mod_cast hq)
    exact_mod_cast hv
  have hx := convert_price (T:=t) (X:=base i j) (Y:=exactGap i j)
    (C:=sumFee z b l u) unit_pos (by exact_mod_cast hm)
  have hd : 0.04*((base i j:ℝ)/40)^2 ≤ minEffort i j :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (distance i j) 2) (by norm_num)
  rw [gap_equal (hl.trans hi) hn.indices.2.2.2.2.1] at hx
  exact hx.trans (add_le_add hd (mul_le_mul_of_nonneg_left (sum_le hl hi hu hw hz) (sq_nonneg _)))


theorem lower (hp : p.σ=5) (hs : a ≤ s) (hj : x ≤ j) (hj' : 101 ≤ j)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hh : j ≤ h)
    (ht : Calc.BackProof.Section a x b t l u h z d g)
    (hn : Necessary p next s i j k ((width b:ℝ)/40) L ((b:ℝ)/40) ξ c y w) :
    0.04*(Calc.pt t)^2 ≤ w+minPrice i j k := by
  obtain ⟨hw,hz,hc,he⟩ := ht
  have hv : 0 < (width b:ℝ)/40 := by unfold width;split_ifs <;> norm_num
  have hM := (Numeric.mass (p:=p) (s:=a) (w:=width b) (j:=x) (z:=z) hp hw le_rfl hc).trans
    (north hp hs hj hv)
  have hp' := allowance hl hi hu hh hj' rfl hz (show Enough t z b l u h d g from he) hn
  have hr := (hn.pressure _ 1 _ hM (Numeric.positive hz) (start_point hl hi rfl) one_pos).2
  have hm : floorV k+minEffort i j ≤ minPrice i j k := le_max_right _ _
  linarith only [hp',hr,hm]

theorem back_transfer (hp : p.σ=5) (hs : a ≤ s) (hS : s ≤ A) (hj : x ≤ j) (hj' : 101 ≤ j)
    (hh : j ≤ h) (hi : 101 ≤ i) (hi' : i ≤ j)
    (hB : Calc.BackProof.Cover a A b x h 0)
    (hn : Necessary p next s i j k ((width b:ℝ)/40) L ((b:ℝ)/40) ξ c y w) :
    ∃ m n t, Calc.Quick.Bill s b j m n t ∧ 0.04*(Calc.pt t)^2 ≤ w+minPrice i j k := by
  obtain ⟨x₀,h₀,t,m,n,l,u,z,d,g,hx,hh₀,hl,hli,hiu,hb,he⟩ :=
    hB s hs hS j hj hh i hi hi'
  exact ⟨m,n,t,hb,lower hp hs hx hj' hl hli hiu hh₀ he hn⟩

theorem early_seven (hp : p.σ=5) (hs : s ≤ 6) (hj : 101 ≤ j) (hh : j ≤ 181)
    (hi : 101 ≤ i) (hi' : i ≤ j)
    (hn : Necessary p next s i j k 2.7 L 0.175 ξ c y w) :
    ∃ m n t, Calc.Quick.Bill s 7 j m n t ∧ 0.04*(Calc.pt t)^2 ≤ w+minPrice i j k := by
  apply back_transfer hp (Nat.zero_le s) hs hj hj hh hi hi' Calc.BackProof.certifiedBackII
    (next:=next) (L:=L) (ξ:=ξ) (c:=c) (y:=y)
  norm_num [width] at hn ⊢
  exact hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
