/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GateSweep
public import WitsBenchmark.V14GeoLogRatio
public import WitsBenchmark.V14SavingTrialLower
public import WitsBenchmark.V14PacketHazard

@[expose] public section

/- V14GateSharp -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Sharp
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 8000000
set_option maxRecDepth 23000
variable {p : Parameters} {s i j k z l t r : ℕ} {m L β ξ c a b : ℝ} {next : Bool}

def level (s j : ℕ) :=
  ((origin s+j)^2-(origin s-width s)^2)/8000

theorem prior_level (s j : ℕ) :
    (level s j:ℝ)/10 ≤ ((centerLo s+node j)^2 - (centerLo s-(width s:ℝ)/40)^2)/50 := by
  have h₁ : width s ≤ origin s := by unfold width origin; split <;> omega
  have h₂ : (origin s-width s)^2 ≤ (origin s+j)^2 :=
    Nat.pow_le_pow_left (by omega) _
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self ((origin s+j)^2-(origin s-width s)^2) 8000)
  rw [Nat.cast_mul,Nat.cast_sub h₂,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub h₁] at h
  unfold level centerLo node
  unfold origin at *
  push_cast at h
  linarith only [h]

def trialM (z : ℕ) : ℝ := 1.105^z-1

theorem trialM_pos (hz : 0 < z) : 0 < trialM z :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hz))

theorem mass (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hz : z ≤ level s j) :
    trialM z ≤ floorProb p s j m := by
  have he : (1.105:ℝ) ≤ Real.exp 0.1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Real.exp_pos 0.1).le
    rw [← Real.exp_nat_mul,show (10:ℕ)*(0.1:ℝ) = 1 by norm_num]
    exact (by norm_num : (1.105:ℝ)^10 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have h := pow_le_pow_left₀ (by norm_num) he z
  rw [← Real.exp_nat_mul] at h
  have hz' : (z:ℝ) ≤ level s j := by exact_mod_cast hz
  have h₁ : (z:ℝ)*0.1 ≤ ((centerLo s+node j)^2 - (centerLo s-(width s:ℝ)/40)^2)/50 :=
    by linarith only [prior_level s j,hz']
  unfold trialM floorProb
  refine sub_le_sub (h.trans ((Real.exp_le_exp.mpr h₁).trans ?_)) le_rfl
  have hh : centerLo s - (width s:ℝ)/40 ≤ centerLo s + node j :=
    (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by unfold node;positivity))
  exact (tail_shift hp hh).trans (div_le_div_of_nonneg_right
    (tail_antitone p (sub_le_sub_left (row_bounds hc).1 _)) (tpos p _).le)

theorem level_pos (s j : ℕ) : 0 < level s j := by
  have hx : width s ≤ origin s := by unfold width origin;split <;> omega
  have hs : 400 ≤ origin s := by unfold origin;omega
  have ht : 76 ≤ width s := by unfold width; split <;> decide
  have h : origin s - width s + 76 ≤ origin s := by omega
  have h₁ : 40000 + (origin s - width s)^2 ≤ (origin s+j)^2 := by
    have hn : 300 ≤ origin s - width s := by unfold origin width;split <;> omega
    have hh : (origin s-width s+76)^2 ≤ (origin s+j)^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith only [hh,hn]
  unfold level
  omega

def tilt (l t : ℕ) := (5*(l+12)*(5*(l+12)-4*t)+3)/4
def odds (z l t : ℕ) := (1105^z-1000^z)*ar (tilt l t)/1000^z
def share (z l t : ℕ) := odds z l t * unit / (unit+odds z l t)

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

theorem odds_bound (hl : 100 ≤ i)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.25) (hz : 0 < z) (ht : t ≤ r)
    (hr : r ≤ 80+5*blocks i) :
    val (odds z i t) ≤ baseOdds (trialM z) (baseP i β+0.05) (edge r) := by
  have hd : baseP i β+0.05 ≤ ((i:ℝ)+12)/40 := by
    unfold baseP node
    linarith only [ha]
  have hh : 0 ≤ baseP i β+0.05 := by unfold baseP node; linarith only [hb,Nat.cast_nonneg (α:=ℝ) i]
  have he : 0 ≤ edge t + (baseP i β+0.05) := by
    have := edge_order _ _ (ht.trans hr)
    linarith only [this,admissible hl le_rfl hb]
  have hx : -(((i:ℝ)+12)/40)*(-((t:ℝ)/100)+(((i:ℝ)+12)/40)/2) ≤
      -(baseP i β + 0.05)*(edge r+(baseP i β+0.05)/2) := by
    have ho := edge_order _ _ ht
    unfold edge at he ho ⊢
    linarith only [mul_le_mul_of_nonneg_left ho hh,
      mul_nonneg (sub_nonneg.mpr hd) he,sq_nonneg (((i:ℝ)+12)/40-(baseP i β+0.05))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((tilt_bound (l:=i) (t:=t)).trans (Real.exp_le_exp.mpr hx)) (trialM_pos hz).le)
  have hw := lower_div ((1105^z-1000^z)*ar (tilt i t)) (1000^z)
  rw [Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left (by decide : 1000 ≤ 1105) z)] at hw
  push_cast at hw
  have hz' : trialM z = ((1105:ℝ)^z-1000^z)/1000^z := by
    unfold trialM
    rw [sub_div,div_self (by positivity),← div_pow]
    norm_num
  rw [hz',val,val,← mul_div_assoc,div_le_div_iff_of_pos_right unit_pos,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact hw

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
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Sharp
end
end

/- V14GateSharpAtom -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Sharp
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 8000000
set_option maxRecDepth 23000
variable {p : Parameters} {s i j k z l t r : ℕ} {m L β ξ c a b : ℝ} {next : Bool}

def smallFee (z i t : ℕ) : ℕ :=
  let h := share z i t
  if 4000*unit ≤ (i-52)*t*h then
    3989 * ar ((t+1)^2) * h * h / (1000000*unit^2) else 0

theorem normalized (hl : 100 ≤ i)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.25) (hz : 0 < z) (ht : t ≤ r)
    (hr : r ≤ 80+5*blocks i)
    (ht' : 4000*unit ≤ (i-52)*t*share z i t) :
    val (share z i t) ≤
      barrier (pressGap i β*(baseOdds (trialM z) (baseP i β+0.05) (edge r)/
        (1+baseOdds (trialM z) (baseP i β+0.05) (edge r)))) (-edge r) / pressGap i β := by
  let P := baseOdds (trialM z) (baseP i β+0.05) (edge r)
  have hx := share_lower (odds_bound hl hb ha hz ht hr)
  have hg : ((i:ℝ)-52)/40 ≤ pressGap i β := by
    unfold pressGap baseP node
    linarith only [hb]
  have hl' : (100:ℝ) ≤ i := by exact_mod_cast hl
  have hh : 0 < pressGap i β := by linarith only [hl',hg]
  have hu' : 1 ≤ -edge r * (pressGap i β * (P/(1+P))) := by
    have hh₁ : 1 ≤ ((t:ℝ)/100) * ((((i:ℝ)-52)/40) * val (share z i t)) := by
      have he := Nat.cast_le (α:=ℝ) |>.mpr ht'
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at he
      push_cast at he
      rw [val,←mul_div_assoc,←mul_div_assoc,le_div_iff₀ unit_pos]
      linarith only [he]
    have he : (t:ℝ)/100 ≤ -edge r := by
      rw [edge,neg_neg]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by norm_num)
    exact hh₁.trans (mul_le_mul he (mul_le_mul hg hx (val_nonneg _) hh.le)
      (mul_nonneg (by linarith only [hl']) (val_nonneg _)) (by unfold edge;rw [neg_neg];positivity))
  rw [le_div_iff₀' hh]
  exact (mul_le_mul_of_nonneg_left hx hh.le).trans (by
    unfold barrier
    rw [max_eq_right (sub_nonpos.mpr hu'),zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero]
    exact le_max_left _ _)

theorem single (hl : 100 ≤ i)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.25) (hz : 0 < z) (ht : t ≤ r)
    (hr : r ≤ 80+5*blocks i) (hr' : r < t+1) :
    val (smallFee z i t) ≤
      rateRect (trialM z) (baseP i β+0.05) (pressGap i β) r / 100 := by
  unfold smallFee
  dsimp only
  split
  next hx =>
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
    have he := lower_div (3989 * ar ((t+1)^2) * share z i t * share z i t) (1000000*unit^2)
    push_cast at he
    apply le_trans (scalar_bound unit_pos he)
    have hy : |-edge (r+1)| ≤ tick (t+1) := by
      rw [edge,neg_neg,abs_of_nonneg (by positivity),tick]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : r+1 ≤ t+1)) (by norm_num)
    have hw := bell_floor hy
    exact mul_le_mul hw
      (pow_le_pow_left₀ (val_nonneg _) (normalized hl hb ha hz ht hr hx) 2)
      (sq_nonneg _) (gaussianPDFReal_nonneg ..)
  rw [val,Nat.cast_zero,zero_div]
  unfold rateRect
  exact div_nonneg (mul_nonneg (positive_bell _).le (sq_nonneg _)) (by norm_num)

def score (z i : ℕ) := block (fun u => smallFee z i (80+u)) (5*blocks i)

private theorem p94_1_add_one (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]

theorem cost_bound (hl : 100 ≤ i)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.25) (hz : 0 < z) :
    val (score z i) ≤ debitRows (trialM z) β i (5*blocks i) := by
  apply p94_1_add_one (5*blocks i) (fun u => smallFee z i (80+u))
    (fun t => rateRect (trialM z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
  intro t ht
  exact single hl hb ha hz le_rfl (by omega) (by omega)

def threshold (z i j : ℕ) := (spanGap i j)^2 * score z i / (400 * unit)

theorem threshold_ok (hi : 101 ≤ i) (hj : j ≤ 229) :
    floorV (threshold z i j) ≤ (gapFloor i j)^2 * val (score z i) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap i j)^2*score z i) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have hn := pow_le_pow_left₀ (by positivity) (span_lower hi hj) 2
  have hu := unit_pos
  unfold floorV threshold val
  rw [←mul_div_assoc,le_div_iff₀ hu]
  linarith only [hh,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) (score z i))]

theorem failed (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hi' : 101 ≤ i) (hj : j ≤ 229) (hz : 0 < z) (hz' : z ≤ level s j)
    (hk : k ≤ threshold z i j) (f : ℕ) :
    Failed p s i j f k m L β ξ c := by
  obtain ⟨_,hb,ha⟩ := row_bounds hc
  refine Or.inr (Or.inr (Or.inr ⟨trialM z,1,blocks i*5,
    mass hp hc hz',trialM_pos hz,?_,by norm_num,Or.inl ?_⟩))
  · rw [Nat.mul_comm (blocks i)]
    exact admissible (by omega : 100 ≤ i) le_rfl hb
  rw [Nat.mul_comm (blocks i)]
  have he : floorV k ≤ floorV (threshold z i j) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
  exact he.trans ((threshold_ok hi' hj).trans (mul_le_mul_of_nonneg_left
    (cost_bound (by omega : 100 ≤ i) hb ha hz) (sq_nonneg _)))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Sharp
end
end

/- V14GateSharpSweep -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Sharp
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000
variable {p : Parameters} {s i j k z l t r : ℕ} {m L β ξ c a b : ℝ} {next : Bool}

/-- Combine both lower bounds so that every previously closed interval
remains closed. Neither decision depends on empirical counts. -/
def cut (s i j : ℕ) := max (Force.cut s i j) (threshold (level s j) i j)
def start (next : Bool) (s i j : ℕ) := max (lo next s i j) (cut s i j)

theorem removed (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hi : 101 ≤ i) (hj : j ≤ 229) (f : ℕ) :
    Covered p next s i j f (cut s i j) m L β ξ c := by
  intro k hk
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  rcases lt_max_iff.mp hb with h|h
  · exact Force.removed hp hc hi hj f k (mem_Ico.mpr ⟨ha,h⟩)
  exact solved hp (failed hp hc hi hj (level_pos _ _) le_rfl le_rfl f)
    k (mem_Ico.mpr ⟨ha,h⟩)

theorem covered_iff (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hi : 101 ≤ i) (hj : j ≤ 229) :
    Covered p next s i j (lo next s i j) (FineGate.hi next s i j) m L β ξ c ↔
    Covered p next s i j (start next s i j) (FineGate.hi next s i j) m L β ξ c := by
  constructor
  · intro h q hq
    obtain ⟨ha,hb⟩ := mem_Ico.mp hq
    exact h q (mem_Ico.mpr ⟨(le_max_left _ _).trans ha,hb⟩)
  intro h q hq
  obtain ⟨ha,hb⟩ := mem_Ico.mp hq
  rcases lt_or_ge q (cut s i j) with hlt|hge
  · exact removed hp hc hi hj _ q (mem_Ico.mpr ⟨ha,hlt⟩)
  exact h q (mem_Ico.mpr ⟨max_le ha hge,hb⟩)

/-- This keeps only the risk indices above both pressure lower bounds. -/
def Rest (p : Parameters) (next : Bool) : Prop :=
  ∀ s < 124, ∀ j ∈ Ico (firstJ s) (endJ s), ∀ i ∈ Ico 101 480,
    start next s i j < hi next s i j →
    ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    Covered p next s i j (start next s i j) (hi next s i j) m L β ξ c

theorem trimmed (hp : p.σ=5) : Blocks p next ↔ Rest p next := by
  constructor
  · intro h s hs j hj i hi n m L β ξ c hc
    exact (covered_iff hp hc (mem_Ico.mp hi).1 (to_indices hj)).mp
      (h s hs j hj i hi ((le_max_left _ _).trans_lt n) m L β ξ c hc)
  intro h s hs j hj i hi _ m L β ξ c hc
  apply (covered_iff hp hc (mem_Ico.mp hi).1 (to_indices hj)).mpr
  intro k hk
  exact h s hs j hj i hi (lt_of_le_of_lt (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
    m L β ξ c hc k hk

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Sharp
end
end

/- V14GateRatio -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Profile
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
set_option maxHeartbeats 8000000
set_option maxRecDepth 23000
variable {p : Parameters} {s i j k z w d : ℕ} {m L β ξ c a b : ℝ} {next : Bool}

/-- Use the upper bound on the derivative of the normal hazard at a,
and the elementary lower bound on the hazard at b. -/
theorem tail_factor (hp : p.σ=5) (ha : 0 < a) (hc : 0 ≤ c)
    (h : c*(a^2+25) ≤ a*b) :
    c * Real.exp ((b^2-a^2)/50) ≤ tail p a / tail p b := by
  have hl (r : ℝ) : r < 25*hazard p r := by
    rw [hazard,←mul_div_assoc,lt_div_iff₀ (tpos p _)]
    exact strict_revenue hp r
  have h₀ := hazard_ceiling hp a
  rw [(hazard_diff hp a).deriv] at h₀
  have h₁ : a*(25*hazard p a) ≤ a^2+25 := by
    linarith only [h₀,sq_nonneg (25*hazard p a-a)]
  have h₂ : c*hazard p a ≤ hazard p b := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [h,mul_le_mul_of_nonneg_left h₁ hc,mul_lt_mul_of_pos_left (hl b) ha]
  rw [hazard,hazard,←mul_div_assoc,div_le_div_iff₀ (tpos p a) (tpos p b)] at h₂
  have hd : dens p a = dens p b * Real.exp ((b^2-a^2)/50) := by
    rw [dens_exp hp,dens_exp hp,mul_assoc,←Real.exp_add]
    congr 2
    ring
  have hdb : 0 < dens p b := gaussianPDFReal_pos _ _ _ p.Vpos
  rw [hd] at h₂
  rw [le_div_iff₀ (tpos p _)]
  apply le_of_mul_le_mul_left _ hdb
  linarith only [h₂]

/-- Search for an additional factor of 1.105^n, falling back to the
elementary monotone tail bound when the correction is not helpful. -/
def extra (A B : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => if 1105^(n+1)*(A^2+40000) ≤ 1000^(n+1)*A*B then n+1 else extra A B n

private theorem p94_3_extra_spec (A B n : ℕ) : extra A B n = 0 ∨
    1105^(extra A B n)*(A^2+40000) ≤ 1000^(extra A B n)*A*B := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [extra]
    split
    · exact Or.inr (by assumption)
    exact ih

theorem extra_factor (hp : p.σ=5) {A B : ℕ} (hA : 0 < A) (hB : A ≤ B) (n : ℕ) :
    (1.105:ℝ)^(extra A B n) * Real.exp (((B/40:ℝ)^2-(A/40:ℝ)^2)/50)
      ≤ tail p (A/40) / tail p (B/40) := by
  rcases p94_3_extra_spec A B n with hz|hn
  · rw [hz,pow_zero,one_mul]
    exact tail_shift hp (div_le_div_of_nonneg_right (Nat.cast_le.mpr hB) (by norm_num))
  refine tail_factor hp (by positivity) (by positivity) ?_
  have he := Nat.cast_le (α:=ℝ) |>.mpr hn
  push_cast at he
  rw [show (1.105:ℝ) = 1105/1000 by norm_num,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [he]

def exponent (s j w : ℕ) :=
  ((origin s+j)^2-(origin s-w)^2)/8000 + extra (origin s-w) (origin s+j) 6

theorem exponent_pos (hw : 76 ≤ w) (s j : ℕ) : 0 < exponent s j w := by
  have hs : 400 ≤ origin s := by unfold origin;omega
  have h : 8000 + (origin s-w)^2 ≤ (origin s+j)^2 := by
    have h₁ := Nat.pow_le_pow_left (show origin s-w ≤ origin s-76 by omega) 2
    have h₂ := Nat.pow_le_pow_left (show origin s-76+76 ≤ origin s+j by omega) 2
    have h₃ : 300 ≤ origin s-76 := by omega
    nlinarith only [h₁,h₂,h₃]
  unfold exponent
  omega

theorem mass (hp : p.σ=5) (hw : w < origin s) (hm : (w:ℝ)/40 ≤ m) :
    Sharp.trialM (exponent s j w) ≤ floorProb p s j m := by
  let A := origin s-w
  let B := origin s+j
  have hA : 0 < A := by unfold A;omega
  have hB : A ≤ B := by unfold A B;omega
  have he : (1.105:ℝ) ≤ Real.exp 0.1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Real.exp_pos 0.1).le
    rw [← Real.exp_nat_mul,show (10:ℕ)*(0.1:ℝ) = 1 by norm_num]
    exact (by norm_num : (1.105:ℝ)^10 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have hf : (1.105:ℝ)^((B^2-A^2)/8000) ≤ Real.exp (((B/40:ℝ)^2-(A/40:ℝ)^2)/50) := by
    refine (pow_le_pow_left₀ (by norm_num) he _).trans ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self (B^2-A^2) 8000)
    rw [Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left hB 2)] at hh
    push_cast at hh
    linarith only [hh]
  have h₁ : (A:ℝ)/40 = centerLo s - (w:ℝ)/40 := by
    unfold A centerLo
    rw [Nat.cast_sub hw.le,origin]
    push_cast
    ring
  have h₂ : (B:ℝ)/40 = centerLo s + node j := by
    unfold B centerLo node origin
    push_cast
    ring
  have ht := (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (1.105:ℝ)^(extra A B 6))).trans
    (extra_factor hp hA hB 6)
  rw [h₁,h₂] at ht
  unfold Sharp.trialM exponent floorProb
  rw [pow_add,mul_comm]
  exact sub_le_sub (ht.trans (div_le_div_of_nonneg_right
    (tail_antitone p (sub_le_sub_left hm _)) (tpos p _).le)) le_rfl

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Profile
end
end

/- V14LiftMass -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Lift
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 25000
set_option Elab.async false
variable {p : Parameters} {s j w z A B q n : ℕ} {m : ℝ}

/-- Retain the fractional part in the exponent before paying for the
integer correction to the Mills ratio. -/
def Valid (A B q n : ℕ) : Prop :=
  A^2+8000*q ≤ B^2 ∧
  1105^n*(A^2+40000)*80000 ≤ 1000^n*A*B*(80000+(B^2-(A^2+8000*q)))
instance (A B q n : ℕ) : Decidable (Valid A B q n) := by
  unfold Valid
  infer_instance

def factor (A B : ℕ) : ℝ := (A:ℝ)*B/((A:ℝ)^2+40000)
def volume (A B : ℕ) : ℝ := (((B:ℝ)/40)^2-((A:ℝ)/40)^2)/50

theorem lift (h : Valid A B q n) :
    (1.105:ℝ)^n ≤ factor A B * (1+(volume A B-(q:ℝ)*0.1)) := by
  have hx := Nat.cast_le (α:=ℝ) |>.mpr h.2
  push_cast at hx
  rw [Nat.cast_sub h.1] at hx
  push_cast at hx
  rw [show (1.105:ℝ)=1105/1000 by norm_num,div_pow,factor,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  unfold volume
  linarith only [hx]

theorem volume_bound (h : Valid A B q n) :
    (1.105:ℝ)^(q+n) ≤ factor A B * exp (volume A B) := by
  have he : (1.105:ℝ) ≤ Real.exp 0.1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Real.exp_pos 0.1).le
    rw [← Real.exp_nat_mul,show (10:ℕ)*(0.1:ℝ) = 1 by norm_num]
    exact (by norm_num : (1.105:ℝ)^10 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have hv : (1.105:ℝ)^n ≤ factor A B * exp (volume A B-(q:ℝ)*0.1) := by
    apply (lift h).trans
    apply mul_le_mul_of_nonneg_left _ (by unfold factor;positivity)
    rw [add_comm]
    exact Real.add_one_le_exp _
  rw [pow_add,mul_comm]
  refine (mul_le_mul hv (pow_le_pow_left₀ (by norm_num) he q)
    (by positivity) (by unfold factor;positivity)).trans ?_
  rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add,sub_add_cancel]

theorem mass (hp : p.σ=5) (hw : w < origin s) (hm : (w:ℝ)/40 ≤ m)
    (hh : Valid (origin s-w) (origin s+j) q n) :
    Sharp.trialM (q+n) ≤ floorProb p s j m := by
  let A := origin s-w
  let B := origin s+j
  have hA : 0 < A := by unfold A;omega
  have H : factor A B * exp (volume A B) ≤ tail p ((A:ℝ)/40) / tail p ((B:ℝ)/40) := by
    apply Profile.tail_factor hp (by positivity) (by unfold factor;positivity)
    unfold factor
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  have h₁ : (A:ℝ)/40 = centerLo s - (w:ℝ)/40 := by
    unfold A centerLo
    rw [Nat.cast_sub hw.le,origin]
    push_cast
    ring
  have h₂ : (B:ℝ)/40 = centerLo s + node j := by
    unfold B centerLo node origin
    push_cast
    ring
  rw [h₁,h₂] at H
  unfold Sharp.trialM floorProb
  exact sub_le_sub ((volume_bound hh).trans (H.trans (div_le_div_of_nonneg_right
    (tail_antitone p (sub_le_sub_left hm _)) (tpos p _).le))) le_rfl

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Lift
end
end

/- V14NewRapidBarrier -/
section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
open Saving.Hard.Price.Acc (barLo readQ qpos barrier_eval)
set_option maxHeartbeats 9500000
set_option maxRecDepth 32000
set_option Elab.async false
variable {p : Parameters} {s i j k z t : ℕ} {m L β ξ c : ℝ}

/-- Integer lower bound for the full normalized barrier on a pressure cell.
The height need not lie on the linear branch. -/
def inside (x h : ℕ) := x*h*Saving.Hard.Price.Acc.Q/(40*unit)
def adjusted (x h t : ℕ) :=
  40*unit*barLo (inside x h) (2*t)/(x*Saving.Hard.Price.Acc.Q)

private theorem p94_5_inside_le (x h : ℕ) :
    readQ (inside x h) ≤ ((x:ℝ)/40)*val h := by
  have hx := lower_div (x*h*Saving.Hard.Price.Acc.Q) (40*unit)
  push_cast at hx
  unfold readQ inside val
  rw [div_mul_div_comm,div_le_div_iff₀ qpos (mul_pos (by norm_num) unit_pos)]
  exact hx

private theorem p94_5_adjusted_le {x : ℕ} (hx : 0 < x) (h t : ℕ) :
    val (adjusted x h t) ≤ readQ (barLo (inside x h) (2*t)) / ((x:ℝ)/40) := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have he := lower_div (40*unit*barLo (inside x h) (2*t)) (x*Saving.Hard.Price.Acc.Q)
  push_cast at he
  unfold val adjusted readQ
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div,div_le_div_iff₀ unit_pos (mul_pos qpos hx')]
  linarith only [he]

theorem relative {x h : ℕ} {G y : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hg : (x:ℝ)/40 ≤ G) (hy : val h ≤ y) :
    val (adjusted x h t) ≤ barrier (G*y) (-edge t)/G := by
  have hx' : 0 < (x:ℝ)/40 := by positivity
  have ht' : 0 < -edge t := by unfold edge;rw [neg_neg];positivity
  have he := barrier_eval (inside x h) (2*t) (by omega)
  rw [show ((2*t:ℕ):ℝ)/200 = -edge t by unfold edge;push_cast;ring] at he
  have hh := he.trans (barrier_mono ht'
    ((p94_5_inside_le x h).trans (mul_le_mul_of_nonneg_left hy hx'.le)))
  exact (p94_5_adjusted_le hx h t).trans ((div_le_div_of_nonneg_right hh hx'.le).trans
    (relative_barrier hx' hg ((val_nonneg _).trans hy) ht'))

def ratio (z i t : ℕ) := adjusted (i-52) (Sharp.share z i t) t
def piece (z i t : ℕ) :=
  let h := ratio z i t
  3989*ar ((t+1)^2)*h*h/(1000000*unit^2)

theorem single (hl : 100 ≤ i) (hb : 0.125 ≤ β) (ha : β ≤ 0.25)
    (hz : 0 < z) (ht : 0 < t) (hr : t ≤ 80+5*blocks i) :
    val (piece z i t) ≤
      rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) t / 100 := by
  have hg : ((i-52:ℕ):ℝ)/40 ≤ pressGap i β := by
    rw [Nat.cast_sub (by omega)]
    unfold pressGap baseP node
    push_cast
    linarith only [hb]
  have hs := Sharp.share_lower (Sharp.odds_bound hl hb ha hz le_rfl hr)
  have h := relative (by omega : 0 < i-52) ht hg hs
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * ratio z i t * ratio z i t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (t+1)| ≤ tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) h 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

def score (z i : ℕ) := block (fun u => piece z i (80+u)) (5*blocks i)

private theorem p94_5_sum_le (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]

theorem price (hl : 100 ≤ i) (hb : 0.125 ≤ β) (ha : β ≤ 0.25) (hz : 0 < z) :
    val (score z i) ≤ debitRows (Sharp.trialM z) β i (5*blocks i) := by
  apply p94_5_sum_le (5*blocks i) (fun u => piece z i (80+u))
    (fun t => rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
  intro t ht
  exact single hl hb ha hz (by omega) (by omega)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14GateProfile -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Profile
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
variable {p : Parameters} {s i j k z w d : ℕ} {m L β ξ c : ℝ} {next : Bool}

/-- Reduce the discrete signal index and increase β by the same physical
amount. The two arguments determining pressure are unchanged. -/
def idx (i d : ℕ) := max 100 (i-d)
def shifted (i d : ℕ) (β : ℝ) := β + ((i:ℝ)-idx i d)/40

private theorem p94_6_shift (hi : 101 ≤ i) (hb : 0.125 ≤ β) (ha : β + (d:ℝ)/40 ≤ 0.25) :
    0.125 ≤ shifted i d β ∧ shifted i d β ≤ 0.25 ∧
    baseP (idx i d) (shifted i d β) = baseP i β := by
  have h₁ : (idx i d:ℝ) ≤ i := by exact_mod_cast (show idx i d ≤ i by unfold idx;omega)
  have h₂ : (i:ℝ) ≤ idx i d + d := by exact_mod_cast (show i ≤ idx i d + d by unfold idx;omega)
  unfold shifted baseP node
  exact ⟨by linarith only [h₁,hb],by linarith only [ha,h₂],by ring⟩

def price (s i j w d : ℕ) :=
  (spanGap i j)^2 * Sharp.score (exponent s j w) (idx i d) / (400*unit)

private theorem p94_6_price_le (hi : 101 ≤ i) (hj : j ≤ 229) :
    floorV (price s i j w d) ≤
      (gapFloor i j)^2 * val (Sharp.score (exponent s j w) (idx i d)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap i j)^2 * Sharp.score (exponent s j w) (idx i d)) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have hn := pow_le_pow_left₀ (by positivity) (span_lower hi hj) 2
  have hu := unit_pos
  unfold floorV price val
  rw [←mul_div_assoc,le_div_iff₀ hu]
  linarith only [hh,mul_le_mul_of_nonneg_right hn
    (Nat.cast_nonneg (α:=ℝ) (Sharp.score (exponent s j w) (idx i d)))]

theorem failed (hp : p.σ=5) (hi : 101 ≤ i) (hj : j ≤ 229)
    (hb : 0.125 ≤ β) (ha : β + (d:ℝ)/40 ≤ 0.25)
    (hw : 76 ≤ w) (hu : w < origin s) (hm : (w:ℝ)/40 ≤ m)
    (hk : k ≤ price s i j w d) (f : ℕ) :
    Failed p s i j f k m L β ξ c := by
  obtain ⟨h₁,h₂,h₃⟩ := p94_6_shift hi hb ha
  have h₄ : pressGap (idx i d) (shifted i d β) = pressGap i β := by
    unfold pressGap; rw [h₃]
  have hz := exponent_pos hw s j
  have h₅ : 100 ≤ idx i d := le_max_left _ _
  refine Or.inr (Or.inr (Or.inr ⟨Sharp.trialM (exponent s j w),1,5*blocks (idx i d),
    mass hp hu hm,Sharp.trialM_pos hz,?_,by norm_num,Or.inl ?_⟩))
  · rw [←h₃]; exact admissible h₅ le_rfl h₁
  have he : floorV k ≤ floorV (price s i j w d) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
  have hc := Sharp.cost_bound h₅ h₁ h₂ hz
  unfold debitRows at hc ⊢
  rw [h₃,h₄] at hc
  exact he.trans ((p94_6_price_le hi hj).trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _)))

/-- For early centers take the minimum over the three admissible
parameter rows. Only one row is needed after s = 39. -/
def lower (s i j : ℕ) :=
  if s < 40 then min (min (price s i j 76 5) (price s i j 108 3)) (price s i j 146 0)
  else if s < 60 then price s i j 76 4 else price s i j 100 2

theorem row (hc : RowCode s m L β ξ c) (i j : ℕ) :
    ∃ w d : ℕ, 76 ≤ w ∧ w < origin s ∧ (w:ℝ)/40 ≤ m ∧ β + (d:ℝ)/40 ≤ 0.25 ∧
      lower s i j ≤ price s i j w d := by
  have he : 400 ≤ origin s := by unfold origin;omega
  unfold lower
  cases hc with
  | short h =>
    rw [if_pos h]
    exact ⟨76,5,by omega,by omega,by norm_num,by norm_num,
      (min_le_left _ _).trans (min_le_left _ _)⟩
  | medium h =>
    rw [if_pos h]
    exact ⟨108,3,by omega,by omega,by norm_num,by norm_num,
      (min_le_left _ _).trans (min_le_right _ _)⟩
  | long h =>
    rw [if_pos h]
    exact ⟨146,0,by omega,by omega,by norm_num,by norm_num,min_le_right _ _⟩
  | middle h h' =>
    rw [if_neg (not_lt.mpr h),if_pos h']
    exact ⟨76,4,by omega,by omega,by norm_num,by norm_num,le_rfl⟩
  | late h =>
    rw [if_neg (by omega : ¬s<40),if_neg (not_lt.mpr h)]
    exact ⟨100,2,by omega,by omega,by norm_num,by norm_num,le_rfl⟩

theorem truncate (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hi : 101 ≤ i) (hj : j ≤ 229) (f : ℕ) :
    Failed p s i j f (lower s i j) m L β ξ c := by
  obtain ⟨w,d,hw,hu,hm,ha,hk⟩ := row hc i j
  exact failed hp hi hj (row_bounds hc).2.1 ha hw hu hm hk f

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Profile
end
end

/- V14NewRapidCurved -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Profile
set_option maxHeartbeats 11000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {p : Parameters} {s i j k z w d q n a l u : ℕ} {m L β ξ c : ℝ} {next : Bool}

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

def credit (z i j d : ℕ) :=
  (spanGap i j)^2*score z (idx i d)/(400*unit)

private theorem p94_7_credit_le (hi : 101 ≤ i) (hj : j ≤ 229) (hu : j ≤ u) :
    floorV (credit z i u d) ≤
      (gapFloor i j)^2 * val (score z (idx i d)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap i u)^2 * score z (idx i d)) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have h₀ : (spanGap i u:ℝ)/200 ≤ (spanGap i j:ℝ)/200 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold spanGap;omega)) (by norm_num)
  have hn := pow_le_pow_left₀ (by positivity) (h₀.trans (span_lower hi hj)) 2
  unfold floorV credit val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn
    (Nat.cast_nonneg (α:=ℝ) (score z (idx i d)))]

private theorem p94_7_shift (hi : 101 ≤ i) (hb : 0.125 ≤ β) (ha : β + (d:ℝ)/40 ≤ 0.25) :
    0.125 ≤ shifted i d β ∧ shifted i d β ≤ 0.25 ∧
    baseP (idx i d) (shifted i d β) = baseP i β := by
  have h₁ : (idx i d:ℝ) ≤ i := by exact_mod_cast (show idx i d ≤ i by unfold idx;omega)
  have h₂ : (i:ℝ) ≤ idx i d + d := by exact_mod_cast (show i ≤ idx i d + d by unfold idx;omega)
  unfold shifted baseP node
  exact ⟨by linarith only [h₁,hb],by linarith only [ha,h₂],by ring⟩

theorem fail (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hi : 101 ≤ i) (hj : j ≤ 229) (hs : a ≤ s) (hl : l ≤ j) (hu : j ≤ u)
    (ha : β + (d:ℝ)/40 ≤ 0.25)
    (hw : w < origin a) (hm : (w:ℝ)/40 ≤ m)
    (ht : Lift.Valid (origin a-w) (origin a+l) q n) (hz : 0 < q+n)
    (hk : k ≤ credit (q+n) i u d) (f : ℕ) :
    Failed p s i j f k m L β ξ c := by
  obtain ⟨h₁,h₂,h₃⟩ := p94_7_shift hi (row_bounds hc).2.1 ha
  have h₄ : pressGap (idx i d) (shifted i d β) = pressGap i β := by
    unfold pressGap; rw [h₃]
  have h₅ : 100 ≤ idx i d := le_max_left _ _
  have hM := (Lift.mass hp hw hm ht).trans
    (north hp hs hl (by cases hc <;> norm_num))
  refine Or.inr (Or.inr (Or.inr ⟨Sharp.trialM (q+n),1,5*blocks (idx i d),
    hM,Sharp.trialM_pos hz,?_,by norm_num,Or.inl ?_⟩))
  · rw [←h₃]; exact admissible h₅ le_rfl h₁
  have he : floorV k ≤ floorV (credit (q+n) i u d) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
  have hx := price h₅ h₁ h₂ hz
  unfold debitRows at hx ⊢
  rw [h₃,h₄] at hx
  exact he.trans ((p94_7_credit_le hi hj hu).trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _)))

/-- A height certificate valid on the full rectangular range of centers and jumps. -/
def Hit (s i j k w d : ℕ) : Prop :=
  ∃ a l u q n, a ≤ s ∧ l ≤ j ∧ j ≤ u ∧ w < origin a ∧
    Lift.Valid (origin a-w) (origin a+l) q n ∧ 0 < q+n ∧ k < credit (q+n) i u d

/-- Test the actual row of the candidate in each of the five branches. -/
def Removed (s i j k : ℕ) (m β : ℝ) : Prop :=
  ∃ w d : ℕ, Hit s i j k w d ∧ β+(d:ℝ)/40 ≤ 0.25 ∧ (w:ℝ)/40 ≤ m

theorem exclude (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hi : 101 ≤ i) (hj : j ≤ 229)
    (hr : Removed s i j k m β) {y v : ℝ} : ¬ Necessary p next s i j k m L β ξ c y v := by
  obtain ⟨_,_,⟨_,_,_,_,_,hs,hl,hu,hw,ht,hz,hk⟩,ha,hm⟩ := hr
  exact reject hp (fail hp hc hi hj hs hl hu ha hw hm ht hz hk k)
    (Finset.mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_self k⟩)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidSlab -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 12000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k z t r l u h : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

/-- The lower endpoint fixes the admissible observation range and the pressure
gap. The upper endpoint fixes the lower bound on the posterior odds. -/
def upper (l u : ℕ) := max l (u-2)
def shareAt (z l u t : ℕ) :=
  adjusted (l-52) (Sharp.share z (upper l u) t) t
def blockDebit (z l u t : ℕ) :=
  let x := shareAt z l u t
  3989*ar ((t+5)^2)*x*x/(1000000*unit^2)
def earnings (z l u : ℕ) :=
  block (fun b => 5*blockDebit z l u (80+5*b)) (blocks l)

private theorem p94_8_likelihood (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.20) (hz : 0 < z)
    (ht : t ≤ r) (hr : r ≤ 80+5*blocks l) :
    val (Sharp.odds z (upper l u) t) ≤
      baseOdds (Sharp.trialM z) (baseP i β+0.05) (edge r) := by
  have he : l ≤ upper l u := le_max_left _ _
  have hn : blocks l ≤ blocks (upper l u) := by unfold blocks;omega
  have hx := Sharp.odds_bound (β:=0.25) (by omega : 100 ≤ upper l u)
    (by norm_num) le_rfl hz ht (by omega : r ≤ 80+5*blocks (upper l u))
  have hd : baseP i β+0.05 ≤ baseP (upper l u) 0.25+0.05 := by
    have h : (i:ℝ) ≤ upper l u + 2 := by
      exact_mod_cast (show i ≤ upper l u + 2 by unfold upper;omega)
    unfold baseP node
    linarith only [ha,h]
  have he' : 0 ≤ edge r + (baseP i β+0.05) := by
    linarith only [edge_order _ _ hr,admissible (by omega : 100 ≤ l) hi hb]
  refine hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Sharp.trialM_pos hz).le)
  linarith only [mul_nonneg (sub_nonneg.mpr hd) he',
    sq_nonneg ((baseP (upper l u) 0.25+0.05)-(baseP i β+0.05))]

private theorem p94_8_block_le (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.20) (hz : 0 < z) (ht : 0 < t)
    (htr : t ≤ r) (hr : r ≤ 80+5*blocks l) (hg : r < t+5) :
    val (blockDebit z l u t) ≤
      rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) r / 100 := by
  have hw : ((l-52:ℕ):ℝ)/40 ≤ pressGap i β := by
    rw [Nat.cast_sub (by omega)]
    unfold pressGap baseP node
    push_cast
    linarith only [hb,Nat.cast_le (α:=ℝ) |>.mpr hi]
  have hs := Sharp.share_lower (p94_8_likelihood hl hi hu hb ha hz htr hr)
  have hh := relative (by omega : 0 < l-52) ht hw hs
  have hp : 0 ≤ pressGap i β := (show 0 ≤ ((l-52:ℕ):ℝ)/40 by positivity).trans hw
  have ht' : 0 < -edge t := by unfold edge;rw [neg_neg];positivity
  have hh' := hh.trans (div_le_div_of_nonneg_right
    (barrier_A_mono (mul_nonneg hp ((val_nonneg _).trans hs)) ht'
      (neg_le_neg (edge_order _ _ htr))) hp)
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+5)^2) * shareAt z l u t * shareAt z l u t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (r+1)| ≤ tick (t+5) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity),tick]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : r+1 ≤ t+5)) (by norm_num)
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) hh' 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

theorem earnings_le (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.20) (hz : 0 < z) :
    val (earnings z l u) ≤ debitRows (Sharp.trialM z) β i (5*blocks l) := by
  apply add_five (blocks l) (fun b => blockDebit z l u (80+5*b))
    (fun t => rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
  intro b hb' t ht
  exact p94_8_block_le hl hi hu hb ha hz (by omega) (by omega) (by omega) (by omega)

def lowerRisk (z l u h : ℕ) :=
  (spanGap l h)^2 * earnings z l u / (400*unit)

theorem lowerRisk_le (hi : l ≤ i) (hj : j ≤ h) (hl : 101 ≤ l) (hr : j ≤ 229) :
    floorV (lowerRisk z l u h) ≤ (gapFloor i j)^2 * val (earnings z l u) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap l h)^2 * earnings z l u) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have h₀ : (spanGap l h:ℝ)/200 ≤ (spanGap i j:ℝ)/200 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold spanGap;omega)) (by norm_num)
  have hn := pow_le_pow_left₀ (by positivity) (h₀.trans (span_lower (by omega) hr)) 2
  unfold floorV lowerRisk val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn
    (Nat.cast_nonneg (α:=ℝ) (earnings z l u))]

def Cleared (z l u h : ℕ) :=
  8800 + (h+1)^2 ≤ 400*lowerRisk z l u h + (l-h)^2
instance (z l u h : ℕ) : Decidable (Cleared z l u h) := by unfold Cleared;infer_instance

theorem clearance (hn : Necessary p next s i j k m L β ξ c y v)
    (hi : l ≤ i) (hj : j ≤ h) (hc : Cleared z l u h) :
    k < lowerRisk z l u h := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have h₁ := Nat.pow_le_pow_left (show l-h ≤ base i j by unfold base;omega) 2
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
  unfold Cleared at hc
  simp only [pow_two] at hc h₁ h₂
  omega

theorem clear_block (hc : RowCode s m L β ξ c) (ha : β ≤ 0.20)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hr : Cleared z l u h) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hk := clearance hn hi hj hr
  have hb := (row_bounds hc).2.1
  have hg := (lowerRisk_le (z:=z) (u:=u) hi hj hl hn.indices.2.2.2.2.1).trans
    (mul_le_mul_of_nonneg_left (earnings_le hl hi hu hb ha hz) (sq_nonneg _))
  have hw := (hn.pressure _ 1 _ hm (Sharp.trialM_pos hz)
    (admissible (by omega : 100 ≤ l) hi hb) (by norm_num)).1
  have hs : (k:ℝ)+1 ≤ lowerRisk z l u h := by exact_mod_cast (show k+1 ≤ lowerRisk z l u h from hk)
  unfold floorV at hg hw
  linarith only [hg,hw,hs]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end
