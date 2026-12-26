/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP47Wide
public import WitsBenchmark.V14CP47Fee

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fee
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 15000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z t : ℕ} {β : ℝ} {next : Bool}
section
variable {a b : ℝ}

/-- Positive-part square increments are bounded by the increments of
the full square when the displacement is nonnegative. -/
theorem step {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : a ≤ b) :
    leftPiece b x ≤ leftPiece a x + (b^2-a^2) := by
  unfold leftPiece
  rcases le_total x a with he|he
  · rw [max_eq_left (sub_nonneg.mpr (he.trans h)),max_eq_left (sub_nonneg.mpr he)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) hx]
  rw [max_eq_right (sub_nonpos.mpr he)]
  have hb := pow_le_pow_left₀ ha h 2
  rcases le_total x b with he'|he'
  · rw [max_eq_left (sub_nonneg.mpr he')]
    have hc := pow_le_pow_left₀ ha he 2
    linarith only [hc,mul_nonneg (sub_nonneg.mpr he') hx]
  rw [max_eq_right (sub_nonpos.mpr he')]
  linarith only [hb]

theorem growth (hp : p.σ=5) (u : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    leftEffort p u b ≤ leftEffort p u a + (b^2-a^2) := by
  have hh : (∫ x in Ioi u, leftPiece b (x-u) ∂p.source) ≤
      ∫ x in Ioi u, leftPiece a (x-u) + (b^2-a^2) ∂p.source := by
    apply setIntegral_mono_on (left_integrable p u b).integrableOn
      ((left_integrable p u a).add (integrable_const (b^2-a^2))).integrableOn measurableSet_Ioi
    intro x hx
    exact step (sub_nonneg.mpr (le_of_lt hx)) ha h
  rw [integral_add (left_integrable p u a).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul] at hh
  rw [←trial_left hp u ha,←trial_left hp u (ha.trans h),conditional_formula,conditional_formula,
    div_le_iff₀ (tpos p u),add_mul,div_mul_cancel₀ _ (tpos p u).ne',mul_comm (b^2-a^2),tail]
  exact hh

theorem cone_growth (hp : p.σ=5) (u : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    coneMean p u b ≤ coneMean p u a + (b-a) := by
  have he := growth hp u (show 0 ≤ 5*sqrt a by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))
  rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt (ha.trans h)] at he
  rw [cone_cost_mean hp,cone_cost_mean hp]
  linarith only [he]

end
def len (s b : ℕ) := if b=5 then 2700 else if b=7 then 3650 else Calc.length (Calc.start s+250)
def delta (b : ℕ) := if b=5 then 250 else if b=7 then 150 else 0
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fee
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
def span (s b : ℕ) := if b=5 then (2.7:ℝ) else if b=7 then 3.65 else maxLength (centerHi s)
def shift (b : ℕ) := if b=5 then (0.25:ℝ) else if b=7 then 0.15 else 0
def pad (b : ℕ) := if b=5 then (0.26:ℝ) else if b=7 then 0.35 else 0.46

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 31000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {s b i j k r t z : ℕ} {next : Bool} {m L β ξ c y w : ℝ}

/-- In the cone comparison one need only pay for the loss up to the
    actual upper end of the possible row price interval. -/
def height (s j : ℕ) :=
  Nat.sqrt (625*(riskUnits s j+(j+1)*(j+1)))+1

theorem above (s j : ℕ) :
    capRisk s j+0.04*(node j+0.025)^2 ≤ 0.04*(Calc.pt (height s j))^2 := by
  have he := cap_units s j
  rw [← risk_cast] at he
  push_cast at he
  have hh : 625*(riskUnits s j+(j+1)*(j+1)) < height s j * height s j :=
    Nat.lt_succ_sqrt _
  have hu := Nat.cast_lt (α:=ℝ) |>.mpr hh
  push_cast at hu
  unfold node Calc.pt
  linarith only [he,hu]

theorem within (hn : Necessary p next s i j k m L β ξ c y w) :
    minPrice i j k ≤ 0.04*(Calc.pt (height s j))^2 := by
  apply le_trans _ (above s j)
  have h : 0 ≤ capRisk s j := by
    unfold capRisk firstCap cutCap
    split_ifs <;> norm_num
  apply max_le _ hn.upper.le
  have h₁ : 0 ≤ node j := by unfold node;positivity
  linarith only [sq_nonneg (node j),h,h₁]

def total (B : Calc.F) (r t : ℕ) :=
  B + Calc.g t*Calc.g t + Calc.hiH r * Calc.g (r+2*t) +
    Calc.charge r (r+t) - Calc.common (r+t)

def paid (B : Calc.F) (r t : ℕ) := Calc.BackRoof.root (total B r t)+1

theorem total_price (hp : p.σ = 5) (B : Calc.F) (hr : 0 < r) :
    B.val + (Calc.pt t)^2 - leftEffort p (Calc.pt r) (Calc.pt t) <
      (Calc.pt (paid B r t))^2 := by
  have h := Calc.BackRoof.cone_lower (t:=t) hp hr le_rfl
  apply lt_of_le_of_lt _ (Calc.BackRoof.root_up (total B r t))
  unfold total
  apply le_trans _ (Calc.val_minus _ _)
  rw [Calc.val_plus,Calc.val_plus,Calc.val_plus,Calc.val_times,Calc.val_times,
    Calc.val_g,Calc.val_g,Calc.common_value,Calc.sum_val]
  unfold Calc.pt at h ⊢
  push_cast
  linarith only [h]

theorem balance (hp : p.σ=5) (B : Calc.F) (hr : 0 < r)
    (he : Calc.pt r = centerLo s+node j)
    (hn : Necessary p next s i j k m L β ξ c y w)
    (hb : 25*bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c ≤ B.val) :
    w + minPrice i j k < 0.04*(Calc.pt (paid B r (height s j)))^2 := by
  have h := total_price (t:=height s j) hp B hr
  rw [he] at h
  have ht := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) (within hn)
  rw [cone_cost_mean hp,cone_cost_mean hp] at ht
  have he' : 5*Real.sqrt (0.04*(Calc.pt (height s j))^2) = Calc.pt (height s j) := by
    have hx : 0 ≤ Calc.pt (height s j) := by unfold Calc.pt;positivity
    rw [show 0.04*(Calc.pt (height s j))^2 = (Calc.pt (height s j)/5)^2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  rw [he'] at ht
  linarith only [hn.trial,hn.cone,h,ht,hb]


end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
open Calc.BackRoof (endpoint signal signal_eq endpoint_eq)
set_option maxHeartbeats 33000000
set_option maxRecDepth 58000
set_option Elab.async false
variable {p : Parameters} {s b i j k l u h z t d g a v r A q L x m n : ℕ}
variable {y w : ℝ} {next : Bool}

def Price (s j r t : ℕ) (B : Calc.F) : Prop :=
  paid B r (height s j) ≤ t ∨ Calc.BackRoof.roof r B ≤ t

instance (s j r t : ℕ) (B : Calc.F) : Decidable (Price s j r t B) := by
  unfold Price
  infer_instance

def PaidAt (s j l A q L v m n t : ℕ) : Prop :=
  Calc.Guarded l A q L v ∧ Calc.BackWide.Window A q v m n ∧
  Price s j (l+q-25) t (Calc.BackWide.allowance l A q L v m n)

instance (s j l A q L v m n t : ℕ) : Decidable (PaidAt s j l A q L v m n t) := by
  unfold PaidAt
  infer_instance

def Bill (s b j m n t : ℕ) : Prop :=
  PaidAt s j (Calc.start s) (Calc.start s+250) (endpoint j) (Fee.len s b)
    (signal s j (Fee.delta b)) m n t

instance (s b j m n t : ℕ) : Decidable (Bill s b j m n t) := by unfold Bill;infer_instance

private theorem mono {a b : ℕ} (hab : a ≤ b) :
    0.04*(Calc.pt a)^2 ≤ 0.04*(Calc.pt b)^2 := by
  unfold Calc.pt
  gcongr

theorem priced (hp : p.σ=5) (B : Calc.F) (hr : 0 < r)
    (he : Calc.pt r = centerLo s+node j)
    {M P β ξ c : ℝ} (hn : Necessary p next s i j k M P β ξ c y w)
    (hb : 25*bill p (centerLo s) (centerHi s) (node j) (node j+0.025) P ξ c ≤ B.val)
    (ht : Price s j r t B) :
    w+minPrice i j k < 0.04*(Calc.pt t)^2 := by
  rcases ht with ht|ht
  · exact (balance hp B hr he hn hb).trans_le (mono ht)
  have h₁ := Calc.BackRoof.cone hp hr B hb
  rw [he] at h₁
  rcases le_total (minPrice i j k) (0.04*(Calc.pt (Calc.BackRoof.roof r B))^2) with h|h
  · have h₂ := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) h
    rw [cone_cost_mean hp,cone_cost_mean hp] at h₂
    have hn₁ : 0 ≤ Calc.pt (Calc.BackRoof.roof r B) := by unfold Calc.pt;positivity
    have he' : 5*Real.sqrt (0.04*(Calc.pt (Calc.BackRoof.roof r B))^2) =
        Calc.pt (Calc.BackRoof.roof r B) := by
      rw [show 0.04*(Calc.pt (Calc.BackRoof.roof r B))^2 = (Calc.pt (Calc.BackRoof.roof r B)/5)^2 by ring,
        Real.sqrt_sq (by positivity)]
      ring
    rw [he'] at h₂
    apply lt_of_lt_of_le _ (mono ht)
    linarith only [hn.trial,hn.cone,h₁,h₂]
  have h₂ := h₁.trans_le (floor_cost hp le_rfl (by unfold Calc.pt;positivity) h)
  rw [cone_cost_mean hp] at h₂
  linarith only [hn.trial,hn.cone,h₂,hn.nonneg]

theorem price (hp : p.σ=5) (ht : Bill s b j m n t)
    (hn : Necessary p next s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40) (shift b) (pad b) y w) :
    w+minPrice i j k < 0.04*(Calc.pt t)^2 := by
  obtain ⟨hg,hw,h⟩ := ht
  have hx : Fee.delta b ≤ 250 := by unfold Fee.delta; split_ifs <;> decide
  have hc : pad b ∈ Icc (0:ℝ) 0.46 := by unfold pad; split_ifs <;> norm_num
  have hl : Calc.pt (Fee.len s b) = span s b := by
    unfold Fee.len span
    split_ifs
    · norm_num [Calc.pt]
    · norm_num [Calc.pt]
    rw [Calc.pt_length,Calc.pt_high]
  have hd : Calc.pt (Fee.delta b) = shift b := by
    unfold Fee.delta shift
    split_ifs <;> norm_num [Calc.pt]
  have hb := Calc.BackWide.budget hp hg hw (signal_eq s j _ hx) hc
  rw [Calc.pt_high,Calc.pt_start,endpoint_eq,add_sub_cancel_right,hl,hd] at hb
  have he : Calc.pt (Calc.start s+endpoint j-25) = centerLo s+node j := by
    rw [Calc.delta_val (by unfold endpoint;omega),Calc.sum_val,Calc.pt_start,endpoint_eq,
      show Calc.pt 25=0.025 by norm_num [Calc.pt]]
    ring
  exact priced hp _ (by unfold endpoint Calc.start;omega) he hn hb h


end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {s b i j k a A x h : ℕ} {next : Bool} {y w : ℝ}

theorem block (hp : p.σ=5) (hs : a ≤ s) (hS : s ≤ A) (hj : x ≤ j) (hj' : 101 ≤ j)
    (hh : j ≤ h) (hi : 101 ≤ i) (hi' : i ≤ j)
    (hB : Calc.BackProof.Cover a A b x h 0)
    (hn : Necessary p next s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40) (shift b) (pad b) y w) :
    False := by
  obtain ⟨m,n,t,hbill,hl⟩ := back_transfer hp hs hS hj hj' hh hi hi' hB hn
  exact (not_le_of_gt (price hp (show Bill s b j m n t from hbill) hn)) hl

theorem back_seven (hp : p.σ=5) (hs : s ≤ 6) (hj : 101 ≤ j) (hh : j ≤ 181)
    (hi : 101 ≤ i) (hi' : i ≤ j)
    (hn : Necessary p next s i j k 2.7 3.65 0.175 0.15 0.35 y w) : False := by
  apply block hp (Nat.zero_le s) hs hj hj hh hi hi' Calc.BackProof.certifiedBackII
    (next:=next) (y:=y) (w:=w) (k:=k)
  norm_num [width,span,shift,pad] at hn ⊢
  exact hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
