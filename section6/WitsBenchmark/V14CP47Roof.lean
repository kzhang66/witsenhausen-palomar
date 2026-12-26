/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterFineSum
public import WitsBenchmark.BWCP46BackII

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
set_option Elab.async false
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackRoof
set_option maxHeartbeats 6800000
set_option maxRecDepth 25000

def thousand (x : F) := 1000*x.top/x.bot
def root (x : F) := Nat.sqrt (1000000*x.top/x.bot)

/-- Round up after scaling. The strict inequality is also valid at exact
integer points. -/
theorem round_up (x : F) : x.val < pt (thousand x + 1) := by
  have hn : 1000*x.top < (thousand x+1)*x.bot :=
    (Nat.div_lt_iff_lt_mul x.pos).mp (Nat.lt_succ_self _)
  have h := Nat.cast_lt (α:=ℝ) |>.mpr hn
  push_cast at h
  rw [F.val,pt,div_lt_div_iff₀ (bottom_pos x) (by norm_num)]
  push_cast
  linarith only [h]

theorem root_up (x : F) : x.val < (pt (root x+1))^2 := by
  have hn : 1000000*x.top < ((root x+1)*(root x+1))*x.bot :=
    (Nat.div_lt_iff_lt_mul x.pos).mp (Nat.lt_succ_sqrt _)
  have h := Nat.cast_lt (α:=ℝ) |>.mpr hn
  push_cast at h
  rw [F.val,pt,div_pow,div_lt_div_iff₀ (bottom_pos x) (by norm_num)]
  push_cast
  linarith only [h]

def first (a r : F) := thousand a + root r
def height (a r : F) := (thousand a+1) + (root r+1)

theorem height_sq {a r : F} {x : ℝ} (ha : x ≤ a.val) :
    r.val < (pt (height a r) - x)^2 := by
  have h := ha.trans_lt (round_up a)
  apply (root_up r).trans_le
  apply pow_le_pow_left₀ (by unfold pt;positivity)
  rw [height,sum_val (thousand a+1) (root r+1)]
  linarith only [h]

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackRoof
end

section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackRoof
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
variable {p : Parameters} {r y t : ℕ} {u : ℝ}

/-- B measures the entire trial bill in units of 0.04. The first
approximation omits the nonnegative cost of the right-hand tail. -/
def offset (r : ℕ) : F := hiH r - g r
def target (r : ℕ) (B : F) : F :=
  B + hiH r * hiH r - (k 25 + g r * hiH r)
def guess (r : ℕ) (B : F) : ℕ := first (offset r) (target r B)
def adjusted (r : ℕ) (B : F) : F :=
  target r B + charge r (r+guess r B)
def roof (r : ℕ) (B : F) : ℕ :=
  max (guess r B) (height (offset r) (adjusted r B))

private theorem pt_mono (hy : y ≤ t) : pt y ≤ pt t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hy) (by norm_num)

theorem right_order (hp : p.σ=5) (hy : y ≤ t) :
    rightEffort p (pt r) (pt t) ≤ rightEffort p (pt r) (pt y) := by
  have hn : 0 ≤ pt y := by unfold pt;positivity
  have ht := pt_mono hy
  unfold rightEffort
  dsimp only
  rw [←trial_right hp _ hn,←trial_right hp _ (hn.trans ht)]
  apply cond_le (right_integrable p (pt r) (pt t)) (right_integrable p (pt r) (pt y))
  intro x
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left ht _) le_rfl) _

theorem cone_lower (hp : p.σ=5) (hr : 0 < r) (hy : y ≤ t) :
    25+(pt r + pt t)^2 - (hiH r).val * (pt r + 2*pt t) -
      (charge r (r+y)).val ≤ leftEffort p (pt r) (pt t) := by
  have hc := (right_order (r:=r) hp hy).trans (charge_upper hp hr
    (show r ≤ r+y by omega) (sum_val r y).symm)
  have hh := mul_le_mul_of_nonneg_right (high_rate hp hr)
    (show 0 ≤ pt r + 2*pt t by unfold pt;positivity)
  rw [left_identity p (sum_val r t).symm,common_value,sum_val]
  ring_nf at hh ⊢
  linarith only [hc,hh]

theorem height_le {B : F} :
    (adjusted r B).val < (pt (roof r B) - ((hiH r).val - pt r))^2 := by
  have hu : (hiH r).val - pt r ≤ (offset r).val := by
    have h := val_minus (hiH r) (g r)
    rw [val_g] at h
    exact h
  have ho := (hu.trans_lt (round_up (offset r))).le
  apply (height_sq (r:=adjusted r B) hu).trans_le
  apply pow_le_pow_left₀ _ (sub_le_sub_right (pt_mono (le_max_right _ _)) _) 2
  rw [height,sum_val]
  have hn : 0 ≤ pt (root (adjusted r B)+1) := by unfold pt;positivity
  linarith only [ho,hn]

/-- Completing the square gives one strict cone bound per signal column.
No numerical comparison with the final risk index is needed here. -/
theorem cone (hp : p.σ=5) (hr : 0 < r) (B : F) (hu : 25*u ≤ B.val) :
    u < 0.04 * leftEffort p (pt r) (pt (roof r B)) := by
  have h₁ := cone_lower hp hr (show guess r B ≤ roof r B from le_max_left _ _)
  have h₂ := height_le (r:=r) (B:=B)
  have h₃ := val_minus (B + hiH r * hiH r) (k 25 + g r * hiH r)
  rw [val_plus,val_times,val_plus,val_k,Nat.cast_ofNat,val_times,
    show (g r).val = pt r from val_g r] at h₃
  change B.val + (hiH r).val*(hiH r).val -
    (25 + pt r * (hiH r).val) ≤ (target r B).val at h₃
  rw [adjusted,val_plus] at h₂
  ring_nf at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,hu]

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackRoof
end
end

section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackRoof
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {p : Parameters} {s j x L T : ℕ} {u c : ℝ}

def endpoint (j : ℕ) := 25*(j+1)
def signal (s j x : ℕ) := 5980 + 15*(s+1)+8*(j+1)-x
def beginWindow (s j : ℕ) := 120+(3*s)/2+j/3

theorem signal_eq (s j x : ℕ) (hx : x ≤ 250) :
    b0 (pt (start s+250)) (pt (endpoint j)) (pt x) = pt (signal s j x) := by
  unfold b0 pt start endpoint signal
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem endpoint_eq (j : ℕ) : pt (endpoint j) = node j+0.025 := by
  unfold pt endpoint node
  push_cast
  ring


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackRoof
end
end

noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackTail
open Parameters Local Local.Low TableBound Real Trace Packet Central
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
set_option Elab.async false

/-- The rational charges bound all five terms outside the retained window. -/
theorem gate_tails_val {R S T U : F} {r s t u : ℝ} {d v m n : ℕ}
    (hr : r ≤ R.val) (hs : s ≤ S.val) (ht : t ≤ T.val) (hu : u ≤ U.val)
    (hv : tick m < v) (hd : d < tick n) :
    (pt v + 0.46)^2 * (capTail (pt v-obs m) + r*capTail (obs n) +
      s*capTail (obs n-0.30) + t*capTail (obs n-0.60) + u*capTail (obs n-pt d)) ≤
    (gateTails R S T U d v m n).val := by
  have hg : (g (v+460)).val = pt v + 0.46 := by
    rw [val_g,Nat.cast_add,Nat.cast_ofNat,pt]
    ring
  have hn : 1500 ≤ tick n := by unfold tick;omega
  have h₀ : 0 < tick n := by omega
  have h₁ : 0 < tick n-300 := by omega
  have h₂ : 0 < tick n-600 := by omega
  have h₃ : 0 < tick n-d := by omega
  simp only [gateTails,val_times,val_plus,hg,←sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [←tick_value m,←tick_value n,←delta_val hv.le,←delta_val hd.le,
    ←show pt 300=0.30 by norm_num [pt],←show pt 600=0.60 by norm_num [pt],
    ←delta_val (show 300 ≤ tick n by omega),←delta_val (show 600 ≤ tick n by omega)]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (tail_price (show 0 < v-tick m by omega))
    (mul_le_mul hr (tail_price h₀) (small_tail h₀) (nonneg _)))
    (mul_le_mul hs (tail_price h₁) (small_tail h₁) (nonneg _)))
    (mul_le_mul ht (tail_price h₂) (small_tail h₂) (nonneg _)))
    (mul_le_mul hu (tail_price h₃) (small_tail h₃) (nonneg _))


open Saving.Near
variable {c : ℝ}

/-- The refined numerical test uses the conservative radius 0.46,
    which dominates both shorter-interval radii. -/
theorem radius_bound (p : Parameters) (l A e Q L ξ : ℝ)
    (hc : c ∈ Icc (0:ℝ) 0.46) (hv : 0 ≤ b0 A Q ξ) (hl : 0 ≤ L)
    (hQ : Q ∈ Icc (0:ℝ) 5.75) :
    bill p l A e Q L ξ c ≤ bill p l A e Q L ξ 0.46 := by
  simp only [bill,obsTable]
  refine add_le_add le_rfl (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold obsCap
  split
  · exact le_rfl
  have hh := envelope_pos p A (obs i) hQ hl
  have hb : 0 < coverB (b0 A Q ξ) (obs i) := positive_bell _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hv hc.1)
    (add_le_add le_rfl hc.2) _) (sum_harm hh hb.le).1


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackTail
end
