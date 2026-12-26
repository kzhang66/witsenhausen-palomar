/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Direct
public import WitsBenchmark.V14NewRapidRows60Ray

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Fee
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
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Fee
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Prices
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 17000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z t b A B o : ℕ} {β : ℝ} {next : Bool}

def share (A B o : ℕ) := A*o*unit/(B*unit + A*o)

theorem share_le {P : ℝ} (hB : 0 < B) (h : val o ≤ P) :
    val (share A B o) ≤ (A:ℝ)*P/(B+A*P) := by
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hp := (val_nonneg o).trans h
  have hu := unit_pos
  have hc := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) A)
  have hh : 0 ≤ (A:ℝ)*val o := mul_nonneg (Nat.cast_nonneg _) (val_nonneg _)
  refine le_trans ?_ (show (A:ℝ)*val o/(B+A*val o) ≤ A*P/(B+A*P) from ?_)
  · have hm := lower_div (A*o*unit) (B*unit+A*o)
    push_cast at hm
    have he : (B:ℝ)+A*((o:ℝ)/unit) = (B*unit+A*o)/(unit:ℝ) := by
      rw [add_div,mul_div_cancel_right₀ _ hu.ne',mul_div_assoc]
    unfold val share
    rw [he,←mul_div_assoc,div_div_div_cancel_right₀ hu.ne',div_le_div_iff₀ hu (by positivity)]
    exact hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc hB'.le]

def atom (A B z l t : ℕ) : ℕ :=
  3989 * ar ((t+1)^2) * share A B (Sharp.odds z (l-10) t) / (1000000*unit)

private theorem scale {x t q u : ℝ} (hu : 0 < u) (hh : x * (1000000 * u) ≤ 3989*q*t) :
    100*(x/u) ≤ 0.3989*(q/u)*(t/u) := by
  rw [←mul_div_assoc,←mul_div_assoc (0.3989:ℝ),div_mul_div_comm]
  rw [div_le_div_iff₀ hu (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hu.le]

private theorem ratio {a b P c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ P)
    (he : 100*x ≤ c*(a*P/(b+a*P))) :
    b*x ≤ a*(c*(b/a*P/(P+b/a))/100) := by
  have h₁ : a*(b/a*P/(P+b/a)) = b*(a*P/(b+a*P)) := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left he hb.le,congrArg (fun y => c*y) h₁]

theorem single (hA : 0 < A) (hB : 0 < B) (hi : 101 ≤ i)
    (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    (B:ℝ)*val (atom A B z (i+b) t) ≤
      A*(feeRect (Sharp.trialM z) (baseP i β+0.05) (B/A) t / 100) := by
  have hm := LocalWeight.matched (t:=t) hi hw hz
  have hs := share_le (A:=A) hB hm
  have he := lower_div
    (3989 * ar ((t+1)^2) * share A B (Sharp.odds z (i+b-10) t)) (1000000*unit)
  push_cast at he
  have hy : |-edge (t+1)| ≤ tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  have hr := mul_le_mul (bell_floor hy) hs (val_nonneg _) (gaussianPDFReal_nonneg ..)
  exact ratio (by exact_mod_cast hA) (by exact_mod_cast hB) ((val_nonneg _).trans hm)
    ((scale unit_pos he).trans hr)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Prices
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Toll
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 30000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k l u h B z t d g : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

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

private theorem quadratic {X Y D G C U H N : ℝ} (hc : 0 ≤ C) (hu : 0 < U) (hn : 0 ≤ N)
    (hd : 0 ≤ D) (hg : 0 ≤ G) (hs : D+G ≤ X+Y) (hy : G ≤ Y)
    (h : H*(U+C) ≤ 625*N*C*(D+G)^2 ∨
      U*D ≤ C*G ∧ U*H ≤ 625*N*(U*D^2+C*G^2)) :
    U*H ≤ 625*N*(U*X^2+C*Y^2) := by
  rcases h with hh|⟨hh,hv⟩
  · have ha := pow_le_pow_left₀ (add_nonneg hd hg) hs 2
    have hb : H*(U+C) ≤ 625*N*C*(X+Y)^2 :=
      hh.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    have hl := mul_le_mul_of_nonneg_left hb hu.le
    apply le_of_mul_le_mul_right _ (show 0 < U+C by positivity)
    linarith only [hl,mul_nonneg hn (sq_nonneg (U*X-C*Y))]
  apply hv.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_nonneg hu.le (sq_nonneg (X-D)),mul_nonneg hc (sq_nonneg (Y-G)),
    mul_nonneg (mul_nonneg hu.le hd) (sub_nonneg.mpr hs),
    mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hy)]

def cost (B t h : ℕ) := t^2+B*250000+625*(B-1)*(8800+(h+1)^2)
def amount (z B l u : ℕ) :=
  block (fun v => Prices.atom 1 B z (u+8) v) (80+LocalWeight.count (l+8))

def Enough (t z B l u h d g : ℕ) : Prop :=
  let H := cost B t h
  let C := amount z B l u
  0 < B ∧ d+g+2 ≤ 4*l ∧ g+h+1 ≤ 5*l ∧
  (H*(unit+C) ≤ 625*B*C*(d+g)^2 ∨ unit*d ≤ C*g ∧ unit*H ≤ 625*B*(unit*d^2+C*g^2))

instance (t z B l u h d g : ℕ) : Decidable (Enough t z B l u h d g) := by
  unfold Enough
  infer_instance

private theorem transfer (hm : 0 < Sharp.trialM z) (hi : i ≤ u)
    (ht : 1.275-baseP i β ≤ edge t) :
    baseOdds (Sharp.trialM z) (baseP u β+0.05) (edge t) ≤
      baseOdds (Sharp.trialM z) (baseP i β+0.05) (edge t) := by
  have hd : baseP i β+0.05 ≤ baseP u β+0.05 := by
    have hv : (i:ℝ) ≤ u := by exact_mod_cast hi
    unfold baseP node
    linarith only [hv]
  have he : 0 ≤ edge t + (baseP i β+0.05) := by linarith only [ht]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hm.le
  linarith only [mul_nonneg (sub_nonneg.mpr hd) he,
    sq_nonneg ((baseP u β+0.05)-(baseP i β+0.05))]

private theorem row_mono (hN : 0 < B) (hz : 0 < z) (hi : i ≤ u)
    (ht : 1.275-baseP i β ≤ edge t) :
    feeRect (Sharp.trialM z) (baseP u β+0.05) B t ≤
      feeRect (Sharp.trialM z) (baseP i β+0.05) B t := by
  have hm := Sharp.trialM_pos hz
  have he := transfer hm hi ht
  have hp (v : ℕ) : 0 < baseOdds (Sharp.trialM z) (baseP v β+0.05) (edge t) :=
    mul_pos hm (exp_pos _)
  unfold feeRect
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg ..)
  rw [div_le_div_iff₀ (by have := hp u; positivity) (by have := hp i; positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (B:ℝ))]

theorem start_point (hl : 101 ≤ l) (hi : l ≤ i) (hw : β=(8:ℝ)/40) :
    1.275-baseP i β ≤ edge (80+LocalWeight.count (l+8)) := by
  apply le_trans _ (LocalWeight.usable hl hw)
  have hv : (l:ℝ) ≤ i := by exact_mod_cast hi
  unfold baseP node
  linarith only [hv]

private theorem tally (n : ℕ) (f : ℕ → ℕ) (r : ℕ → ℝ)
    (h : ∀ v < n, (B:ℝ)*val (f v) ≤ r v) :
    (B:ℝ)*val (block f n) ≤ ∑ v ∈ Finset.range n, r v := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun v hv => h v (by omega))) (h n (Nat.lt_succ_self _)))
    change (B:ℝ)*val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div,mul_add]

theorem amount_le (hN : 0 < B) (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hw : β=(8:ℝ)/40) (hz : 0 < z) :
    (B:ℝ)*val (amount z B l u) ≤
      feeRows (Sharp.trialM z) β B i (LocalWeight.count (l+8)) := by
  apply tally (80+LocalWeight.count (l+8)) (fun v => Prices.atom 1 B z (u+8) v)
    (fun v => feeRect (Sharp.trialM z) (baseP i β+0.05) B (0+v)/100)
  intro v hv
  rw [Nat.zero_add]
  have ht := (start_point hl hi hw).trans (edge_order _ _ hv.le)
  have hx := Prices.single (t:=v) (A:=1) (by decide) hN (by omega : 101 ≤ u) hw hz
  rw [Nat.cast_one,div_one,one_mul] at hx
  exact hx.trans (div_le_div_of_nonneg_right (row_mono hN hz hu ht) (by norm_num))

private theorem convert_price {r a v C U N K : ℝ} (hu : 0 < U)
    (h : U*(r^2+N*250000*(K+1)) ≤ 625*(U*(a^2+400*K)+N*v^2*C)) :
    0.04*(r/1000)^2 + N*((K+1)/100) ≤
      K/100+0.04*(a/40)^2 + (v/200)^2*(N*(C/U)) := by
  rw [←mul_div_assoc N C U,←mul_div_assoc _ (N*C) U,←sub_le_iff_le_add',le_div_iff₀ hu]
  linarith only [h]

theorem allowance (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hw : β=(8:ℝ)/40) (hz : 0 < z) (ht : Enough t z B l u h d g)
    (hn : Necessary p next s i j k m L β ξ c y w) :
    0.04*(Calc.pt t)^2 + (B:ℝ)*(floorV k+0.01) ≤ minPrice i j k +
      (gapFloor i j)^2*feeRows (Sharp.trialM z) β B i (LocalWeight.count (l+8)) := by
  obtain ⟨hB,hs,hg,hq⟩ := ht
  have hs' : (d:ℝ)+g ≤ (base i j:ℝ)+spanGap i j := by
    exact_mod_cast (show d+g ≤ base i j+spanGap i j by unfold base spanGap; omega)
  have hg' : (g:ℝ) ≤ spanGap i j := by
    exact_mod_cast (show g ≤ spanGap i j by unfold spanGap; omega)
  have hw' := quadratic (H:=(cost B t h:ℝ)) (Nat.cast_nonneg (amount z B l u))
    unit_pos (Nat.cast_nonneg B) (Nat.cast_nonneg d) (Nat.cast_nonneg g) hs' hg'
    (by exact_mod_cast hq)
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ := Nat.mul_le_mul (Nat.add_le_add_right hj 1) (Nat.add_le_add_right hj 1)
  have h₂ := risk_max s j
  have hh : 400*(k:ℝ)+(base i j:ℝ)^2 ≤ 8800+((h:ℝ)+1)^2 := by
    exact_mod_cast (show 400*k+(base i j)^2 ≤ 8800+(h+1)^2 by simp only [pow_two]; omega)
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  have h₀ := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (sub_nonneg.mpr hb) unit_pos.le)
  unfold cost at hw'
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hB] at hw'
  push_cast at hw'
  have hx := convert_price (r:=t) (a:=base i j) (v:=spanGap i j) (N:=B) (K:=k)
    (C:=amount z B l u) unit_pos (by linarith only [hw',h₀])
  have hd : 0.04*((base i j:ℝ)/40)^2 ≤ minEffort i j :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (distance i j) 2) (by norm_num)
  have hm : floorV k + 0.04*((base i j:ℝ)/40)^2 ≤ minPrice i j k :=
    (add_le_add le_rfl hd).trans (le_max_right _ _)
  have hh' := mul_le_mul (pow_le_pow_left₀ (by positivity) (span_lower (hl.trans hi)
    hn.indices.2.2.2.2.1) 2) (amount_le hB hl hi hu hw hz)
    (mul_nonneg (Nat.cast_nonneg _) (val_nonneg _)) (sq_nonneg _)
  unfold Calc.pt floorV
  apply le_trans _ (add_le_add hm hh')
  unfold val floorV
  linarith only [hx]

open Calc.Ray.Late Calc.Ray.Rows60Ray
theorem exclude_all_late (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (ht : Check s t j) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (he : Enough t z B l u h d g) (hn : Necessary p next s i j k m L β ξ c y w) :
    False := by
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  let v := 0.04*(Calc.pt t)^2
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  rcases le_total v (minPrice i j k) with hv|hv
  · have hd := (full_bill hp (by omega) hc ht hv).trans_le hy
    linarith only [hd,hn.trial,hn.nonneg]
  have hB : 0 < B := he.1
  have hd := (hn.pressure _ (B:ℝ) _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
    (by positivity)).2
  have ha := allowance hl hi hu hj hw hz he hn
  have hx := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  have hf := full_bill hp (by omega) hc ht (le_refl v)
  change v + _ ≤ _ at ha
  linarith only [hf,hx,ha,hn.trial,hy,hd]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Toll
