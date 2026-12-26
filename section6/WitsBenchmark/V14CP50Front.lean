/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP49Uniform
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14NewRapidRows60Gain
public import WitsBenchmark.V14NewRapidRows60Closed
public import WitsBenchmark.BP_V14NewRapidRows60Pack5_M
public import WitsBenchmark.V14NewRapidRows60Strong

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CP50Dense
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Calc
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s j w z A B i l : ℕ} {m : ℝ}

open CutBills.Numeric
open Rows60Fine (adjusted relative)
variable {t b h k : ℕ} {β L ξ c y v : ℝ} {next : Bool}

def narrowSpan (i h : ℕ) := 50*i-9*(h+1)
def ratio (z l t : ℕ) := adjusted (l-57) (CutBills.Numeric.share z (l-10) t) t
def piece (z l t : ℕ) :=
  let r := ratio z l t
  3989*ar ((t+1)^2)*r*r/(1000000*unit^2)
def score (z l : ℕ) := block (fun u => piece z l (80+u)) (CutBills.Numeric.count l)
def radius (z i b h : ℕ) := (narrowSpan i h)^2*score z (i+b)/(40000*unit)

theorem single (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) (ht : 0 < t) :
    val (piece z (i+b) t) ≤
      rateRect (CutBills.Numeric.trial z) (baseP i β+0.05) (pressGap i β) t / 100 := by
  have hg : ((i+b-57:ℕ):ℝ)/40 ≤ pressGap i β := by
    rw [Nat.cast_sub (by omega)]
    unfold pressGap baseP node
    push_cast
    linarith only [hw]
  have hs := CutBills.Numeric.share_lower (CutBills.Numeric.matched (t:=t) hi hw hz)
  have h := relative (by omega : 0 < i+b-57) ht hg hs
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * ratio z (i+b) t * ratio z (i+b) t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (t+1)| ≤ Outer.Gap.tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) h 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

private theorem sum_le (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]

theorem price (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (score z (i+b)) ≤ debitRows (CutBills.Numeric.trial z) β i (CutBills.Numeric.count (i+b)) := by
  apply sum_le (CutBills.Numeric.count (i+b)) (fun u => piece z (i+b) (80+u))
    (fun t => rateRect (CutBills.Numeric.trial z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
  intro t _
  exact single hi hw hz (by omega)

theorem radius_le (hi : 101 ≤ i) (hj : j ≤ h) (hu : h ≤ 119) :
    floorV (radius z i b h) ≤ (gapFloor i j)^2 * val (score z (i+b)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((narrowSpan i h)^2 * score z (i+b)) (40000*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have hs : (narrowSpan i h:ℝ)/2000 ≤ gapFloor i j := by
    have hu' : (h:ℝ) ≤ 119 := by exact_mod_cast hu
    have hj' := Nat.cast_le (α:=ℝ) |>.mpr hj
    unfold narrowSpan gapFloor slopeEdge Saving.Near.rate node
    have h₃ : (j:ℝ)/40+0.025 ≤ 3 := by linarith only [hu',hj']
    rw [Nat.cast_sub (by omega),if_pos h₃]
    push_cast
    linarith only [hj']
  have hn := pow_le_pow_left₀ (by positivity) hs 2
  unfold floorV radius val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) (score z (i+b)))]

theorem reject (hw : β=(b:ℝ)/40) (hm : CutBills.Numeric.trial z ≤ floorProb p s j m) (hz : 0 < z)
    (hu : j ≤ 119) (hk : k < radius z i b j)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hg := (radius_le (z:=z) (b:=b) hi le_rfl hu).trans
    (mul_le_mul_of_nonneg_left (price hi hw hz) (sq_nonneg _))
  have hx := (hn.pressure _ 1 _ hm (CutBills.Numeric.positive hz) (CutBills.Numeric.usable hi hw) (by norm_num)).1
  have hs : (k:ℝ)+1 ≤ radius z i b j := by exact_mod_cast (show k+1 ≤ radius z i b j from hk)
  unfold floorV at hg hx
  linarith only [hg,hx,hs]

structure Mark where
  l : ℕ
  z : ℕ
  f : ℕ

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CP50Dense
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CP50Entry
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near GateCount CP50Dense CutBills.Numeric
open CutBills (north)
set_option maxHeartbeats 28000000
set_option maxRecDepth 46000
set_option Elab.async false
variable {p : Parameters} {s i j k a b : ℕ} {next : Bool} {m L β ξ c y v : ℝ}
def bands (s : ℕ) : List ℕ :=
  if s < 40 then [5,7,10] else if s < 60 then [6] else [8]
def width (b : ℕ) := if b=7 then 108 else if b=10 then 146 else if b=8 then 100 else 76
def span (s b : ℕ) := if b=5 then (2.7:ℝ) else if b=7 then 3.65 else maxLength (centerHi s)
def shift (b : ℕ) := if b=5 then (0.25:ℝ) else if b=7 then 0.15 else 0
def pad (b : ℕ) := if b=5 then (0.26:ℝ) else if b=7 then 0.35 else 0.46

theorem unpack (hc : RowCode s m L β ξ c) :
    ∃ b ∈ bands s, m=(width b:ℝ)/40 ∧ L=span s b ∧ β=(b:ℝ)/40 ∧ ξ=shift b ∧ c=pad b := by
  cases hc with
  | short h => exact ⟨5,by norm_num [bands,h,width,span,shift,pad]⟩
  | medium h => exact ⟨7,by norm_num [bands,h,width,span,shift,pad]⟩
  | long h => exact ⟨10,by norm_num [bands,h,width,span,shift,pad]⟩
  | middle h h' => exact ⟨6,by norm_num [bands,not_lt.mpr h,h',width,span,shift,pad]⟩
  | late h => exact ⟨8,by norm_num [bands,not_lt.mpr h,show ¬ s < 40 by omega,width,span,shift,pad]⟩

def ValidAt (a b w i : ℕ) (t : Mark) : Prop :=
  w < origin a ∧ 0 < t.z ∧
    CutBills.Numeric.Certified (25*(origin a-w)) (25*(origin a+t.l)) t.z ∧
    t.f ≤ CP50Dense.score t.z (i+b)

instance (a b w i : ℕ) (t : Mark) : Decidable (ValidAt a b w i t) := by unfold ValidAt;infer_instance
def cap (a i j : ℕ) := (intercept a+399+(j+1)*(j+1)-(i-j)*(i-j))/400

def Meets (a i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ cap a i j ≤ narrowSpan i j ^ 2 * t.f / (40000*Wits.Gaussian.V14.Outer.Gap.unit)

def Test (a b i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, ValidAt a b (width b) i t) ∧
  ∀ u : Fin 53, let j := 48 + u.val
                27 < cap a i j → ∃ t ∈ xs, Meets a i j t

instance (a i j : ℕ) (t : Mark) : Decidable (Meets a i j t) := by unfold Meets;infer_instance
instance (a b i : ℕ) (xs : List Mark) : Decidable (Test a b i xs) := by unfold Test;infer_instance

def Covered (a b : ℕ) : Prop :=
  ∀ i, 111 ≤ i → i ≤ 190 → ∃ xs, Test a b i xs

theorem certify (f : ℕ → List Mark) (ht : ∀ u : Fin 80, Test a b (111+u.val) (f (111+u.val))) :
    Covered a b := by
  intro i hil hir
  have hx := ht ⟨i-111,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

theorem cutoff {m β : ℝ} (hj : j ≤ 100) (hk : 27 ≤ k)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    k < 48 ∧ i ≤ 190 ∧ k < cap s i j := by
  have hi := hn.indices.2.1
  have hv := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ := risk_max s j
  have h₂ : riskUnits s j ≤ intercept s := min_le_left _ _
  have hh := Nat.mul_le_mul (show j+1 ≤ 101 by omega) (show j+1 ≤ 101 by omega)
  have he : base i j = i-j := by unfold base;omega
  rw [he] at hv
  have hu : i ≤ 190 := by
    by_contra! h
    have hs := Nat.mul_le_mul (show 91 ≤ i-j by omega) (show 91 ≤ i-j by omega)
    omega
  unfold cap
  omega

theorem long (hp : p.σ=5) (hs : a ≤ s) (he : intercept a = intercept s)
    (hi : 111 ≤ i) (hj : j ≤ 100) (hk : 27 ≤ k) (ht : Covered a b)
    (hn : Necessary p next s i j k ((width b:ℝ)/40) L ((b:ℝ)/40) ξ c y v) : False := by
  obtain ⟨_,hu,hv⟩ := cutoff hj hk hn
  unfold cap at hv
  rw [← he] at hv
  have hj' := hn.indices.2.2.2.1
  obtain ⟨xs,hr,ht'⟩ := ht i hi hu
  have ht'' := ht' ⟨j-48,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj'] at ht''
  obtain ⟨t,htm,hl,hq⟩ := ht'' (lt_of_le_of_lt hk hv)
  obtain ⟨hw,hz,hmass,ef⟩ := hr t htm
  have hm : 0 < (width b:ℝ)/40 := by unfold width;split_ifs <;> norm_num
  have hM := (CutBills.Numeric.mass hp hw le_rfl hmass).trans (north hp hs hl hm)
  apply CP50Dense.reject rfl hM hz (by omega) _ hn
  unfold CP50Dense.radius
  exact hv.trans_le (hq.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ ef)))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CP50Entry
