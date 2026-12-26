/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot005
public import WitsBenchmark.V14CP94Depot007_T
public import WitsBenchmark.V14SavingOuterBell_M
public import WitsBenchmark.V14NewRapidRayPlan

@[expose] public section

/- V14NewAtlasEntry30 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}

def ask (i j : ℕ) := min 27 ((9199+(j+1)*(j+1)-(i-j)*(i-j))/400)

theorem upper_index {next : Bool} (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ e y v) : k < ask i j := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hh := risk_max s j
  have hm := Nat.mul_le_mul (show i-j ≤ base i j by unfold base;omega)
    (show i-j ≤ base i j by unfold base;omega)
  unfold ask
  omega

theorem rectangle {next : Bool} (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ e y v)
    (hx : ¬(93 ≤ j ∧ j+76 ≤ i)) : i ≤ 224 ∧ j ≤ 143 := by
  by_cases hl : 93 ≤ j
  · have hh : j ≤ 143 := signed_gate (d:=76) (g:=900) hn.gate hn.indices.2.1
      hn.indices.2.2.2.2.1 hk (by decide) (by decide) (by decide)
      (fun h => hx ⟨hl,h.1⟩)
    omega
  have hh := upper_index hk hn
  have hu := Nat.mul_le_mul (show j+1 ≤ 93 by omega) (show j+1 ≤ 93 by omega)
  unfold ask at hh
  by_cases hb : i ≤ 224
  · omega
  have hm := Nat.mul_le_mul (show 133 ≤ i-j by omega) (show 133 ≤ i-j by omega)
  omega

structure Mark where
  l : ℕ
  q : ℕ
  n : ℕ
  f : ℕ

def bottom (a i : ℕ) := max a ((577-i)/10)

def Valid (a b w i : ℕ) (t : Mark) : Prop :=
  w < origin (a) ∧ 0 < t.q+t.n ∧
    Lift.Valid (origin (a)-w) (origin (a)+t.l) t.q t.n ∧
    t.f ≤ Aligned.score (t.q+t.n) (i+b)

def Meets (_a i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ ask i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (a b w _h i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid a b w i t) ∧
  ∀ u : Fin 78, let j := 66 + u.val
                (j < 93 ∨ i < j+76) → 0 < ask i j → ∃ t ∈ xs, Meets a i j t

instance (a b w i : ℕ) (t : Mark) : Decidable (Valid a b w i t) := by unfold Valid;infer_instance
instance (a i j : ℕ) (t : Mark) : Decidable (Meets a i j t) := by unfold Meets;infer_instance
instance (a b w h i : ℕ) (xs : List Mark) : Decidable (Tested a b w h i xs) := by
  unfold Tested
  infer_instance

def Rows (a b w h lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested a b w h i xs

theorem add_rows {x : ℕ} (hl : Rows a b w h lo x) (hr : Rows a b w h (x+1) hi) :
    Rows a b w h lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested a b w h (lo+u.val) (f (lo+u.val))) :
    Rows a b w h lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩



theorem accept {next : Bool} (hp : p.σ=5) (hs : a ≤ s)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hj : 66 ≤ j) (hk : k < 27) (ht : Rows a b w 0 101 224)
    (hn : Necessary p next s i j k m L β ξ e y v) : 93 ≤ j ∧ j+76 ≤ i := by
  by_contra hx
  obtain ⟨hu,hj'⟩ := rectangle hj hk hn hx
  obtain ⟨xs,hr,ht'⟩ := ht i hn.indices.2.1 hu
  have ht'' := ht' ⟨j-66,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  have hh := upper_index hk hn
  obtain ⟨t,htm,hl,hq⟩ := ht'' (by omega) (by omega)
  obtain ⟨hw,hz,hmass,he⟩ := hr t htm
  have hM := (Lift.mass hp hw hm hmass).trans (north hp hs hl hm')
  exact fine hb hM hz le_rfl (hq.trans
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ he))) hh (fromCell hn)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
end
end

/- V14NewAtlasDense -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Calc
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s j w z A B i l : ℕ} {m : ℝ}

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

variable {t b h k : ℕ} {β L ξ c y v : ℝ} {next : Bool}

def odds (z l t : ℕ) := z * ar (Sharp.tilt l t) / 1000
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
def ratio (z l t : ℕ) := adjusted (l-57) (share z (l-10) t) t
def piece (z l t : ℕ) :=
  let r := ratio z l t
  3989*ar ((t+1)^2)*r*r/(1000000*unit^2)
def score (z l : ℕ) := block (fun u => piece z l (80+u)) (count l)
def radius (z i b h : ℕ) := (narrowSpan i h)^2*score z (i+b)/(40000*unit)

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
    (Sharp.tilt_bound (l:=i+b-10) (t:=t)) (positive hz).le)
  have hx := lower_div (z*ar (Sharp.tilt (i+b-10) t)) 1000
  rw [Nat.cast_mul] at hx
  push_cast at hx
  rw [trial,val,val,←mul_div_assoc,div_le_div_iff_of_pos_right unit_pos,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact hx

theorem single (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) (ht : 0 < t) :
    val (piece z (i+b) t) ≤
      rateRect (trial z) (baseP i β+0.05) (pressGap i β) t / 100 := by
  have hg : ((i+b-57:ℕ):ℝ)/40 ≤ pressGap i β := by
    rw [Nat.cast_sub (by omega)]
    unfold pressGap baseP node
    push_cast
    linarith only [hw]
  have hs := share_lower (matched (t:=t) hi hw hz)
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

private theorem p94_69_sum_le (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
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
    val (score z (i+b)) ≤ debitRows (trial z) β i (count (i+b)) := by
  apply p94_69_sum_le (count (i+b)) (fun u => piece z (i+b) (80+u))
    (fun t => rateRect (trial z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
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

theorem reject (hw : β=(b:ℝ)/40) (hm : trial z ≤ floorProb p s j m) (hz : 0 < z)
    (hu : j ≤ 119) (hk : k < radius z i b j)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hg := (radius_le (z:=z) (b:=b) hi le_rfl hu).trans
    (mul_le_mul_of_nonneg_left (price hi hw hz) (sq_nonneg _))
  have hx := (hn.pressure _ 1 _ hm (positive hz) (usable hi hw) (by norm_num)).1
  have hs : (k:ℝ)+1 ≤ radius z i b j := by exact_mod_cast (show k+1 ≤ radius z i b j from hk)
  unfold floorV at hg hx
  linarith only [hg,hx,hs]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
end
end

/- V14NewAtlasWindow -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}

def ask (a i j : ℕ) : ℕ :=
  if i < j+82 ∨ spanGap i j < 1020 then 22 else
  if i < j+89 then 20 else
  if spanGap i j < 1040 then 19 else
  if i < j+96 ∨ 42 ≤ a then 18 else
  if spanGap i j < 1060 ∨ 36 ≤ a then 17 else 16

structure Mark where
  l : ℕ
  q : ℕ
  n : ℕ
  f : ℕ

def bottom (a i : ℕ) := max a ((577-i)/10)

def Valid (a b w i : ℕ) (t : Mark) : Prop :=
  w < origin (bottom a i) ∧ 0 < t.q+t.n ∧
    Lift.Valid (origin (bottom a i)-w) (origin (bottom a i)+t.l) t.q t.n ∧
    t.f ≤ Aligned.score (t.q+t.n) (i+b)

def Meets (a i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ ask a i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (a b w h i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid a b w i t) ∧
  ∀ u : Fin 24, let j := i-(76+u.val)
                h ≤ j → j ≤ 153 →
                2000*ask a i j+5*(i-j+1)^2 ≤ 4*j^2 ∨ ∃ t ∈ xs, Meets a i j t

instance (a b w i : ℕ) (t : Mark) : Decidable (Valid a b w i t) := by unfold Valid;infer_instance
instance (a i j : ℕ) (t : Mark) : Decidable (Meets a i j t) := by unfold Meets;infer_instance
instance (a b w h i : ℕ) (xs : List Mark) : Decidable (Tested a b w h i xs) := by
  unfold Tested
  infer_instance

def Rows (a b w h lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested a b w h i xs

theorem add_rows {x : ℕ} (hl : Rows a b w h lo x) (hr : Rows a b w h (x+1) hi) :
    Rows a b w h lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested a b w h (lo+u.val) (f (lo+u.val))) :
    Rows a b w h lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

theorem demand (hp : p.σ=5) (hs : a ≤ s) (hg : 2838 ≤ 50*s+5*i)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hl : j+76 ≤ i) (hd : i < j+100) (hj : h ≤ j) (hu : j ≤ 153)
    (ht : ∃ xs, Tested a b w h i xs) (hn : Pressure p s i j k m β) :
    ask a i j ≤ k := by
  by_contra! hk
  obtain ⟨xs,hr,he⟩ := ht
  have hz := he ⟨i-j-76,by omega⟩
  simp only [Fin.val_mk,show i-(76+(i-j-76))=j by omega] at hz
  rcases hz hj hu with ht|⟨t,ht,hh,hq⟩
  · have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
        5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hn.gate.2.2
    rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at hh
    have he' := Nat.cast_le (α:=ℤ) |>.mpr ht
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
        Nat.cast_sub (by omega : j ≤ i)] at he'
    push_cast at he'
    have hkc : (k:ℤ)+1 ≤ ask a i j := by omega
    linarith only [hh,he',hkc]
  obtain ⟨hw,hz,hmass,he'⟩ := hr t ht
  have hM := (Lift.mass hp hw hm hmass).trans
    (north hp (show bottom a i ≤ s by unfold bottom;omega) hh hm')
  exact fine hb hM hz le_rfl (hq.trans
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ he'))) hk hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasRoute0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private def p94_71_route32_5_218_xs (i : ℕ) : List Mark :=
  (if i < 221 then (if i < 219 then [⟨119,37,2,12456413371496⟩] else (if i < 220 then [⟨120,37,2,11985640642210⟩] else [⟨121,38,1,11530798123576⟩])) else (if i < 222 then [⟨122,38,1,11091579625758⟩] else (if i < 223 then [⟨123,38,2,11170998673589⟩] else [⟨124,38,2,10742614711483⟩])))

private theorem p94_71_route32_5_218 : Rows 32 5 76 119 218 223 :=
  table_rows p94_71_route32_5_218_xs (by decide +kernel)

private def p94_71_route32_5_224_xs (i : ℕ) : List Mark :=
  (if i < 227 then (if i < 225 then [⟨125,38,2,10328920899096⟩] else (if i < 226 then [⟨126,39,1,9929769077272⟩] else [⟨127,39,2,9992428461212⟩])) else (if i < 228 then [⟨128,39,2,9603722901260⟩] else (if i < 229 then [⟨129,39,2,9228543047935⟩] else [⟨130,39,2,8866824751533⟩])))

private theorem p94_71_route32_5_224 : Rows 32 5 76 119 224 229 :=
  table_rows p94_71_route32_5_224_xs (by decide +kernel)

private def p94_71_route32_5_230_xs (i : ℕ) : List Mark :=
  (if i < 233 then (if i < 231 then [⟨131,39,2,8517778140936⟩,⟨133,40,2,8915536186882⟩] else (if i < 232 then [⟨132,39,2,8181387073605⟩,⟨135,40,2,8563820850329⟩,⟨141,41,2,8960666895405⟩] else [⟨133,40,2,8224516733215⟩,⟨140,41,2,8606031475094⟩])) else (if i < 234 then [⟨134,40,2,7897634832056⟩] else (if i < 235 then [⟨135,40,2,7582372004800⟩] else [⟨136,40,2,7278762565145⟩])))

private theorem p94_71_route32_5_230 : Rows 32 5 76 119 230 235 :=
  table_rows p94_71_route32_5_230_xs (by decide +kernel)

private def p94_71_route32_5_236_xs (i : ℕ) : List Mark :=
  (if i < 239 then (if i < 237 then [⟨137,41,1,6986057891913⟩,⟨140,41,2,7311405731434⟩] else (if i < 238 then [⟨138,41,2,7016800196206⟩] else [⟨139,40,2,6432684778589⟩,⟨143,41,2,6732833809011⟩])) else (if i < 240 then [⟨140,41,2,6459548249773⟩] else (if i < 241 then [⟨141,41,2,6196231758621⟩] else [⟨142,41,2,5942908845750⟩])))

private theorem p94_71_route32_5_236 : Rows 32 5 76 119 236 241 :=
  table_rows p94_71_route32_5_236_xs (by decide +kernel)

private def p94_71_route32_5_242_xs (i : ℕ) : List Mark :=
  (if i < 245 then (if i < 243 then [⟨143,41,2,5698895281087⟩] else (if i < 244 then [] else [])) else (if i < 246 then [] else (if i < 247 then [] else [])))

private theorem p94_71_route32_5_242 : Rows 32 5 76 119 242 247 :=
  table_rows p94_71_route32_5_242_xs (by decide +kernel)

private def p94_71_route32_5_248_xs (i : ℕ) : List Mark :=
  (if i < 250 then (if i < 249 then [] else []) else (if i < 251 then [] else (if i < 252 then [] else [])))

private theorem p94_71_route32_5_248 : Rows 32 5 76 119 248 252 :=
  table_rows p94_71_route32_5_248_xs (by decide +kernel)

theorem route32_5 : Rows 32 5 76 119 218 252 :=
  (add_rows (add_rows p94_71_route32_5_218 (add_rows p94_71_route32_5_224 p94_71_route32_5_230)) (add_rows p94_71_route32_5_236 (add_rows p94_71_route32_5_242 p94_71_route32_5_248)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private def p94_72_route36_5_195_xs (i : ℕ) : List Mark :=
  (if i < 198 then (if i < 196 then [⟨119,39,1,30228576063839⟩] else (if i < 197 then [⟨119,39,1,29198338524688⟩] else [⟨119,39,1,28196043605819⟩])) else (if i < 199 then [⟨119,38,2,27225514628155⟩] else (if i < 200 then [⟨119,38,2,26282086645962⟩] else [⟨119,38,2,25368713672212⟩])))

private theorem p94_72_route36_5_195 : Rows 36 5 76 119 195 200 :=
  table_rows p94_72_route36_5_195_xs (by decide +kernel)

private def p94_72_route36_5_201_xs (i : ℕ) : List Mark :=
  (if i < 204 then (if i < 202 then [⟨119,38,2,24481526588493⟩] else (if i < 203 then [⟨119,38,2,23622637714990⟩] else [⟨119,38,2,22788991362674⟩])) else (if i < 205 then [⟨119,38,2,21982085013983⟩] else (if i < 206 then [⟨119,38,2,21199452239706⟩] else [⟨119,38,2,20441975688918⟩])))

private theorem p94_72_route36_5_201 : Rows 36 5 76 119 201 206 :=
  table_rows p94_72_route36_5_201_xs (by decide +kernel)

private def p94_72_route36_5_207_xs (i : ℕ) : List Mark :=
  (if i < 210 then (if i < 208 then [⟨119,38,2,19707767895986⟩] else (if i < 209 then [⟨119,38,1,18152823009381⟩] else [⟨119,38,1,17494327234877⟩])) else (if i < 211 then [⟨119,38,1,16857305914889⟩] else (if i < 212 then [⟨119,38,1,16240614075704⟩] else [⟨119,38,1,15644196163437⟩])))

private theorem p94_72_route36_5_207 : Rows 36 5 76 119 207 212 :=
  table_rows p94_72_route36_5_207_xs (by decide +kernel)

private def p94_72_route36_5_213_xs (i : ℕ) : List Mark :=
  (if i < 216 then (if i < 214 then [⟨119,38,1,15067140304694⟩] else (if i < 215 then [⟨119,38,1,14509129880547⟩] else [⟨119,38,1,13969518069410⟩])) else (if i < 217 then [⟨119,38,1,13447889038635⟩] else (if i < 218 then [⟨119,38,1,12943705975647⟩] else [⟨119,38,1,12456413371496⟩])))

private theorem p94_72_route36_5_213 : Rows 36 5 76 119 213 218 :=
  table_rows p94_72_route36_5_213_xs (by decide +kernel)

private def p94_72_route36_5_219_xs (i : ℕ) : List Mark :=
  (if i < 222 then (if i < 220 then [⟨120,38,2,12549911701668⟩] else (if i < 221 then [⟨121,38,2,12074192641011⟩] else [⟨122,38,2,11614799572311⟩])) else (if i < 223 then [⟨123,38,2,11170998673589⟩] else (if i < 224 then [⟨124,39,1,10742614711483⟩] else [⟨125,39,2,10812824872560⟩])))

private theorem p94_72_route36_5_219 : Rows 36 5 76 119 219 224 :=
  table_rows p94_72_route36_5_219_xs (by decide +kernel)

private def p94_72_route36_5_225_xs (i : ℕ) : List Mark :=
  (if i < 228 then (if i < 226 then [⟨126,39,2,10395441112825⟩] else (if i < 227 then [⟨127,39,2,9992428461212⟩] else [⟨128,40,1,9603722901260⟩])) else (if i < 229 then [⟨129,40,2,9658631361093⟩] else (if i < 230 then [⟨130,40,2,9280480108220⟩] else [⟨131,40,2,8915536186882⟩])))

private theorem p94_72_route36_5_225 : Rows 36 5 76 119 225 230 :=
  table_rows p94_72_route36_5_225_xs (by decide +kernel)

private def p94_72_route36_5_231_xs (i : ℕ) : List Mark :=
  (if i < 234 then (if i < 232 then [⟨132,40,2,8563820850329⟩,⟨141,42,2,9372451436768⟩] else (if i < 233 then [⟨133,41,2,8606031475094⟩] else [⟨134,41,2,8264351805176⟩])) else (if i < 235 then [⟨135,41,2,7934802181180⟩] else (if i < 236 then [⟨136,41,2,7617414214775⟩] else [⟨137,42,1,7311405731434⟩])))

private theorem p94_72_route36_5_231 : Rows 36 5 76 119 231 236 :=
  table_rows p94_72_route36_5_231_xs (by decide +kernel)

private def p94_72_route36_5_237_xs (i : ℕ) : List Mark :=
  (if i < 240 then (if i < 238 then [⟨138,42,2,7341260755940⟩] else (if i < 239 then [⟨139,42,2,7044474283767⟩] else [⟨140,42,2,6758832897215⟩])) else (if i < 241 then [⟨141,42,2,6483594342006⟩] else (if i < 242 then [⟨142,43,2,6505279180645⟩] else [⟨143,43,2,6238710632054⟩])))

private theorem p94_72_route36_5_237 : Rows 36 5 76 119 237 242 :=
  table_rows p94_72_route36_5_237_xs (by decide +kernel)

private def p94_72_route36_5_243_xs (i : ℕ) : List Mark :=
  (if i < 246 then (if i < 244 then [⟨144,43,2,5982318096465⟩] else (if i < 245 then [] else [])) else (if i < 247 then [] else (if i < 248 then [] else [])))

private theorem p94_72_route36_5_243 : Rows 36 5 76 119 243 248 :=
  table_rows p94_72_route36_5_243_xs (by decide +kernel)

private def p94_72_route36_5_249_xs (i : ℕ) : List Mark :=
  (if i < 251 then (if i < 250 then [] else []) else (if i < 252 then [] else []))

private theorem p94_72_route36_5_249 : Rows 36 5 76 119 249 252 :=
  table_rows p94_72_route36_5_249_xs (by decide +kernel)

theorem route36_5 : Rows 36 5 76 119 195 252 :=
  (add_rows (add_rows (add_rows p94_72_route36_5_195 p94_72_route36_5_201) (add_rows p94_72_route36_5_207 (add_rows p94_72_route36_5_213 p94_72_route36_5_219))) (add_rows (add_rows p94_72_route36_5_225 p94_72_route36_5_231) (add_rows p94_72_route36_5_237 (add_rows p94_72_route36_5_243 p94_72_route36_5_249))))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute2 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private def p94_73_route32_7_218_xs (i : ℕ) : List Mark :=
  (if i < 221 then (if i < 219 then [⟨119,42,2,14454311395490⟩] else (if i < 220 then [⟨120,43,2,14533580969356⟩] else [⟨121,43,2,13981755915440⟩])) else (if i < 222 then [⟨122,43,2,13448952922198⟩] else (if i < 223 then [⟨123,43,2,12934203798982⟩] else [⟨124,43,3,12995848412734⟩])))

private theorem p94_73_route32_7_218 : Rows 32 7 108 119 218 223 :=
  table_rows p94_73_route32_7_218_xs (by decide +kernel)

private def p94_73_route32_7_224_xs (i : ℕ) : List Mark :=
  (if i < 227 then (if i < 225 then [⟨125,44,2,12495138508910⟩] else (if i < 226 then [⟨126,44,2,12012069381240⟩] else [⟨127,44,2,11545613618662⟩])) else (if i < 228 then [⟨128,44,3,11592570679639⟩] else (if i < 229 then [⟨129,44,2,10661527455192⟩] else [⟨130,44,2,10242912361860⟩])))

private theorem p94_73_route32_7_224 : Rows 32 7 108 119 224 229 :=
  table_rows p94_73_route32_7_224_xs (by decide +kernel)

private def p94_73_route32_7_230_xs (i : ℕ) : List Mark :=
  (if i < 233 then (if i < 231 then [⟨131,44,3,10281110996834⟩] else (if i < 232 then [⟨132,45,2,9874863576518⟩] else [⟨133,45,2,9482928965661⟩])) else (if i < 234 then [⟨134,45,2,9105365772397⟩] else (if i < 235 then [⟨135,45,3,9133080270804⟩] else [⟨136,45,3,8767159660772⟩])))

private theorem p94_73_route32_7_230 : Rows 32 7 108 119 230 235 :=
  table_rows p94_73_route32_7_230_xs (by decide +kernel)

private def p94_73_route32_7_236_xs (i : ℕ) : List Mark :=
  (if i < 239 then (if i < 237 then [⟨137,46,2,8414345495749⟩] else (if i < 238 then [⟨138,46,2,8074693364991⟩] else [⟨139,46,2,7747324053038⟩])) else (if i < 240 then [⟨140,46,2,7432283068633⟩] else (if i < 241 then [⟨141,46,2,7128727979061⟩] else [⟨142,46,3,7143576516357⟩])))

private theorem p94_73_route32_7_236 : Rows 32 7 108 119 236 241 :=
  table_rows p94_73_route32_7_236_xs (by decide +kernel)

private def p94_73_route32_7_242_xs (i : ℕ) : List Mark :=
  (if i < 245 then (if i < 243 then [⟨143,46,3,6850018727323⟩] else (if i < 244 then [] else [])) else (if i < 246 then [] else (if i < 247 then [] else [])))

private theorem p94_73_route32_7_242 : Rows 32 7 108 119 242 247 :=
  table_rows p94_73_route32_7_242_xs (by decide +kernel)

private def p94_73_route32_7_248_xs (i : ℕ) : List Mark :=
  (if i < 250 then (if i < 249 then [] else []) else (if i < 251 then [] else (if i < 252 then [] else [])))

private theorem p94_73_route32_7_248 : Rows 32 7 108 119 248 252 :=
  table_rows p94_73_route32_7_248_xs (by decide +kernel)

theorem route32_7 : Rows 32 7 108 119 218 252 :=
  (add_rows (add_rows p94_73_route32_7_218 (add_rows p94_73_route32_7_224 p94_73_route32_7_230)) (add_rows p94_73_route32_7_236 (add_rows p94_73_route32_7_242 p94_73_route32_7_248)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute3 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private def p94_74_route36_7_195_xs (i : ℕ) : List Mark :=
  (if i < 198 then (if i < 196 then [⟨119,44,2,36545646864122⟩] else (if i < 197 then [⟨119,44,2,35301557318820⟩] else [⟨119,44,2,34092153025907⟩])) else (if i < 199 then [⟨119,44,2,32919974455218⟩] else (if i < 200 then [⟨119,44,2,31781309126293⟩] else [⟨119,44,2,30677856881970⟩])))

private theorem p94_74_route36_7_195 : Rows 36 7 108 119 195 200 :=
  table_rows p94_74_route36_7_195_xs (by decide +kernel)

private def p94_74_route36_7_201_xs (i : ℕ) : List Mark :=
  (if i < 204 then (if i < 202 then [⟨119,44,2,29606707964911⟩] else (if i < 203 then [⟨119,44,2,28568912624894⟩] else [⟨119,44,2,27562171569162⟩])) else (if i < 205 then [⟨119,44,2,26586955510895⟩] else (if i < 206 then [⟨119,44,2,25641507621027⟩] else [⟨119,44,2,24725913144979⟩])))

private theorem p94_74_route36_7_201 : Rows 36 7 108 119 201 206 :=
  table_rows p94_74_route36_7_201_xs (by decide +kernel)

private def p94_74_route36_7_207_xs (i : ℕ) : List Mark :=
  (if i < 210 then (if i < 208 then [⟨119,44,2,23838779405498⟩] else (if i < 209 then [⟨119,43,2,22011853758146⟩] else [⟨119,43,2,21213763959713⟩])) else (if i < 211 then [⟨119,43,2,20441365917361⟩] else (if i < 212 then [⟨119,43,2,19693847360620⟩] else [⟨119,43,2,18970552115743⟩])))

private theorem p94_74_route36_7_207 : Rows 36 7 108 119 207 212 :=
  table_rows p94_74_route36_7_207_xs (by decide +kernel)

private def p94_74_route36_7_213_xs (i : ℕ) : List Mark :=
  (if i < 216 then (if i < 214 then [⟨119,43,2,18270916973348⟩] else (if i < 215 then [⟨119,43,2,17594162860943⟩] else [⟨119,43,2,16939866266287⟩])) else (if i < 217 then [⟨119,43,2,16307127769742⟩] else (if i < 218 then [⟨119,43,2,15695669679802⟩] else [⟨119,43,2,15104559034457⟩])))

private theorem p94_74_route36_7_213 : Rows 36 7 108 119 213 218 :=
  table_rows p94_74_route36_7_213_xs (by decide +kernel)

private def p94_74_route36_7_219_xs (i : ℕ) : List Mark :=
  (if i < 222 then (if i < 220 then [⟨120,43,2,14533580969356⟩] else (if i < 221 then [⟨121,43,2,13981755915440⟩] else [⟨122,44,2,14051276371115⟩])) else (if i < 223 then [⟨123,44,2,13514208460548⟩] else (if i < 224 then [⟨124,44,2,12995848412734⟩] else [⟨125,44,2,12495138508910⟩])))

private theorem p94_74_route36_7_219 : Rows 36 7 108 119 219 224 :=
  table_rows p94_74_route36_7_219_xs (by decide +kernel)

private def p94_74_route36_7_225_xs (i : ℕ) : List Mark :=
  (if i < 228 then (if i < 226 then [⟨126,44,3,12548534980122⟩] else (if i < 227 then [⟨127,45,2,12061903497973⟩] else [⟨128,45,2,11592570679639⟩])) else (if i < 229 then [⟨129,45,2,11139476426879⟩] else (if i < 230 then [⟨130,45,3,11179480777048⟩] else [⟨131,46,2,10739730621190⟩])))

private theorem p94_74_route36_7_225 : Rows 36 7 108 119 225 230 :=
  table_rows p94_74_route36_7_225_xs (by decide +kernel)

private def p94_74_route36_7_231_xs (i : ℕ) : List Mark :=
  (if i < 234 then (if i < 232 then [⟨132,46,2,10315907450439⟩] else (if i < 233 then [⟨133,46,2,9906993314654⟩] else [⟨134,46,3,9935960054064⟩])) else (if i < 235 then [⟨135,46,3,9539613728587⟩] else (if i < 236 then [⟨136,47,2,9157888835938⟩] else [⟨137,47,2,8789807945469⟩])))

private theorem p94_74_route36_7_231 : Rows 36 7 108 119 231 236 :=
  table_rows p94_74_route36_7_231_xs (by decide +kernel)

private def p94_74_route36_7_237_xs (i : ℕ) : List Mark :=
  (if i < 240 then (if i < 238 then [⟨138,47,2,8435435098560⟩] else (if i < 239 then [⟨139,47,3,8453457764011⟩] else [⟨140,48,2,8110531785361⟩])) else (if i < 241 then [⟨141,48,2,7780065011368⟩] else (if i < 242 then [⟨142,48,2,7462113892331⟩] else [⟨143,48,3,7473240510222⟩])))

private theorem p94_74_route36_7_237 : Rows 36 7 108 119 237 242 :=
  table_rows p94_74_route36_7_237_xs (by decide +kernel)

private def p94_74_route36_7_243_xs (i : ℕ) : List Mark :=
  (if i < 246 then (if i < 244 then [⟨144,49,2,7165955995505⟩] else (if i < 245 then [] else [])) else (if i < 247 then [] else (if i < 248 then [] else [])))

private theorem p94_74_route36_7_243 : Rows 36 7 108 119 243 248 :=
  table_rows p94_74_route36_7_243_xs (by decide +kernel)

private def p94_74_route36_7_249_xs (i : ℕ) : List Mark :=
  (if i < 251 then (if i < 250 then [] else []) else (if i < 252 then [] else []))

private theorem p94_74_route36_7_249 : Rows 36 7 108 119 249 252 :=
  table_rows p94_74_route36_7_249_xs (by decide +kernel)

theorem route36_7 : Rows 36 7 108 119 195 252 :=
  (add_rows (add_rows (add_rows p94_74_route36_7_195 p94_74_route36_7_201) (add_rows p94_74_route36_7_207 (add_rows p94_74_route36_7_213 p94_74_route36_7_219))) (add_rows (add_rows p94_74_route36_7_225 p94_74_route36_7_231) (add_rows p94_74_route36_7_237 (add_rows p94_74_route36_7_243 p94_74_route36_7_249))))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute4 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private def p94_75_route32_10_218_xs (i : ℕ) : List Mark :=
  (if i < 221 then (if i < 219 then [⟨119,48,3,17405810157945⟩] else (if i < 220 then [⟨120,49,2,16745596976439⟩] else [⟨121,49,2,16108145275988⟩])) else (if i < 222 then [⟨122,49,3,16157922234440⟩] else (if i < 223 then [⟨123,49,3,15538817823031⟩] else [⟨124,49,3,14940701439799⟩])))

private theorem p94_75_route32_10_218 : Rows 32 10 146 119 218 223 :=
  table_rows p94_75_route32_10_218_xs (by decide +kernel)

private def p94_75_route32_10_224_xs (i : ℕ) : List Mark :=
  (if i < 227 then (if i < 225 then [⟨125,50,2,14363607667199⟩] else (if i < 226 then [⟨126,50,2,13806261347737⟩] else [⟨127,50,3,13839410677059⟩])) else (if i < 228 then [⟨128,50,3,13298947682152⟩] else (if i < 229 then [⟨129,50,3,12777871366367⟩] else [⟨130,50,3,12274909661546⟩])))

private theorem p94_75_route32_10_224 : Rows 32 10 146 119 224 229 :=
  table_rows p94_75_route32_10_224_xs (by decide +kernel)

private def p94_75_route32_10_230_xs (i : ℕ) : List Mark :=
  (if i < 233 then (if i < 231 then [⟨131,50,3,11790172778782⟩] else (if i < 232 then [⟨132,50,3,11322459566696⟩] else [⟨133,51,2,10871861932277⟩])) else (if i < 234 then [⟨134,51,3,10887858926320⟩] else (if i < 235 then [⟨135,51,3,10451844643422⟩] else [⟨136,51,3,10031406918311⟩])))

private theorem p94_75_route32_10_230 : Rows 32 10 146 119 230 235 :=
  table_rows p94_75_route32_10_230_xs (by decide +kernel)

private def p94_75_route32_10_236_xs (i : ℕ) : List Mark :=
  (if i < 239 then (if i < 237 then [⟨137,52,2,9626620097576⟩] else (if i < 238 then [⟨138,52,3,9635000272790⟩] else [⟨139,51,3,8860896553566⟩])) else (if i < 240 then [⟨140,51,3,8499037521286⟩] else (if i < 241 then [⟨141,52,3,8504111585939⟩] else [⟨142,52,3,8154689725772⟩])))

private theorem p94_75_route32_10_236 : Rows 32 10 146 119 236 241 :=
  table_rows p94_75_route32_10_236_xs (by decide +kernel)

private def p94_75_route32_10_242_xs (i : ℕ) : List Mark :=
  (if i < 245 then (if i < 243 then [⟨143,52,3,7818622051136⟩] else (if i < 244 then [] else [])) else (if i < 246 then [] else (if i < 247 then [] else [])))

private theorem p94_75_route32_10_242 : Rows 32 10 146 119 242 247 :=
  table_rows p94_75_route32_10_242_xs (by decide +kernel)

private def p94_75_route32_10_248_xs (i : ℕ) : List Mark :=
  (if i < 250 then (if i < 249 then [] else []) else (if i < 251 then [] else (if i < 252 then [] else [])))

private theorem p94_75_route32_10_248 : Rows 32 10 146 119 248 252 :=
  table_rows p94_75_route32_10_248_xs (by decide +kernel)

theorem route32_10 : Rows 32 10 146 119 218 252 :=
  (add_rows (add_rows p94_75_route32_10_218 (add_rows p94_75_route32_10_224 p94_75_route32_10_230)) (add_rows p94_75_route32_10_236 (add_rows p94_75_route32_10_242 p94_75_route32_10_248)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute5 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private def p94_76_route36_10_195_xs (i : ℕ) : List Mark :=
  (if i < 198 then (if i < 196 then [⟨119,50,3,43815482137036⟩] else (if i < 197 then [⟨119,50,3,42324684759782⟩] else [⟨119,50,3,40878109526872⟩])) else (if i < 199 then [⟨119,50,2,37924261029314⟩] else (if i < 200 then [⟨119,50,2,36611856579749⟩] else [⟨119,50,2,35338188786204⟩])))

private theorem p94_76_route36_10_195 : Rows 36 10 146 119 195 200 :=
  table_rows p94_76_route36_10_195_xs (by decide +kernel)

private def p94_76_route36_10_201_xs (i : ℕ) : List Mark :=
  (if i < 204 then (if i < 202 then [⟨119,50,2,34103264770684⟩] else (if i < 203 then [⟨119,50,2,32905529310176⟩] else [⟨119,50,2,31744569969700⟩])) else (if i < 205 then [⟨119,50,2,30619228249037⟩] else (if i < 206 then [⟨119,50,2,29528745059080⟩] else [⟨119,50,2,28472302083847⟩])))

private theorem p94_76_route36_10_201 : Rows 36 10 146 119 201 206 :=
  table_rows p94_76_route36_10_201_xs (by decide +kernel)

private def p94_76_route36_10_207_xs (i : ℕ) : List Mark :=
  (if i < 210 then (if i < 208 then [⟨119,50,2,27448909871377⟩] else (if i < 209 then [⟨119,49,3,26457984638705⟩] else [⟨119,49,3,25498351037783⟩])) else (if i < 211 then [⟨119,49,3,24569626847354⟩] else (if i < 212 then [⟨119,49,3,23670535650489⟩] else [⟨119,49,3,22800819967958⟩])))

private theorem p94_76_route36_10_207 : Rows 36 10 146 119 207 212 :=
  table_rows p94_76_route36_10_207_xs (by decide +kernel)

private def p94_76_route36_10_213_xs (i : ℕ) : List Mark :=
  (if i < 216 then (if i < 214 then [⟨119,49,3,21959124285485⟩] else (if i < 215 then [⟨119,49,3,21145302331731⟩] else [⟨119,49,3,20357979059786⟩])) else (if i < 217 then [⟨119,49,3,19597065434887⟩] else (if i < 218 then [⟨119,49,3,18861171519077⟩] else [⟨119,49,3,18150266514481⟩])))

private theorem p94_76_route36_10_213 : Rows 36 10 146 119 213 218 :=
  table_rows p94_76_route36_10_213_xs (by decide +kernel)

private def p94_76_route36_10_219_xs (i : ℕ) : List Mark :=
  (if i < 222 then (if i < 220 then [⟨120,49,3,17462985523544⟩] else (if i < 221 then [⟨121,49,3,16799319873834⟩] else [⟨122,50,2,16157922234440⟩])) else (if i < 223 then [⟨123,50,2,15538817823031⟩] else (if i < 224 then [⟨124,50,3,15580298803146⟩] else [⟨125,50,3,14979484408154⟩])))

private theorem p94_76_route36_10_219 : Rows 36 10 146 119 219 224 :=
  table_rows p94_76_route36_10_219_xs (by decide +kernel)

private def p94_76_route36_10_225_xs (i : ℕ) : List Mark :=
  (if i < 228 then (if i < 226 then [⟨126,51,2,14399147522303⟩] else (if i < 227 then [⟨127,51,2,13839410677059⟩] else [⟨128,51,3,13867976058633⟩])) else (if i < 229 then [⟨129,51,3,13325441958468⟩] else (if i < 230 then [⟨130,51,3,12801739480101⟩] else [⟨131,52,2,12296958099334⟩])))

private theorem p94_76_route36_10_225 : Rows 36 10 146 119 225 230 :=
  table_rows p94_76_route36_10_225_xs (by decide +kernel)

private def p94_76_route36_10_231_xs (i : ℕ) : List Mark :=
  (if i < 234 then (if i < 232 then [⟨132,52,3,12314997201801⟩] else (if i < 233 then [⟨133,52,3,11826357888496⟩] else [⟨134,52,3,11354961809431⟩])) else (if i < 235 then [⟨135,53,2,10900909452189⟩] else (if i < 236 then [⟨136,53,3,10910466740866⟩] else [⟨137,53,3,10471476274718⟩])))

private theorem p94_76_route36_10_231 : Rows 36 10 146 119 231 236 :=
  table_rows p94_76_route36_10_231_xs (by decide +kernel)

private def p94_76_route36_10_237_xs (i : ℕ) : List Mark :=
  (if i < 240 then (if i < 238 then [⟨138,53,3,10048246778173⟩] else (if i < 239 then [⟨139,53,3,9640851857811⟩] else [⟨140,54,2,9248229016454⟩])) else (if i < 241 then [⟨141,54,3,9250283543105⟩] else (if i < 242 then [⟨142,54,3,8871249167450⟩] else [⟨143,54,3,8506643093079⟩])))

private theorem p94_76_route36_10_237 : Rows 36 10 146 119 237 242 :=
  table_rows p94_76_route36_10_237_xs (by decide +kernel)

private def p94_76_route36_10_243_xs (i : ℕ) : List Mark :=
  (if i < 246 then (if i < 244 then [⟨144,55,2,8155467360676⟩] else (if i < 245 then [] else [])) else (if i < 247 then [] else (if i < 248 then [] else [])))

private theorem p94_76_route36_10_243 : Rows 36 10 146 119 243 248 :=
  table_rows p94_76_route36_10_243_xs (by decide +kernel)

private def p94_76_route36_10_249_xs (i : ℕ) : List Mark :=
  (if i < 251 then (if i < 250 then [] else []) else (if i < 252 then [] else []))

private theorem p94_76_route36_10_249 : Rows 36 10 146 119 249 252 :=
  table_rows p94_76_route36_10_249_xs (by decide +kernel)

theorem route36_10 : Rows 36 10 146 119 195 252 :=
  (add_rows (add_rows (add_rows p94_76_route36_10_195 p94_76_route36_10_201) (add_rows p94_76_route36_10_207 (add_rows p94_76_route36_10_213 p94_76_route36_10_219))) (add_rows (add_rows p94_76_route36_10_225 p94_76_route36_10_231) (add_rows p94_76_route36_10_237 (add_rows p94_76_route36_10_243 p94_76_route36_10_249))))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute6 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private def p94_77_route40_6_200_xs (i : ℕ) : List Mark :=
  (if i < 203 then (if i < 201 then [⟨124,41,1,26753619151526⟩] else (if i < 202 then [⟨124,41,1,25817947018279⟩] else [⟨124,41,1,24909810254105⟩])) else (if i < 204 then [⟨124,41,1,24030490329144⟩] else (if i < 205 then [⟨124,41,1,23177614535021⟩] else [⟨124,41,1,22351920386160⟩])))

private theorem p94_77_route40_6_200 : Rows 40 6 76 124 200 205 :=
  table_rows p94_77_route40_6_200_xs (by decide +kernel)

private def p94_77_route40_6_206_xs (i : ℕ) : List Mark :=
  (if i < 209 then (if i < 207 then [⟨124,41,1,21551556411350⟩] else (if i < 208 then [⟨124,41,1,20776902217427⟩] else [⟨124,41,1,20026463276541⟩])) else (if i < 210 then [⟨124,41,1,19300243084912⟩] else (if i < 211 then [⟨124,41,1,18597134682507⟩] else [⟨124,41,1,17916902339911⟩])))

private theorem p94_77_route40_6_206 : Rows 40 6 76 124 206 211 :=
  table_rows p94_77_route40_6_206_xs (by decide +kernel)

private def p94_77_route40_6_212_xs (i : ℕ) : List Mark :=
  (if i < 215 then (if i < 213 then [⟨124,41,1,17258685114939⟩] else (if i < 214 then [⟨124,41,1,16621998864233⟩] else [⟨124,41,1,16006238843774⟩])) else (if i < 216 then [⟨124,41,1,15410808610653⟩] else (if i < 217 then [⟨124,41,1,14835228934277⟩] else [⟨124,41,1,14278777694205⟩])))

private theorem p94_77_route40_6_212 : Rows 40 6 76 124 212 217 :=
  table_rows p94_77_route40_6_212_xs (by decide +kernel)

private def p94_77_route40_6_218_xs (i : ℕ) : List Mark :=
  (if i < 221 then (if i < 219 then [⟨124,41,1,13741126333211⟩] else (if i < 220 then [⟨124,41,1,13221522082768⟩] else [⟨124,41,1,12719698446343⟩])) else (if i < 222 then [⟨124,41,1,12234831677591⟩] else (if i < 223 then [⟨124,41,1,11766763909336⟩] else [⟨124,41,1,11314667838231⟩])))

private theorem p94_77_route40_6_218 : Rows 40 6 76 124 218 223 :=
  table_rows p94_77_route40_6_218_xs (by decide +kernel)

private def p94_77_route40_6_224_xs (i : ℕ) : List Mark :=
  (if i < 227 then (if i < 225 then [⟨125,41,2,11379327997536⟩] else (if i < 226 then [⟨126,41,2,10939205298718⟩] else [⟨127,41,2,10514655985961⟩])) else (if i < 228 then [⟨128,42,1,10104819456813⟩] else (if i < 229 then [⟨129,42,2,10154879315101⟩] else [⟨130,42,2,9756468659410⟩])))

private theorem p94_77_route40_6_224 : Rows 40 6 76 124 224 229 :=
  table_rows p94_77_route40_6_224_xs (by decide +kernel)

private def p94_77_route40_6_230_xs (i : ℕ) : List Mark :=
  (if i < 233 then (if i < 231 then [⟨131,42,2,9372451436768⟩] else (if i < 232 then [⟨132,43,1,9001936041922⟩] else [⟨133,43,2,9039888802459⟩])) else (if i < 234 then [⟨134,43,2,8680224326688⟩] else (if i < 235 then [⟨135,43,2,8333792347210⟩] else [⟨136,43,2,7999735084926⟩])))

private theorem p94_77_route40_6_230 : Rows 40 6 76 124 230 235 :=
  table_rows p94_77_route40_6_230_xs (by decide +kernel)

private def p94_77_route40_6_236_xs (i : ℕ) : List Mark :=
  (if i < 239 then (if i < 237 then [⟨137,44,2,8027714999871⟩] else (if i < 238 then [⟨138,44,2,7703892438515⟩] else [⟨139,44,2,7392191737934⟩])) else (if i < 240 then [⟨140,44,2,7091804055733⟩] else (if i < 241 then [⟨141,45,2,7111634946745⟩] else [⟨142,45,2,6820847719363⟩])))

private theorem p94_77_route40_6_236 : Rows 40 6 76 124 236 241 :=
  table_rows p94_77_route40_6_236_xs (by decide +kernel)

private def p94_77_route40_6_242_xs (i : ℕ) : List Mark :=
  (if i < 245 then (if i < 243 then [⟨143,45,2,6541126669785⟩] else (if i < 244 then [⟨144,45,2,6271723560183⟩] else [])) else (if i < 246 then [] else (if i < 247 then [] else [])))

private theorem p94_77_route40_6_242 : Rows 40 6 76 124 242 247 :=
  table_rows p94_77_route40_6_242_xs (by decide +kernel)

private def p94_77_route40_6_248_xs (i : ℕ) : List Mark :=
  (if i < 250 then (if i < 249 then [] else []) else (if i < 251 then [] else (if i < 252 then [] else [])))

private theorem p94_77_route40_6_248 : Rows 40 6 76 124 248 252 :=
  table_rows p94_77_route40_6_248_xs (by decide +kernel)

theorem route40_6 : Rows 40 6 76 124 200 252 :=
  (add_rows (add_rows (add_rows p94_77_route40_6_200 p94_77_route40_6_206) (add_rows p94_77_route40_6_212 p94_77_route40_6_218)) (add_rows (add_rows p94_77_route40_6_224 p94_77_route40_6_230) (add_rows p94_77_route40_6_236 (add_rows p94_77_route40_6_242 p94_77_route40_6_248))))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute7 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private def p94_78_route42_6_200_xs (i : ℕ) : List Mark :=
  (if i < 203 then (if i < 201 then [⟨124,42,1,27948344566558⟩] else (if i < 202 then [⟨124,42,1,26972566760065⟩] else [⟨124,42,1,26025445464544⟩])) else (if i < 204 then [⟨124,42,1,25108261267850⟩] else (if i < 205 then [⟨124,42,1,24218624877510⟩] else [⟨124,42,1,23357222083529⟩])))

private theorem p94_78_route42_6_200 : Rows 42 6 76 124 200 205 :=
  table_rows p94_78_route42_6_200_xs (by decide +kernel)

private def p94_78_route42_6_206_xs (i : ℕ) : List Mark :=
  (if i < 209 then (if i < 207 then [⟨124,42,1,22522221051195⟩] else (if i < 208 then [⟨124,42,1,21713929502400⟩] else [⟨124,42,1,20930870878505⟩])) else (if i < 210 then [⟨124,42,1,20173007287160⟩] else (if i < 211 then [⟨124,42,1,19439208858414⟩] else [⟨124,42,1,18729230432330⟩])))

private theorem p94_78_route42_6_206 : Rows 42 6 76 124 206 211 :=
  table_rows p94_78_route42_6_206_xs (by decide +kernel)

private def p94_78_route42_6_212_xs (i : ℕ) : List Mark :=
  (if i < 215 then (if i < 213 then [⟨124,42,1,18042164731031⟩] else (if i < 214 then [⟨124,42,1,17377536642898⟩] else [⟨124,42,1,16734693202014⟩])) else (if i < 216 then [⟨124,42,1,16113030276574⟩] else (if i < 217 then [⟨124,42,1,15512048487072⟩] else [⟨124,42,1,14930992280257⟩])))

private theorem p94_78_route42_6_212 : Rows 42 6 76 124 212 217 :=
  table_rows p94_78_route42_6_212_xs (by decide +kernel)

private def p94_78_route42_6_218_xs (i : ℕ) : List Mark :=
  (if i < 221 then (if i < 219 then [⟨124,42,1,14369536772236⟩] else (if i < 220 then [⟨124,42,1,13826873717620⟩] else [⟨124,42,1,13302755136364⟩])) else (if i < 222 then [⟨124,42,1,12796303191982⟩] else (if i < 223 then [⟨124,42,1,12307370100955⟩] else [⟨124,42,1,11835085896516⟩])))

private theorem p94_78_route42_6_218 : Rows 42 6 76 124 218 223 :=
  table_rows p94_78_route42_6_218_xs (by decide +kernel)

private def p94_78_route42_6_224_xs (i : ℕ) : List Mark :=
  (if i < 227 then (if i < 225 then [⟨125,42,2,11898784068969⟩] else (if i < 226 then [⟨126,42,2,11439132392470⟩] else [⟨127,42,2,10995737207741⟩])) else (if i < 228 then [⟨128,43,1,10567655468564⟩] else (if i < 229 then [⟨129,43,2,10616730083505⟩] else [⟨130,43,2,10200711113485⟩])))

private theorem p94_78_route42_6_224 : Rows 42 6 76 124 224 229 :=
  table_rows p94_78_route42_6_224_xs (by decide +kernel)

private def p94_78_route42_6_230_xs (i : ℕ) : List Mark :=
  (if i < 233 then (if i < 231 then [⟨131,43,2,9799688176476⟩] else (if i < 232 then [⟨132,44,1,9412741411108⟩] else [⟨133,44,2,9449693693524⟩])) else (if i < 234 then [⟨134,44,2,9074173486777⟩] else (if i < 235 then [⟨135,44,2,8712442609996⟩] else [⟨136,45,1,8363611682065⟩])))

private theorem p94_78_route42_6_230 : Rows 42 6 76 124 230 235 :=
  table_rows p94_78_route42_6_230_xs (by decide +kernel)

private def p94_78_route42_6_236_xs (i : ℕ) : List Mark :=
  (if i < 239 then (if i < 237 then [⟨137,45,2,8390589193310⟩] else (if i < 238 then [⟨138,45,2,8052521636887⟩] else [⟨139,45,2,7727089110866⟩])) else (if i < 240 then [⟨140,46,1,7413447092027⟩] else (if i < 241 then [⟨141,46,2,7432283068633⟩] else [⟨142,46,2,7128727979061⟩])))

private theorem p94_78_route42_6_236 : Rows 42 6 76 124 236 241 :=
  table_rows p94_78_route42_6_236_xs (by decide +kernel)

private def p94_78_route42_6_242_xs (i : ℕ) : List Mark :=
  (if i < 245 then (if i < 243 then [⟨143,46,2,6836710421535⟩] else (if i < 244 then [⟨144,46,2,6555440200349⟩] else [⟨145,47,2,6567695230593⟩])) else (if i < 246 then [⟨146,47,2,6295835685225⟩] else (if i < 247 then [] else [])))

private theorem p94_78_route42_6_242 : Rows 42 6 76 124 242 247 :=
  table_rows p94_78_route42_6_242_xs (by decide +kernel)

private def p94_78_route42_6_248_xs (i : ℕ) : List Mark :=
  (if i < 250 then (if i < 249 then [] else []) else (if i < 251 then [] else (if i < 252 then [] else [])))

private theorem p94_78_route42_6_248 : Rows 42 6 76 124 248 252 :=
  table_rows p94_78_route42_6_248_xs (by decide +kernel)

theorem route42_6 : Rows 42 6 76 124 200 252 :=
  (add_rows (add_rows (add_rows p94_78_route42_6_200 p94_78_route42_6_206) (add_rows p94_78_route42_6_212 p94_78_route42_6_218)) (add_rows (add_rows p94_78_route42_6_224 p94_78_route42_6_230) (add_rows p94_78_route42_6_236 (add_rows p94_78_route42_6_242 p94_78_route42_6_248))))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewRapidRayD000 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_79_cost0_157 : Range (Verified 0) 157 158 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_158 : Range (Verified 0) 158 159 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_159 : Range (Verified 0) 159 160 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_160 : Range (Verified 0) 160 161 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_161 : Range (Verified 0) 161 162 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_162 : Range (Verified 0) 162 163 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_163 : Range (Verified 0) 163 165 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_165 : Range (Verified 0) 165 167 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_167 : Range (Verified 0) 167 169 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_169 : Range (Verified 0) 169 171 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_171 : Range (Verified 0) 171 173 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_173 : Range (Verified 0) 173 175 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_175 : Range (Verified 0) 175 177 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_177 : Range (Verified 0) 177 179 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_179 : Range (Verified 0) 179 181 :=
  fromFin (by decide +kernel)
private theorem p94_79_cost0_181 : Range (Verified 0) 181 182 :=
  fromFin (by decide +kernel)
theorem full0 : Full 0 := fromRange (appendRange (appendRange (appendRange (appendRange p94_79_cost0_157 p94_79_cost0_158) (appendRange p94_79_cost0_159 p94_79_cost0_160)) (appendRange (appendRange p94_79_cost0_161 p94_79_cost0_162) (appendRange p94_79_cost0_163 p94_79_cost0_165))) (appendRange (appendRange (appendRange p94_79_cost0_167 p94_79_cost0_169) (appendRange p94_79_cost0_171 p94_79_cost0_173)) (appendRange (appendRange p94_79_cost0_175 p94_79_cost0_177) (appendRange p94_79_cost0_179 p94_79_cost0_181)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD001 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_80_cost1_157 : Range (Verified 1) 157 158 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_158 : Range (Verified 1) 158 159 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_159 : Range (Verified 1) 159 160 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_160 : Range (Verified 1) 160 161 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_161 : Range (Verified 1) 161 162 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_162 : Range (Verified 1) 162 163 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_163 : Range (Verified 1) 163 165 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_165 : Range (Verified 1) 165 167 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_167 : Range (Verified 1) 167 169 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_169 : Range (Verified 1) 169 171 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_171 : Range (Verified 1) 171 173 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_173 : Range (Verified 1) 173 175 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_175 : Range (Verified 1) 175 177 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_177 : Range (Verified 1) 177 179 :=
  fromFin (by decide +kernel)
private theorem p94_80_cost1_179 : Range (Verified 1) 179 181 :=
  fromFin (by decide +kernel)
theorem full1 : Full 1 := fromRange (appendRange (appendRange (appendRange p94_80_cost1_157 (appendRange p94_80_cost1_158 p94_80_cost1_159)) (appendRange (appendRange p94_80_cost1_160 p94_80_cost1_161) (appendRange p94_80_cost1_162 p94_80_cost1_163))) (appendRange (appendRange (appendRange p94_80_cost1_165 p94_80_cost1_167) (appendRange p94_80_cost1_169 p94_80_cost1_171)) (appendRange (appendRange p94_80_cost1_173 p94_80_cost1_175) (appendRange p94_80_cost1_177 p94_80_cost1_179)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD002 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_81_cost2_157 : Range (Verified 2) 157 158 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_158 : Range (Verified 2) 158 159 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_159 : Range (Verified 2) 159 160 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_160 : Range (Verified 2) 160 161 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_161 : Range (Verified 2) 161 162 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_162 : Range (Verified 2) 162 163 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_163 : Range (Verified 2) 163 165 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_165 : Range (Verified 2) 165 167 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_167 : Range (Verified 2) 167 169 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_169 : Range (Verified 2) 169 171 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_171 : Range (Verified 2) 171 173 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_173 : Range (Verified 2) 173 175 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_175 : Range (Verified 2) 175 177 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_177 : Range (Verified 2) 177 179 :=
  fromFin (by decide +kernel)
private theorem p94_81_cost2_179 : Range (Verified 2) 179 181 :=
  fromFin (by decide +kernel)
theorem full2 : Full 2 := fromRange (appendRange (appendRange (appendRange p94_81_cost2_157 (appendRange p94_81_cost2_158 p94_81_cost2_159)) (appendRange (appendRange p94_81_cost2_160 p94_81_cost2_161) (appendRange p94_81_cost2_162 p94_81_cost2_163))) (appendRange (appendRange (appendRange p94_81_cost2_165 p94_81_cost2_167) (appendRange p94_81_cost2_169 p94_81_cost2_171)) (appendRange (appendRange p94_81_cost2_173 p94_81_cost2_175) (appendRange p94_81_cost2_177 p94_81_cost2_179)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD003 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_82_cost3_157 : Range (Verified 3) 157 158 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_158 : Range (Verified 3) 158 159 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_159 : Range (Verified 3) 159 160 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_160 : Range (Verified 3) 160 161 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_161 : Range (Verified 3) 161 162 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_162 : Range (Verified 3) 162 163 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_163 : Range (Verified 3) 163 165 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_165 : Range (Verified 3) 165 167 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_167 : Range (Verified 3) 167 169 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_169 : Range (Verified 3) 169 171 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_171 : Range (Verified 3) 171 173 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_173 : Range (Verified 3) 173 175 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_175 : Range (Verified 3) 175 177 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_177 : Range (Verified 3) 177 179 :=
  fromFin (by decide +kernel)
private theorem p94_82_cost3_179 : Range (Verified 3) 179 180 :=
  fromFin (by decide +kernel)
theorem full3 : Full 3 := fromRange (appendRange (appendRange (appendRange p94_82_cost3_157 (appendRange p94_82_cost3_158 p94_82_cost3_159)) (appendRange (appendRange p94_82_cost3_160 p94_82_cost3_161) (appendRange p94_82_cost3_162 p94_82_cost3_163))) (appendRange (appendRange (appendRange p94_82_cost3_165 p94_82_cost3_167) (appendRange p94_82_cost3_169 p94_82_cost3_171)) (appendRange (appendRange p94_82_cost3_173 p94_82_cost3_175) (appendRange p94_82_cost3_177 p94_82_cost3_179)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD004 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_83_cost4_157 : Range (Verified 4) 157 158 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_158 : Range (Verified 4) 158 159 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_159 : Range (Verified 4) 159 160 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_160 : Range (Verified 4) 160 161 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_161 : Range (Verified 4) 161 162 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_162 : Range (Verified 4) 162 163 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_163 : Range (Verified 4) 163 165 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_165 : Range (Verified 4) 165 167 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_167 : Range (Verified 4) 167 169 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_169 : Range (Verified 4) 169 171 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_171 : Range (Verified 4) 171 173 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_173 : Range (Verified 4) 173 175 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_175 : Range (Verified 4) 175 177 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_177 : Range (Verified 4) 177 179 :=
  fromFin (by decide +kernel)
private theorem p94_83_cost4_179 : Range (Verified 4) 179 180 :=
  fromFin (by decide +kernel)
theorem full4 : Full 4 := fromRange (appendRange (appendRange (appendRange p94_83_cost4_157 (appendRange p94_83_cost4_158 p94_83_cost4_159)) (appendRange (appendRange p94_83_cost4_160 p94_83_cost4_161) (appendRange p94_83_cost4_162 p94_83_cost4_163))) (appendRange (appendRange (appendRange p94_83_cost4_165 p94_83_cost4_167) (appendRange p94_83_cost4_169 p94_83_cost4_171)) (appendRange (appendRange p94_83_cost4_173 p94_83_cost4_175) (appendRange p94_83_cost4_177 p94_83_cost4_179)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD005 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_84_cost5_156 : Range (Verified 5) 156 157 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_157 : Range (Verified 5) 157 158 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_158 : Range (Verified 5) 158 159 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_159 : Range (Verified 5) 159 160 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_160 : Range (Verified 5) 160 161 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_161 : Range (Verified 5) 161 162 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_162 : Range (Verified 5) 162 163 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_163 : Range (Verified 5) 163 165 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_165 : Range (Verified 5) 165 167 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_167 : Range (Verified 5) 167 169 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_169 : Range (Verified 5) 169 171 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_171 : Range (Verified 5) 171 173 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_173 : Range (Verified 5) 173 175 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_175 : Range (Verified 5) 175 177 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_177 : Range (Verified 5) 177 179 :=
  fromFin (by decide +kernel)
private theorem p94_84_cost5_179 : Range (Verified 5) 179 180 :=
  fromFin (by decide +kernel)
theorem full5 : Full 5 := fromRange (appendRange (appendRange (appendRange (appendRange p94_84_cost5_156 p94_84_cost5_157) (appendRange p94_84_cost5_158 p94_84_cost5_159)) (appendRange (appendRange p94_84_cost5_160 p94_84_cost5_161) (appendRange p94_84_cost5_162 p94_84_cost5_163))) (appendRange (appendRange (appendRange p94_84_cost5_165 p94_84_cost5_167) (appendRange p94_84_cost5_169 p94_84_cost5_171)) (appendRange (appendRange p94_84_cost5_173 p94_84_cost5_175) (appendRange p94_84_cost5_177 p94_84_cost5_179)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD006 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_85_cost6_156 : Range (Verified 6) 156 157 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_157 : Range (Verified 6) 157 158 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_158 : Range (Verified 6) 158 159 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_159 : Range (Verified 6) 159 160 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_160 : Range (Verified 6) 160 161 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_161 : Range (Verified 6) 161 162 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_162 : Range (Verified 6) 162 163 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_163 : Range (Verified 6) 163 165 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_165 : Range (Verified 6) 165 167 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_167 : Range (Verified 6) 167 169 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_169 : Range (Verified 6) 169 171 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_171 : Range (Verified 6) 171 173 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_173 : Range (Verified 6) 173 175 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_175 : Range (Verified 6) 175 177 :=
  fromFin (by decide +kernel)
private theorem p94_85_cost6_177 : Range (Verified 6) 177 179 :=
  fromFin (by decide +kernel)
theorem full6 : Full 6 := fromRange (appendRange (appendRange (appendRange p94_85_cost6_156 (appendRange p94_85_cost6_157 p94_85_cost6_158)) (appendRange (appendRange p94_85_cost6_159 p94_85_cost6_160) (appendRange p94_85_cost6_161 p94_85_cost6_162))) (appendRange (appendRange (appendRange p94_85_cost6_163 p94_85_cost6_165) (appendRange p94_85_cost6_167 p94_85_cost6_169)) (appendRange (appendRange p94_85_cost6_171 p94_85_cost6_173) (appendRange p94_85_cost6_175 p94_85_cost6_177)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD007 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_86_cost7_150 : Range (Verified 7) 150 151 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_151 : Range (Verified 7) 151 152 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_152 : Range (Verified 7) 152 153 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_153 : Range (Verified 7) 153 154 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_154 : Range (Verified 7) 154 155 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_155 : Range (Verified 7) 155 156 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_156 : Range (Verified 7) 156 157 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_157 : Range (Verified 7) 157 158 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_158 : Range (Verified 7) 158 159 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_159 : Range (Verified 7) 159 160 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_160 : Range (Verified 7) 160 161 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_161 : Range (Verified 7) 161 162 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_162 : Range (Verified 7) 162 163 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_163 : Range (Verified 7) 163 165 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_165 : Range (Verified 7) 165 167 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_167 : Range (Verified 7) 167 169 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_169 : Range (Verified 7) 169 171 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_171 : Range (Verified 7) 171 173 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_173 : Range (Verified 7) 173 175 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_175 : Range (Verified 7) 175 177 :=
  fromFin (by decide +kernel)
private theorem p94_86_cost7_177 : Range (Verified 7) 177 179 :=
  fromFin (by decide +kernel)
theorem full7 : Full 7 := fromRange (appendRange (appendRange (appendRange (appendRange p94_86_cost7_150 p94_86_cost7_151) (appendRange p94_86_cost7_152 (appendRange p94_86_cost7_153 p94_86_cost7_154))) (appendRange (appendRange p94_86_cost7_155 p94_86_cost7_156) (appendRange p94_86_cost7_157 (appendRange p94_86_cost7_158 p94_86_cost7_159)))) (appendRange (appendRange (appendRange p94_86_cost7_160 p94_86_cost7_161) (appendRange p94_86_cost7_162 (appendRange p94_86_cost7_163 p94_86_cost7_165))) (appendRange (appendRange p94_86_cost7_167 (appendRange p94_86_cost7_169 p94_86_cost7_171)) (appendRange p94_86_cost7_173 (appendRange p94_86_cost7_175 p94_86_cost7_177))))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD008 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_87_cost8_162 : Range (Verified 8) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost8_164 : Range (Verified 8) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost8_166 : Range (Verified 8) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost8_168 : Range (Verified 8) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost8_170 : Range (Verified 8) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost8_172 : Range (Verified 8) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost8_174 : Range (Verified 8) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost8_176 : Range (Verified 8) 176 178 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost8_178 : Range (Verified 8) 178 179 :=
  fromFin (by decide +kernel)
theorem full8 : Full 8 := fromRange (appendRange (appendRange (appendRange p94_87_cost8_162 p94_87_cost8_164) (appendRange p94_87_cost8_166 p94_87_cost8_168)) (appendRange (appendRange p94_87_cost8_170 p94_87_cost8_172) (appendRange p94_87_cost8_174 (appendRange p94_87_cost8_176 p94_87_cost8_178)))) (by decide) (by decide)

private theorem p94_87_cost9_162 : Range (Verified 9) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost9_164 : Range (Verified 9) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost9_166 : Range (Verified 9) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost9_168 : Range (Verified 9) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost9_170 : Range (Verified 9) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost9_172 : Range (Verified 9) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost9_174 : Range (Verified 9) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost9_176 : Range (Verified 9) 176 178 :=
  fromFin (by decide +kernel)
theorem full9 : Full 9 := fromRange (appendRange (appendRange (appendRange p94_87_cost9_162 p94_87_cost9_164) (appendRange p94_87_cost9_166 p94_87_cost9_168)) (appendRange (appendRange p94_87_cost9_170 p94_87_cost9_172) (appendRange p94_87_cost9_174 p94_87_cost9_176))) (by decide) (by decide)

private theorem p94_87_cost10_162 : Range (Verified 10) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost10_164 : Range (Verified 10) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost10_166 : Range (Verified 10) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost10_168 : Range (Verified 10) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost10_170 : Range (Verified 10) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost10_172 : Range (Verified 10) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost10_174 : Range (Verified 10) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost10_176 : Range (Verified 10) 176 178 :=
  fromFin (by decide +kernel)
theorem full10 : Full 10 := fromRange (appendRange (appendRange (appendRange p94_87_cost10_162 p94_87_cost10_164) (appendRange p94_87_cost10_166 p94_87_cost10_168)) (appendRange (appendRange p94_87_cost10_170 p94_87_cost10_172) (appendRange p94_87_cost10_174 p94_87_cost10_176))) (by decide) (by decide)

private theorem p94_87_cost11_162 : Range (Verified 11) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost11_164 : Range (Verified 11) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost11_166 : Range (Verified 11) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost11_168 : Range (Verified 11) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost11_170 : Range (Verified 11) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost11_172 : Range (Verified 11) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost11_174 : Range (Verified 11) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_87_cost11_176 : Range (Verified 11) 176 178 :=
  fromFin (by decide +kernel)
theorem full11 : Full 11 := fromRange (appendRange (appendRange (appendRange p94_87_cost11_162 p94_87_cost11_164) (appendRange p94_87_cost11_166 p94_87_cost11_168)) (appendRange (appendRange p94_87_cost11_170 p94_87_cost11_172) (appendRange p94_87_cost11_174 p94_87_cost11_176))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD012 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_88_cost12_162 : Range (Verified 12) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost12_164 : Range (Verified 12) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost12_166 : Range (Verified 12) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost12_168 : Range (Verified 12) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost12_170 : Range (Verified 12) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost12_172 : Range (Verified 12) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost12_174 : Range (Verified 12) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost12_176 : Range (Verified 12) 176 178 :=
  fromFin (by decide +kernel)
theorem full12 : Full 12 := fromRange (appendRange (appendRange (appendRange p94_88_cost12_162 p94_88_cost12_164) (appendRange p94_88_cost12_166 p94_88_cost12_168)) (appendRange (appendRange p94_88_cost12_170 p94_88_cost12_172) (appendRange p94_88_cost12_174 p94_88_cost12_176))) (by decide) (by decide)

private theorem p94_88_cost13_162 : Range (Verified 13) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost13_164 : Range (Verified 13) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost13_166 : Range (Verified 13) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost13_168 : Range (Verified 13) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost13_170 : Range (Verified 13) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost13_172 : Range (Verified 13) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost13_174 : Range (Verified 13) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost13_176 : Range (Verified 13) 176 178 :=
  fromFin (by decide +kernel)
theorem full13 : Full 13 := fromRange (appendRange (appendRange (appendRange p94_88_cost13_162 p94_88_cost13_164) (appendRange p94_88_cost13_166 p94_88_cost13_168)) (appendRange (appendRange p94_88_cost13_170 p94_88_cost13_172) (appendRange p94_88_cost13_174 p94_88_cost13_176))) (by decide) (by decide)

private theorem p94_88_cost14_162 : Range (Verified 14) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost14_164 : Range (Verified 14) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost14_166 : Range (Verified 14) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost14_168 : Range (Verified 14) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost14_170 : Range (Verified 14) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost14_172 : Range (Verified 14) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost14_174 : Range (Verified 14) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost14_176 : Range (Verified 14) 176 177 :=
  fromFin (by decide +kernel)
theorem full14 : Full 14 := fromRange (appendRange (appendRange (appendRange p94_88_cost14_162 p94_88_cost14_164) (appendRange p94_88_cost14_166 p94_88_cost14_168)) (appendRange (appendRange p94_88_cost14_170 p94_88_cost14_172) (appendRange p94_88_cost14_174 p94_88_cost14_176))) (by decide) (by decide)

private theorem p94_88_cost15_162 : Range (Verified 15) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost15_164 : Range (Verified 15) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost15_166 : Range (Verified 15) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost15_168 : Range (Verified 15) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost15_170 : Range (Verified 15) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost15_172 : Range (Verified 15) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost15_174 : Range (Verified 15) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_88_cost15_176 : Range (Verified 15) 176 177 :=
  fromFin (by decide +kernel)
theorem full15 : Full 15 := fromRange (appendRange (appendRange (appendRange p94_88_cost15_162 p94_88_cost15_164) (appendRange p94_88_cost15_166 p94_88_cost15_168)) (appendRange (appendRange p94_88_cost15_170 p94_88_cost15_172) (appendRange p94_88_cost15_174 p94_88_cost15_176))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD016 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_89_cost16_162 : Range (Verified 16) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost16_164 : Range (Verified 16) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost16_166 : Range (Verified 16) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost16_168 : Range (Verified 16) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost16_170 : Range (Verified 16) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost16_172 : Range (Verified 16) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost16_174 : Range (Verified 16) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost16_176 : Range (Verified 16) 176 177 :=
  fromFin (by decide +kernel)
theorem full16 : Full 16 := fromRange (appendRange (appendRange (appendRange p94_89_cost16_162 p94_89_cost16_164) (appendRange p94_89_cost16_166 p94_89_cost16_168)) (appendRange (appendRange p94_89_cost16_170 p94_89_cost16_172) (appendRange p94_89_cost16_174 p94_89_cost16_176))) (by decide) (by decide)

private theorem p94_89_cost17_162 : Range (Verified 17) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost17_164 : Range (Verified 17) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost17_166 : Range (Verified 17) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost17_168 : Range (Verified 17) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost17_170 : Range (Verified 17) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost17_172 : Range (Verified 17) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost17_174 : Range (Verified 17) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost17_176 : Range (Verified 17) 176 177 :=
  fromFin (by decide +kernel)
theorem full17 : Full 17 := fromRange (appendRange (appendRange (appendRange p94_89_cost17_162 p94_89_cost17_164) (appendRange p94_89_cost17_166 p94_89_cost17_168)) (appendRange (appendRange p94_89_cost17_170 p94_89_cost17_172) (appendRange p94_89_cost17_174 p94_89_cost17_176))) (by decide) (by decide)

private theorem p94_89_cost18_162 : Range (Verified 18) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost18_164 : Range (Verified 18) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost18_166 : Range (Verified 18) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost18_168 : Range (Verified 18) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost18_170 : Range (Verified 18) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost18_172 : Range (Verified 18) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost18_174 : Range (Verified 18) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost18_176 : Range (Verified 18) 176 177 :=
  fromFin (by decide +kernel)
theorem full18 : Full 18 := fromRange (appendRange (appendRange (appendRange p94_89_cost18_162 p94_89_cost18_164) (appendRange p94_89_cost18_166 p94_89_cost18_168)) (appendRange (appendRange p94_89_cost18_170 p94_89_cost18_172) (appendRange p94_89_cost18_174 p94_89_cost18_176))) (by decide) (by decide)

private theorem p94_89_cost19_162 : Range (Verified 19) 162 164 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost19_164 : Range (Verified 19) 164 166 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost19_166 : Range (Verified 19) 166 168 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost19_168 : Range (Verified 19) 168 170 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost19_170 : Range (Verified 19) 170 172 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost19_172 : Range (Verified 19) 172 174 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost19_174 : Range (Verified 19) 174 176 :=
  fromFin (by decide +kernel)
private theorem p94_89_cost19_176 : Range (Verified 19) 176 178 :=
  fromFin (by decide +kernel)
theorem full19 : Full 19 := fromRange (appendRange (appendRange (appendRange p94_89_cost19_162 p94_89_cost19_164) (appendRange p94_89_cost19_166 p94_89_cost19_168)) (appendRange (appendRange p94_89_cost19_170 p94_89_cost19_172) (appendRange p94_89_cost19_174 p94_89_cost19_176))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end
