/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot002

@[expose] public section

/- V14NewRapidAligned -/
section

/-! Preserve the actual row weight β=b/40 even in the fine observation sum.
The shifted odds index i+b−10 can be less than 100.  Its endpoint is exact,
so that neither a lower bound of 100 on the shifted index nor the shortened
prefix of the older grouped estimate is needed. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Aligned
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 400000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u a h b t : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

/-- Center and weight combined in units of one fortieth. -/
def count (l : ℕ) := min 520 ((5*l-415)/2)
def ratio (z l t : ℕ) := adjusted (l-57) (Sharp.share z (l-10) t) t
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
    val (Sharp.odds z (i+b-10) t) ≤ baseOdds (Sharp.trialM z) (baseP i β+0.05) (edge t) := by
  have he : baseP i β+0.05 = (((i+b-10:ℕ):ℝ)+12)/40 := by
    rw [Nat.cast_sub (by omega)]
    unfold baseP node
    push_cast
    linarith only [hw]
  rw [baseOdds,edge,he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Sharp.tilt_bound (l:=i+b-10) (t:=t)) (Sharp.trialM_pos hz).le)
  have hx := lower_div ((1105^z-1000^z)*ar (Sharp.tilt (i+b-10) t)) (1000^z)
  rw [Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left (by decide : 1000 ≤ 1105) z)] at hx
  push_cast at hx
  have hz' : Sharp.trialM z = ((1105:ℝ)^z-1000^z)/1000^z := by
    unfold Sharp.trialM
    rw [sub_div,div_self (by positivity),← div_pow]
    norm_num
  rw [hz',val,val,← mul_div_assoc,div_le_div_iff_of_pos_right unit_pos,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact hx

theorem single (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) (ht : 0 < t) :
    val (piece z (i+b) t) ≤
      rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) t / 100 := by
  have hg : ((i+b-57:ℕ):ℝ)/40 ≤ pressGap i β := by
    rw [Nat.cast_sub (by omega)]
    unfold pressGap baseP node
    push_cast
    linarith only [hw]
  have hs := Sharp.share_lower (matched (t:=t) hi hw hz)
  have h := relative (by omega : 0 < i+b-57) ht hg hs
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * ratio z (i+b) t * ratio z (i+b) t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (t+1)| ≤ tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) h 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

private theorem p94_20_sum_le (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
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
    val (score z (i+b)) ≤ debitRows (Sharp.trialM z) β i (count (i+b)) := by
  apply p94_20_sum_le (count (i+b)) (fun u => piece z (i+b) (80+u))
    (fun t => rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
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

theorem ban (hw : β=(b:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hj : j ≤ h) (hu : h ≤ 119)
    (he : 8800+(h+1)^2 ≤ 400*radius z i b h+(i-h)^2) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  have hk : k < radius z i b h := by
    have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have h₀ := risk_max s j
    have h₁ := Nat.pow_le_pow_left (show i-h ≤ base i j by unfold base;omega) 2
    have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
    simp only [pow_two] at he h₁ h₂
    omega
  have hg := (radius_le (z:=z) (b:=b) hi hj hu).trans
    (mul_le_mul_of_nonneg_left (price hi hw hz) (sq_nonneg _))
  have hx := (hn.pressure _ 1 _ hm (Sharp.trialM_pos hz) (usable hi hw) (by norm_num)).1
  have hs : (k:ℝ)+1 ≤ radius z i b h := by exact_mod_cast (show k+1 ≤ radius z i b h from hk)
  unfold floorV at hg hx
  linarith only [hg,hx,hs]

theorem ban_early (hc : RowCode s m L β ξ c) (ha : s < 40)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z) (hj : j ≤ h) (hu : h ≤ 119)
    (h₅ : 8800+(h+1)^2 ≤ 400*radius z i 5 h+(i-h)^2)
    (h₇ : 8800+(h+1)^2 ≤ 400*radius z i 7 h+(i-h)^2)
    (h₁₀ : 8800+(h+1)^2 ≤ 400*radius z i 10 h+(i-h)^2) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  cases hc with
  | short _ => exact ban (b:=5) (by norm_num) hm hz hj hu h₅
  | medium _ => exact ban (b:=7) (by norm_num) hm hz hj hu h₇
  | long _ => exact ban (b:=10) (by norm_num) hm hz hj hu h₁₀
  | middle _ _ => omega
  | late _ => omega

private theorem p94_20_stop (hn : Necessary p next s i j k m L β ξ c y v)
    (hi : a ≤ i) (hj : j ≤ h) (he : 8800+(h+1)^2 ≤ (a-h)^2) : False := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have h₁ := Nat.pow_le_pow_left (show a-h ≤ base i j by unfold base;omega) 2
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
  simp only [pow_two] at he h₁ h₂
  omega

private theorem p94_20_cut_5_66 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 17 ≤ s ∨ 8 ≤ s ∧ 2.7 ≤ m ∨ 2 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hh : j ≤ 69) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 21 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=17) (j:=66) (w:=76) (q:=20) (n:=1) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=8) (j:=66) (w:=108) (q:=19) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=2) (j:=66) (w:=146) (q:=20) (n:=1) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h104 : i = 104
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h105 : i = 105
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h106 : i ≤ 106
  · exact whole_clear (l:=106) (u:=108) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h107 : i ≤ 107
  · exact whole_clear (l:=107) (u:=109) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h110 : i ≤ 110
  · exact whole_clear (l:=108) (u:=112) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h115 : i ≤ 115
  · exact whole_clear (l:=111) (u:=117) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h124 : i ≤ 124
  · exact whole_clear (l:=116) (u:=126) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h137 : i ≤ 137
  · exact whole_clear (l:=125) (u:=139) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h155 : i ≤ 155
  · exact whole_clear (l:=138) (u:=157) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h179 : i ≤ 179
  · exact whole_clear (l:=156) (u:=181) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h225 : i ≤ 225
  · exact whole_clear (l:=180) (u:=227) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=226) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_70 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 18 ≤ s ∨ 9 ≤ s ∧ 2.7 ≤ m ∨ 2 ≤ s ∧ 3.65 ≤ m)
    (hj : 70 ≤ j) (hh : j ≤ 71) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 22 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=18) (j:=70) (w:=76) (q:=21) (n:=1) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=9) (j:=70) (w:=108) (q:=20) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=2) (j:=70) (w:=146) (q:=20) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h104 : i = 104
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h105 : i = 105
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h107 : i ≤ 107
  · exact whole_clear (l:=106) (u:=109) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h111 : i ≤ 111
  · exact whole_clear (l:=108) (u:=113) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h118 : i ≤ 118
  · exact whole_clear (l:=112) (u:=120) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h128 : i ≤ 128
  · exact whole_clear (l:=119) (u:=130) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h143 : i ≤ 143
  · exact whole_clear (l:=129) (u:=145) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h163 : i ≤ 163
  · exact whole_clear (l:=144) (u:=165) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h189 : i ≤ 189
  · exact whole_clear (l:=164) (u:=191) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=190) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_72 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 20 ≤ s ∨ 10 ≤ s ∧ 2.7 ≤ m ∨ 3 ≤ s ∧ 3.65 ≤ m)
    (hj : 72 ≤ j) (hh : j ≤ 75) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 23 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=20) (j:=72) (w:=76) (q:=22) (n:=1) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=10) (j:=72) (w:=108) (q:=21) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=3) (j:=72) (w:=146) (q:=21) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h104 : i = 104
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h105 : i = 105
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h106 : i ≤ 106
  · exact whole_clear (l:=106) (u:=108) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h108 : i ≤ 108
  · exact whole_clear (l:=107) (u:=110) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h112 : i ≤ 112
  · exact whole_clear (l:=109) (u:=114) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h119 : i ≤ 119
  · exact whole_clear (l:=113) (u:=121) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h131 : i ≤ 131
  · exact whole_clear (l:=120) (u:=133) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h147 : i ≤ 147
  · exact whole_clear (l:=132) (u:=149) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h166 : i ≤ 166
  · exact whole_clear (l:=148) (u:=168) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h188 : i ≤ 188
  · exact whole_clear (l:=167) (u:=190) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h231 : i ≤ 231
  · exact whole_clear (l:=189) (u:=233) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=232) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_76 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 23 ≤ s ∨ 13 ≤ s ∧ 2.7 ≤ m ∨ 6 ≤ s ∧ 3.65 ≤ m)
    (hj : 76 ≤ j) (hh : j ≤ 81) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 25 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=23) (j:=76) (w:=76) (q:=23) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=13) (j:=76) (w:=108) (q:=23) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=6) (j:=76) (w:=146) (q:=23) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h104 : i = 104
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h105 : i = 105
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h107 : i ≤ 107
  · exact whole_clear (l:=106) (u:=109) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h112 : i ≤ 112
  · exact whole_clear (l:=108) (u:=114) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h120 : i ≤ 120
  · exact whole_clear (l:=113) (u:=122) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h132 : i ≤ 132
  · exact whole_clear (l:=121) (u:=134) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h147 : i ≤ 147
  · exact whole_clear (l:=133) (u:=149) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h165 : i ≤ 165
  · exact whole_clear (l:=148) (u:=167) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h184 : i ≤ 184
  · exact whole_clear (l:=166) (u:=186) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h206 : i ≤ 206
  · exact whole_clear (l:=185) (u:=208) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=207) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_82 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 23 ≤ s ∨ 13 ≤ s ∧ 2.7 ≤ m ∨ 6 ≤ s ∧ 3.65 ≤ m)
    (hj : 82 ≤ j) (hh : j ≤ 83) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 26 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=23) (j:=82) (w:=76) (q:=25) (n:=1) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=13) (j:=82) (w:=108) (q:=24) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=6) (j:=82) (w:=146) (q:=24) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h104 : i = 104
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h105 : i = 105
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h108 : i ≤ 108
  · exact whole_clear (l:=106) (u:=110) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h114 : i ≤ 114
  · exact whole_clear (l:=109) (u:=116) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h124 : i ≤ 124
  · exact whole_clear (l:=115) (u:=126) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h138 : i ≤ 138
  · exact whole_clear (l:=125) (u:=140) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h155 : i ≤ 155
  · exact whole_clear (l:=139) (u:=157) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h173 : i ≤ 173
  · exact whole_clear (l:=156) (u:=175) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h191 : i ≤ 191
  · exact whole_clear (l:=174) (u:=193) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h215 : i ≤ 215
  · exact whole_clear (l:=192) (u:=217) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=216) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_84 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 27 ≤ s ∨ 16 ≤ s ∧ 2.7 ≤ m ∨ 9 ≤ s ∧ 3.65 ≤ m)
    (hj : 84 ≤ j) (hh : j ≤ 87) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 28 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=27) (j:=84) (w:=76) (q:=26) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=16) (j:=84) (w:=108) (q:=26) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=9) (j:=84) (w:=146) (q:=26) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h104 : i ≤ 104
  · exact whole_clear (l:=104) (u:=106) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h105 : i ≤ 105
  · exact whole_clear (l:=105) (u:=107) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h109 : i ≤ 109
  · exact whole_clear (l:=106) (u:=111) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h118 : i ≤ 118
  · exact whole_clear (l:=110) (u:=120) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h132 : i ≤ 132
  · exact whole_clear (l:=119) (u:=134) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h149 : i ≤ 149
  · exact whole_clear (l:=133) (u:=151) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h167 : i ≤ 167
  · exact whole_clear (l:=150) (u:=169) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h184 : i ≤ 184
  · exact whole_clear (l:=168) (u:=186) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h200 : i ≤ 200
  · exact whole_clear (l:=185) (u:=202) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h223 : i ≤ 223
  · exact whole_clear (l:=201) (u:=225) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=224) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_88 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 27 ≤ s ∨ 17 ≤ s ∧ 2.7 ≤ m ∨ 9 ≤ s ∧ 3.65 ≤ m)
    (hj : 88 ≤ j) (hh : j ≤ 89) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 29 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=27) (j:=88) (w:=76) (q:=27) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=17) (j:=88) (w:=108) (q:=27) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=9) (j:=88) (w:=146) (q:=26) (n:=3) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h104 : i ≤ 104
  · exact whole_clear (l:=104) (u:=106) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h106 : i ≤ 106
  · exact whole_clear (l:=105) (u:=108) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h111 : i ≤ 111
  · exact whole_clear (l:=107) (u:=113) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h123 : i ≤ 123
  · exact whole_clear (l:=112) (u:=125) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h139 : i ≤ 139
  · exact whole_clear (l:=124) (u:=141) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h158 : i ≤ 158
  · exact whole_clear (l:=140) (u:=160) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h176 : i ≤ 176
  · exact whole_clear (l:=159) (u:=178) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h192 : i ≤ 192
  · exact whole_clear (l:=177) (u:=194) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h207 : i ≤ 207
  · exact whole_clear (l:=193) (u:=209) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h232 : i ≤ 232
  · exact whole_clear (l:=208) (u:=234) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=233) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_90 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 29 ≤ s ∨ 18 ≤ s ∧ 2.7 ≤ m ∨ 10 ≤ s ∧ 3.65 ≤ m)
    (hj : 90 ≤ j) (hh : j ≤ 91) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 30 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=29) (j:=90) (w:=76) (q:=28) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=18) (j:=90) (w:=108) (q:=28) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=10) (j:=90) (w:=146) (q:=27) (n:=3) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h104 : i ≤ 104
  · exact whole_clear (l:=104) (u:=106) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h106 : i ≤ 106
  · exact whole_clear (l:=105) (u:=108) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h112 : i ≤ 112
  · exact whole_clear (l:=107) (u:=114) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h124 : i ≤ 124
  · exact whole_clear (l:=113) (u:=126) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h141 : i ≤ 141
  · exact whole_clear (l:=125) (u:=143) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h160 : i ≤ 160
  · exact whole_clear (l:=142) (u:=162) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h177 : i ≤ 177
  · exact whole_clear (l:=161) (u:=179) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h191 : i ≤ 191
  · exact whole_clear (l:=178) (u:=193) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h205 : i ≤ 205
  · exact whole_clear (l:=192) (u:=207) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h222 : i ≤ 222
  · exact whole_clear (l:=206) (u:=224) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=223) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_92 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 30 ≤ s ∨ 20 ≤ s ∧ 2.7 ≤ m ∨ 11 ≤ s ∧ 3.65 ≤ m)
    (hj : 92 ≤ j) (hh : j ≤ 93) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 31 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=30) (j:=92) (w:=76) (q:=29) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=20) (j:=92) (w:=108) (q:=29) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=11) (j:=92) (w:=146) (q:=28) (n:=3) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h105 : i ≤ 105
  · exact whole_clear (l:=104) (u:=107) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h111 : i ≤ 111
  · exact whole_clear (l:=106) (u:=113) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h124 : i ≤ 124
  · exact whole_clear (l:=112) (u:=126) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h141 : i ≤ 141
  · exact whole_clear (l:=125) (u:=143) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h160 : i ≤ 160
  · exact whole_clear (l:=142) (u:=162) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h177 : i ≤ 177
  · exact whole_clear (l:=161) (u:=179) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h190 : i ≤ 190
  · exact whole_clear (l:=178) (u:=192) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h202 : i ≤ 202
  · exact whole_clear (l:=191) (u:=204) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h216 : i ≤ 216
  · exact whole_clear (l:=203) (u:=218) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h240 : i ≤ 240
  · exact whole_clear (l:=217) (u:=242) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=241) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_94 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 34 ≤ s ∨ 23 ≤ s ∧ 2.7 ≤ m ∨ 14 ≤ s ∧ 3.65 ≤ m)
    (hj : 94 ≤ j) (hh : j ≤ 95) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 33 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=34) (j:=94) (w:=76) (q:=31) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=23) (j:=94) (w:=108) (q:=31) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=14) (j:=94) (w:=146) (q:=30) (n:=3) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h107 : i ≤ 107
  · exact whole_clear (l:=104) (u:=109) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h118 : i ≤ 118
  · exact whole_clear (l:=108) (u:=120) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h136 : i ≤ 136
  · exact whole_clear (l:=119) (u:=138) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h157 : i ≤ 157
  · exact whole_clear (l:=137) (u:=159) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h176 : i ≤ 176
  · exact whole_clear (l:=158) (u:=178) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h191 : i ≤ 191
  · exact whole_clear (l:=177) (u:=193) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h204 : i ≤ 204
  · exact whole_clear (l:=192) (u:=206) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h217 : i ≤ 217
  · exact whole_clear (l:=205) (u:=219) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h236 : i ≤ 236
  · exact whole_clear (l:=218) (u:=238) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=237) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_96 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 35 ≤ s ∨ 24 ≤ s ∧ 2.7 ≤ m ∨ 15 ≤ s ∧ 3.65 ≤ m)
    (hj : 96 ≤ j) (hh : j ≤ 97) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 34 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=35) (j:=96) (w:=76) (q:=32) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=24) (j:=96) (w:=108) (q:=32) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=15) (j:=96) (w:=146) (q:=31) (n:=3) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h106 : i ≤ 106
  · exact whole_clear (l:=104) (u:=108) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h115 : i ≤ 115
  · exact whole_clear (l:=107) (u:=117) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h133 : i ≤ 133
  · exact whole_clear (l:=116) (u:=135) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h155 : i ≤ 155
  · exact whole_clear (l:=134) (u:=157) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h174 : i ≤ 174
  · exact whole_clear (l:=156) (u:=176) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h189 : i ≤ 189
  · exact whole_clear (l:=175) (u:=191) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h201 : i ≤ 201
  · exact whole_clear (l:=190) (u:=203) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h212 : i ≤ 212
  · exact whole_clear (l:=202) (u:=214) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h224 : i ≤ 224
  · exact whole_clear (l:=213) (u:=226) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h245 : i ≤ 245
  · exact whole_clear (l:=225) (u:=247) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=246) hn (by omega) hh (by decide)

private theorem p94_20_cut_5_98 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 39 ≤ s ∨ 27 ≤ s ∧ 2.7 ≤ m ∨ 18 ≤ s ∧ 3.65 ≤ m)
    (hj : 98 ≤ j) (hh : j ≤ 99) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 36 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=39) (j:=98) (w:=76) (q:=34) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=27) (j:=98) (w:=108) (q:=34) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=18) (j:=98) (w:=146) (q:=33) (n:=3) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h101 : i = 101
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban_early hc ha hM (by decide) hh (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hn
  by_cases h108 : i ≤ 108
  · exact whole_clear (l:=104) (u:=110) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h122 : i ≤ 122
  · exact whole_clear (l:=109) (u:=124) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h144 : i ≤ 144
  · exact whole_clear (l:=123) (u:=146) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h167 : i ≤ 167
  · exact whole_clear (l:=145) (u:=169) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h185 : i ≤ 185
  · exact whole_clear (l:=168) (u:=187) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h198 : i ≤ 198
  · exact whole_clear (l:=186) (u:=200) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h209 : i ≤ 209
  · exact whole_clear (l:=199) (u:=211) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h219 : i ≤ 219
  · exact whole_clear (l:=210) (u:=221) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h232 : i ≤ 232
  · exact whole_clear (l:=220) (u:=234) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases h264 : i ≤ 264
  · exact whole_clear (l:=233) (u:=266) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_20_stop (a:=265) hn (by omega) hh (by decide)

private theorem p94_20_cut_6_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 60) (hs : 40 ≤ s)
    (hj : 93 ≤ j) (hh : j ≤ 100) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=34) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(6:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h101 : i = 101
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h104 : i = 104
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h108 : i ≤ 108
  · exact clear_block (l:=105) hc he hM (by decide) (by decide) (by omega)
      h108 hh (by decide +kernel) hn
  by_cases h121 : i ≤ 121
  · exact clear_block (l:=109) hc he hM (by decide) (by decide) (by omega)
      h121 hh (by decide +kernel) hn
  by_cases h143 : i ≤ 143
  · exact clear_block (l:=122) hc he hM (by decide) (by decide) (by omega)
      h143 hh (by decide +kernel) hn
  by_cases h166 : i ≤ 166
  · exact clear_block (l:=144) hc he hM (by decide) (by decide) (by omega)
      h166 hh (by decide +kernel) hn
  by_cases h184 : i ≤ 184
  · exact clear_block (l:=167) hc he hM (by decide) (by decide) (by omega)
      h184 hh (by decide +kernel) hn
  by_cases h197 : i ≤ 197
  · exact clear_block (l:=185) hc he hM (by decide) (by decide) (by omega)
      h197 hh (by decide +kernel) hn
  by_cases h207 : i ≤ 207
  · exact clear_block (l:=198) hc he hM (by decide) (by decide) (by omega)
      h207 hh (by decide +kernel) hn
  by_cases h216 : i ≤ 216
  · exact clear_block (l:=208) hc he hM (by decide) (by decide) (by omega)
      h216 hh (by decide +kernel) hn
  by_cases h226 : i ≤ 226
  · exact clear_block (l:=217) hc he hM (by decide) (by decide) (by omega)
      h226 hh (by decide +kernel) hn
  by_cases h242 : i ≤ 242
  · exact clear_block (l:=227) hc he hM (by decide) (by decide) (by omega)
      h242 hh (by decide +kernel) hn
  exact p94_20_stop (a:=243) hn (by omega) hh (by decide)

private theorem p94_20_cut_6_101 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 60) (hs : 40 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 101) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=35) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(6:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h101 : i = 101
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h109 : i ≤ 109
  · exact clear_block (l:=104) hc he hM (by decide) (by decide) (by omega)
      h109 hh (by decide +kernel) hn
  by_cases h128 : i ≤ 128
  · exact clear_block (l:=110) hc he hM (by decide) (by decide) (by omega)
      h128 hh (by decide +kernel) hn
  by_cases h153 : i ≤ 153
  · exact clear_block (l:=129) hc he hM (by decide) (by decide) (by omega)
      h153 hh (by decide +kernel) hn
  by_cases h177 : i ≤ 177
  · exact clear_block (l:=154) hc he hM (by decide) (by decide) (by omega)
      h177 hh (by decide +kernel) hn
  by_cases h194 : i ≤ 194
  · exact clear_block (l:=178) hc he hM (by decide) (by decide) (by omega)
      h194 hh (by decide +kernel) hn
  by_cases h207 : i ≤ 207
  · exact clear_block (l:=195) hc he hM (by decide) (by decide) (by omega)
      h207 hh (by decide +kernel) hn
  by_cases h217 : i ≤ 217
  · exact clear_block (l:=208) hc he hM (by decide) (by decide) (by omega)
      h217 hh (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact clear_block (l:=218) hc he hM (by decide) (by decide) (by omega)
      h229 hh (by decide +kernel) hn
  by_cases h248 : i ≤ 248
  · exact clear_block (l:=230) hc he hM (by decide) (by decide) (by omega)
      h248 hh (by decide +kernel) hn
  exact p94_20_stop (a:=249) hn (by omega) hh (by decide)

private theorem p94_20_cut_6_102 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 60) (hs : 44 ≤ s)
    (hj : 102 ≤ j) (hh : j ≤ 102) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=37) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(6:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h101 : i = 101
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h110 : i ≤ 110
  · exact clear_block (l:=104) hc he hM (by decide) (by decide) (by omega)
      h110 hh (by decide +kernel) hn
  by_cases h131 : i ≤ 131
  · exact clear_block (l:=111) hc he hM (by decide) (by decide) (by omega)
      h131 hh (by decide +kernel) hn
  by_cases h159 : i ≤ 159
  · exact clear_block (l:=132) hc he hM (by decide) (by decide) (by omega)
      h159 hh (by decide +kernel) hn
  by_cases h183 : i ≤ 183
  · exact clear_block (l:=160) hc he hM (by decide) (by decide) (by omega)
      h183 hh (by decide +kernel) hn
  by_cases h200 : i ≤ 200
  · exact clear_block (l:=184) hc he hM (by decide) (by decide) (by omega)
      h200 hh (by decide +kernel) hn
  by_cases h212 : i ≤ 212
  · exact clear_block (l:=201) hc he hM (by decide) (by decide) (by omega)
      h212 hh (by decide +kernel) hn
  by_cases h224 : i ≤ 224
  · exact clear_block (l:=213) hc he hM (by decide) (by decide) (by omega)
      h224 hh (by decide +kernel) hn
  by_cases h238 : i ≤ 238
  · exact clear_block (l:=225) hc he hM (by decide) (by decide) (by omega)
      h238 hh (by decide +kernel) hn
  by_cases h278 : i ≤ 278
  · exact clear_block (l:=239) hc he hM (by decide) (by decide) (by omega)
      h278 hh (by decide +kernel) hn
  exact p94_20_stop (a:=279) hn (by omega) hh (by decide)

private theorem p94_20_cut_6_103 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 60) (hs : 45 ≤ s)
    (hj : 103 ≤ j) (hh : j ≤ 104) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=38) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(6:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h101 : i = 101
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h109 : i ≤ 109
  · exact clear_block (l:=104) hc he hM (by decide) (by decide) (by omega)
      h109 hh (by decide +kernel) hn
  by_cases h131 : i ≤ 131
  · exact clear_block (l:=110) hc he hM (by decide) (by decide) (by omega)
      h131 hh (by decide +kernel) hn
  by_cases h160 : i ≤ 160
  · exact clear_block (l:=132) hc he hM (by decide) (by decide) (by omega)
      h160 hh (by decide +kernel) hn
  by_cases h184 : i ≤ 184
  · exact clear_block (l:=161) hc he hM (by decide) (by decide) (by omega)
      h184 hh (by decide +kernel) hn
  by_cases h200 : i ≤ 200
  · exact clear_block (l:=185) hc he hM (by decide) (by decide) (by omega)
      h200 hh (by decide +kernel) hn
  by_cases h211 : i ≤ 211
  · exact clear_block (l:=201) hc he hM (by decide) (by decide) (by omega)
      h211 hh (by decide +kernel) hn
  by_cases h221 : i ≤ 221
  · exact clear_block (l:=212) hc he hM (by decide) (by decide) (by omega)
      h221 hh (by decide +kernel) hn
  by_cases h231 : i ≤ 231
  · exact clear_block (l:=222) hc he hM (by decide) (by decide) (by omega)
      h231 hh (by decide +kernel) hn
  by_cases h246 : i ≤ 246
  · exact clear_block (l:=232) hc he hM (by decide) (by decide) (by omega)
      h246 hh (by decide +kernel) hn
  exact p94_20_stop (a:=247) hn (by omega) hh (by decide)

private theorem p94_20_cut_6_105 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 60) (hs : 53 ≤ s)
    (hj : 105 ≤ j) (hh : j ≤ 106) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=42) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(6:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h101 : i = 101
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban (b:=6) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h112 : i ≤ 112
  · exact clear_block (l:=104) hc he hM (by decide) (by decide) (by omega)
      h112 hh (by decide +kernel) hn
  by_cases h141 : i ≤ 141
  · exact clear_block (l:=113) hc he hM (by decide) (by decide) (by omega)
      h141 hh (by decide +kernel) hn
  by_cases h173 : i ≤ 173
  · exact clear_block (l:=142) hc he hM (by decide) (by decide) (by omega)
      h173 hh (by decide +kernel) hn
  by_cases h196 : i ≤ 196
  · exact clear_block (l:=174) hc he hM (by decide) (by decide) (by omega)
      h196 hh (by decide +kernel) hn
  by_cases h212 : i ≤ 212
  · exact clear_block (l:=197) hc he hM (by decide) (by decide) (by omega)
      h212 hh (by decide +kernel) hn
  by_cases h224 : i ≤ 224
  · exact clear_block (l:=213) hc he hM (by decide) (by decide) (by omega)
      h224 hh (by decide +kernel) hn
  by_cases h235 : i ≤ 235
  · exact clear_block (l:=225) hc he hM (by decide) (by decide) (by omega)
      h235 hh (by decide +kernel) hn
  by_cases h251 : i ≤ 251
  · exact clear_block (l:=236) hc he hM (by decide) (by decide) (by omega)
      h251 hh (by decide +kernel) hn
  exact p94_20_stop (a:=252) hn (by omega) hh (by decide)

private theorem p94_20_cut_8_100 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s)
    (hj : 100 ≤ j) (hh : j ≤ 112) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  obtain ⟨he,hM⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h101 : i = 101
  · subst i
    exact ban (b:=8) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban (b:=8) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban (b:=8) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h104 : i = 104
  · subst i
    exact ban (b:=8) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h111 : i ≤ 111
  · exact clear_block (l:=105) hc he hM (by decide) (by decide) (by omega)
      h111 hh (by decide +kernel) hn
  by_cases h146 : i ≤ 146
  · exact clear_block (l:=112) hc he hM (by decide) (by decide) (by omega)
      h146 hh (by decide +kernel) hn
  by_cases h183 : i ≤ 183
  · exact clear_block (l:=147) hc he hM (by decide) (by decide) (by omega)
      h183 hh (by decide +kernel) hn
  by_cases h207 : i ≤ 207
  · exact clear_block (l:=184) hc he hM (by decide) (by decide) (by omega)
      h207 hh (by decide +kernel) hn
  by_cases h222 : i ≤ 222
  · exact clear_block (l:=208) hc he hM (by decide) (by decide) (by omega)
      h222 hh (by decide +kernel) hn
  by_cases h232 : i ≤ 232
  · exact clear_block (l:=223) hc he hM (by decide) (by decide) (by omega)
      h232 hh (by decide +kernel) hn
  by_cases h241 : i ≤ 241
  · exact clear_block (l:=233) hc he hM (by decide) (by decide) (by omega)
      h241 hh (by decide +kernel) hn
  by_cases h252 : i ≤ 252
  · exact clear_block (l:=242) hc he hM (by decide) (by decide) (by omega)
      h252 hh (by decide +kernel) hn
  by_cases h273 : i ≤ 273
  · exact clear_block (l:=253) hc he hM (by decide) (by decide) (by omega)
      h273 hh (by decide +kernel) hn
  exact p94_20_stop (a:=274) hn (by omega) hh (by decide)

private theorem p94_20_cut_8_113 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s)
    (hj : 113 ≤ j) (hh : j ≤ 113) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  obtain ⟨he,hM⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h101 : i = 101
  · subst i
    exact ban (b:=8) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h102 : i = 102
  · subst i
    exact ban (b:=8) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h103 : i = 103
  · subst i
    exact ban (b:=8) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h104 : i = 104
  · subst i
    exact ban (b:=8) hw hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases h123 : i ≤ 123
  · exact clear_block (l:=105) hc he hM (by decide) (by decide) (by omega)
      h123 hh (by decide +kernel) hn
  by_cases h176 : i ≤ 176
  · exact clear_block (l:=124) hc he hM (by decide) (by decide) (by omega)
      h176 hh (by decide +kernel) hn
  by_cases h215 : i ≤ 215
  · exact clear_block (l:=177) hc he hM (by decide) (by decide) (by omega)
      h215 hh (by decide +kernel) hn
  by_cases h239 : i ≤ 239
  · exact clear_block (l:=216) hc he hM (by decide) (by decide) (by omega)
      h239 hh (by decide +kernel) hn
  by_cases h259 : i ≤ 259
  · exact clear_block (l:=240) hc he hM (by decide) (by decide) (by omega)
      h259 hh (by decide +kernel) hn
  by_cases h316 : i ≤ 316
  · exact clear_block (l:=260) hc he hM (by decide) (by decide) (by omega)
      h316 hh (by decide +kernel) hn
  exact p94_20_stop (a:=317) hn (by omega) hh (by decide)

theorem past_69 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 17 ≤ s ∨ 8 ≤ s ∧ 2.7 ≤ m ∨ 2 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 70 ≤ j := by
  have h₀ := hj
  by_contra! h
  exact p94_20_cut_5_66 hp hc ha hs h₀ (by omega) hn

theorem past_71 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 18 ≤ s ∨ 9 ≤ s ∧ 2.7 ≤ m ∨ 2 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 72 ≤ j := by
  have h₀ : 70 ≤ j := by
    refine past_69 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_70 hp hc ha hs h₀ (by omega) hn

theorem past_75 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 20 ≤ s ∨ 10 ≤ s ∧ 2.7 ≤ m ∨ 3 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 76 ≤ j := by
  have h₀ : 72 ≤ j := by
    refine past_71 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_72 hp hc ha hs h₀ (by omega) hn

theorem past_81 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 23 ≤ s ∨ 13 ≤ s ∧ 2.7 ≤ m ∨ 6 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 82 ≤ j := by
  have h₀ : 76 ≤ j := by
    refine past_75 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_76 hp hc ha hs h₀ (by omega) hn

theorem past_83 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 23 ≤ s ∨ 13 ≤ s ∧ 2.7 ≤ m ∨ 6 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 84 ≤ j := by
  have h₀ : 82 ≤ j := by
    refine past_81 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_82 hp hc ha hs h₀ (by omega) hn

theorem past_87 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 27 ≤ s ∨ 16 ≤ s ∧ 2.7 ≤ m ∨ 9 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 88 ≤ j := by
  have h₀ : 84 ≤ j := by
    refine past_83 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_84 hp hc ha hs h₀ (by omega) hn

theorem past_89 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 27 ≤ s ∨ 17 ≤ s ∧ 2.7 ≤ m ∨ 9 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 90 ≤ j := by
  have h₀ : 88 ≤ j := by
    refine past_87 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_88 hp hc ha hs h₀ (by omega) hn

theorem past_91 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 29 ≤ s ∨ 18 ≤ s ∧ 2.7 ≤ m ∨ 10 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 92 ≤ j := by
  have h₀ : 90 ≤ j := by
    refine past_89 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_90 hp hc ha hs h₀ (by omega) hn

theorem past_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 30 ≤ s ∨ 20 ≤ s ∧ 2.7 ≤ m ∨ 11 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 94 ≤ j := by
  have h₀ : 92 ≤ j := by
    refine past_91 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_92 hp hc ha hs h₀ (by omega) hn

theorem past_95 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 34 ≤ s ∨ 23 ≤ s ∧ 2.7 ≤ m ∨ 14 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 96 ≤ j := by
  have h₀ : 94 ≤ j := by
    refine past_93 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_94 hp hc ha hs h₀ (by omega) hn

theorem past_97 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 35 ≤ s ∨ 24 ≤ s ∧ 2.7 ≤ m ∨ 15 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 98 ≤ j := by
  have h₀ : 96 ≤ j := by
    refine past_95 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_96 hp hc ha hs h₀ (by omega) hn

theorem past_99 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 40) (hs : 39 ≤ s ∨ 27 ≤ s ∧ 2.7 ≤ m ∨ 18 ≤ s ∧ 3.65 ≤ m)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 100 ≤ j := by
  have h₀ : 98 ≤ j := by
    refine past_97 hp hc ha ?_ hj hn
    rcases hs with h|⟨h,hm⟩|⟨h,hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,hm⟩)
    exact Or.inr (Or.inr ⟨by omega,hm⟩)
  by_contra! h
  exact p94_20_cut_5_98 hp hc ha hs h₀ (by omega) hn

theorem past_100 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 60) (hs : 40 ≤ s)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 101 ≤ j := by
  have h₀ := over_230 hp hc (by omega) hj hn
  by_contra! h
  exact p94_20_cut_6_93 hp hc ha hs h₀ (by omega) hn

theorem past_101 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 60) (hs : 40 ≤ s)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 102 ≤ j := by
  have h₀ : 101 ≤ j := by
    refine past_100 hp hc ha ?_ hj hn
    omega
  by_contra! h
  exact p94_20_cut_6_101 hp hc ha hs h₀ (by omega) hn

theorem past_102 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 60) (hs : 44 ≤ s)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 103 ≤ j := by
  have h₀ : 102 ≤ j := by
    refine past_101 hp hc ha ?_ hj hn
    omega
  by_contra! h
  exact p94_20_cut_6_102 hp hc ha hs h₀ (by omega) hn

theorem past_104 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 60) (hs : 45 ≤ s)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 105 ≤ j := by
  have h₀ : 103 ≤ j := by
    refine past_102 hp hc ha ?_ hj hn
    omega
  by_contra! h
  exact p94_20_cut_6_103 hp hc ha hs h₀ (by omega) hn

theorem past_106 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ha : s < 60) (hs : 53 ≤ s)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 107 ≤ j := by
  have h₀ : 105 ≤ j := by
    refine past_104 hp hc ha ?_ hj hn
    omega
  by_contra! h
  exact p94_20_cut_6_105 hp hc ha hs h₀ (by omega) hn

theorem past_112 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 113 ≤ j := by
  have h₀ : 100 ≤ j := by
    have hd := at_least_startJ hp hc (by omega) hj hn
    unfold startJ at hd
    split_ifs at hd <;> omega
  by_contra! h
  exact p94_20_cut_8_100 hp hc hs h₀ (by omega) hn

theorem past_113 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s)
    (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) : 114 ≤ j := by
  have h₀ : 113 ≤ j := by
    refine past_112 hp hc ?_ hj hn
    omega
  by_contra! h
  exact p94_20_cut_8_113 hp hc hs h₀ (by omega) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Aligned
end
end
