/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterRankBase

@[expose] public section

/-! ### V14OuterRankAdvance -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Ranking
/- A monotone pair of affine functions bounds the minimum gap over all rows.
   This avoids repeating a neighboring-bin search for the increment claims. -/
def travel (r : Entry) := r.rl / (Den*1000)

def progress (r : Entry) : Bool :=
  decide (6310000+450*(r.index+1) ≤ (2100+r.first)*2000) &&
  decide (6060000+700*(r.index+1) ≤ (2100+r.first)*2000) &&
  (if 159 ≤ r.index ∧ r.index ≤ 800 then
    decide ((2101+r.last)*2000+20000 < 6310000+450*r.index+36*travel r) else true) &&
  (if 799 ≤ r.index ∧ r.index ≤ 1920 then
    decide ((2101+r.last)*2000+230000 < 6060000+700*r.index+56*travel r ∧ r.lh < r.rl)
    else true)

def Improved (x : State) : Prop :=
  (6.31+0.036*x.c ≤ x.g ∧ 6.06+0.056*x.c ≤ x.g) ∧
  (x.c ∈ Icc (2:ℝ) 10 → x.g+0.02 < 6.31+0.036*(x.c+x.R)) ∧
  (x.c ∈ Icc (10:ℝ) 24 → x.g+0.23 < 6.06+0.056*(x.c+x.R) ∧ x.L < x.R)

variable {r : Entry} {x y : State}

theorem covered_gap (hr : r.covers x) :
    (2100+(r.first:ℝ))*2000 ≤ 1000000*x.g ∧
    1000000*x.g ≤ (2101+(r.last:ℝ))*2000 ∧
    1000*(travel r:ℝ) ≤ 1000000*x.R := by
  obtain ⟨_,_,h₁,h₂,_,_,_,_,_,h₃,_⟩ := hr
  have h₄ : Den*(1000*travel r) ≤ r.rl := by
    rw [←Nat.mul_assoc,Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have ht := (lower h₄).trans h₃
  have h₀ : (Den:ℝ) ≠ 0 := by unfold Den;positivity
  simp only [Entry.box,read,Nat.cast_mul,Nat.cast_add,mul_div_cancel_left₀ _ h₀] at h₁ h₂
  norm_num [read] at h₁ h₂ ht
  exact ⟨h₁,h₂,ht⟩

theorem improved (hr : r.covers x) (hp : progress r = true) : Improved x := by
  obtain ⟨h₁,h₂,h₃⟩ := covered_gap hr
  simp only [progress,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hl,hu⟩,ha⟩,hb⟩ := hp
  have hl' : 6310000+450*((r.index:ℝ)+1) ≤ (2100+(r.first:ℝ))*2000 := by exact_mod_cast hl
  have hu' : 6060000+700*((r.index:ℝ)+1) ≤ (2100+(r.first:ℝ))*2000 := by exact_mod_cast hu
  refine ⟨⟨by linarith only [hl',hr.2.1,h₁],by linarith only [hu',hr.2.1,h₁]⟩,?_,?_⟩
  · intro hx
    have ht : 159 ≤ (r.index:ℝ) ∧ (r.index:ℝ) ≤ 800 := by
      constructor <;> linarith only [hr.1,hr.2.1,hx.1,hx.2]
    rw [if_pos (by exact_mod_cast ht : 159 ≤ r.index ∧ r.index ≤ 800),decide_eq_true_eq] at ha
    have hm : (2101+(r.last:ℝ))*2000+20000 < 6310000+450*(r.index:ℝ)+36*(travel r:ℝ) :=
      by exact_mod_cast ha
    linarith only [hm,hr.1,h₂,h₃]
  intro hx
  have ht : 799 ≤ (r.index:ℝ) ∧ (r.index:ℝ) ≤ 1920 := by
    constructor <;> linarith only [hr.1,hr.2.1,hx.1,hx.2]
  rw [if_pos (by exact_mod_cast ht : 799 ≤ r.index ∧ r.index ≤ 1920),decide_eq_true_eq] at hb
  have hm : (2101+(r.last:ℝ))*2000+230000 < 6060000+700*(r.index:ℝ)+56*(travel r:ℝ) :=
    by exact_mod_cast hb.1
  refine ⟨by linarith only [hm,hr.1,h₂,h₃],?_⟩
  have hj : read Den r.lh < read Den r.rl :=
    div_lt_div_of_pos_right (by exact_mod_cast hb.2) (by unfold Den;positivity)
  obtain ⟨_,_,_,_,_,_,_,_,ht₁,ht₂,_⟩ := hr
  have hv := lt_of_le_of_lt ht₁ (lt_of_lt_of_le hj ht₂)
  linarith only [hv]

theorem improved_next (hx : Improved x) (hy : Improved y) (hn : y.c = x.c+x.R) :
    (x.c ∈ Icc (2:ℝ) 24 → x.g+0.02 < y.g) ∧
    (x.c ∈ Icc (10:ℝ) 24 → x.g+0.23 < y.g ∧ x.L < x.R) := by
  have hh (hc : x.c ∈ Icc (10:ℝ) 24) : x.g+0.23 < y.g ∧ x.L < x.R := by
    obtain ⟨hl,hr⟩ := hx.2.2 hc
    rw [←hn] at hl
    exact ⟨hl.trans_le hy.1.2,hr⟩
  refine ⟨fun hc => ?_,hh⟩
  by_cases he : x.c ≤ 10
  · have hm := hx.2.1 ⟨hc.1,he⟩
    rw [←hn] at hm
    exact hm.trans_le hy.1.1
  linarith only [(hh ⟨le_of_not_ge he,hc.2⟩).1]
end Ranking

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterRankMesh -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Ranking
variable {x y : ℝ} {k n : ℕ} {r : Entry} {a : State}

theorem bin (hn : 0 < n) (hx : 0 ≤ x) (hy : x ≤ n) :
    ∃ i : ℕ, i < n ∧ (i:ℝ) ≤ x ∧ x ≤ i+1 := by
  rcases hy.eq_or_lt with he|he
  · refine ⟨n-1,by omega,?_,?_⟩ <;>
      rw [he,Nat.cast_sub hn,Nat.cast_one] <;> linarith
  exact ⟨⌊x⌋₊,Nat.floor_lt hx |>.mpr he,Nat.floor_le hx,(Nat.lt_floor_add_one _).le⟩

theorem source_bin (hx : x ∈ Icc (0:ℝ) 34.5) :
    ∃ i m : ℕ, i < 2760 ∧ m < 5 ∧ 5*(i:ℝ)+m ≤ 400*x ∧ 400*x ≤ 5*(i:ℝ)+m+1 := by
  obtain ⟨i,hi,hl,hr⟩ := bin (by decide : 0 < 2760)
    (show 0 ≤ 80*x by linarith only [hx.1]) (by norm_num;linarith only [hx.2])
  obtain ⟨m,hm,h₁,h₂⟩ := bin (by decide : 0 < 5)
    (show 0 ≤ 400*x-5*i by linarith only [hl]) (by norm_num;linarith only [hr])
  exact ⟨i,m,hi,hm,by linarith only [h₁],by linarith only [h₂]⟩

theorem gap_bin (hx : x ∈ Icc (4.2:ℝ) 12.1) :
    ∃ i : ℕ, i < 3950 ∧ 2100+(i:ℝ) ≤ 500*x ∧ 500*x ≤ 2101+(i:ℝ) := by
  obtain ⟨i,hi,hl,hr⟩ := bin (by decide : 0 < 3950)
    (show 0 ≤ 500*x-2100 by linarith only [hx.1]) (by norm_num;linarith only [hx.2])
  exact ⟨i,hi,by linarith only [hl],by linarith only [hr]⟩

theorem offset_bin {l h : ℝ} (hx : x ∈ Icc l h) (hn : 0 < n) :
    ∃ i : ℕ, i < n ∧ l+i*(h-l)/n ≤ x ∧ x ≤ l+((i:ℝ)+1)*(h-l)/n := by
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn
  rcases (hx.1.trans hx.2).eq_or_lt with he|he
  · refine ⟨0,hn,?_,?_⟩ <;> rw [he,sub_self] <;>
      simp only [mul_zero,zero_div,add_zero] <;> linarith only [hx.1,hx.2,he]
  have hh := sub_pos.mpr he
  obtain ⟨i,hi,hl,hr⟩ := bin hn (show 0 ≤ (x-l)*n/(h-l) from
    div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) h₀.le) hh.le)
    ((div_le_iff₀ hh).mpr (by linarith only [mul_le_mul_of_nonneg_right hx.2 h₀.le]))
  rw [le_div_iff₀ hh] at hl
  rw [div_le_iff₀ hh] at hr
  refine ⟨i,hi,?_,?_⟩
  · rw [←le_sub_iff_add_le',div_le_iff₀ h₀]
    exact hl
  rw [←sub_le_iff_le_add',le_div_iff₀ h₀]
  exact hr

theorem final_bin (m i : ℕ) (hm : m < 5)
    (hl : 5*(r.index:ℝ)+m ≤ 400*a.c) (hr : 400*a.c ≤ 5*(r.index:ℝ)+m+1)
    (hi : i ∈ Icc r.first r.last)
    (hg : 2100+(i:ℝ) ≤ 500*a.g) (hg' : 500*a.g ≤ 2101+(i:ℝ))
    (he : 1000000*(a.e+1) ∈ Icc (read Den r.el) (read Den r.eh))
    (hd : 1000000*a.dr ∈ Icc (read Den r.dl) (read Den r.dh))
    (hL : 1000000*a.L ≤ read Den r.lh)
    (hR : 1000000*a.R ∈ Icc (read Den r.rl) (read Den r.rh)) :
    r.covers a := by
  have h₀ : (m:ℝ)+1 ≤ 5 := by exact_mod_cast hm
  have h₁ : (r.first:ℝ) ≤ i := by exact_mod_cast hi.1
  have h₂ : (i:ℝ) ≤ r.last := by exact_mod_cast hi.2
  have h₃ : (Den:ℝ) ≠ 0 := by unfold Den;positivity
  refine ⟨by linarith only [hl,Nat.cast_nonneg (α:=ℝ) m],by linarith only [hr,h₀],
    ?_,?_,he.1,he.2,hd.1,hd.2,hL,hR.1,hR.2⟩
  · simp only [Entry.box,read,Nat.cast_mul,Nat.cast_add,mul_div_cancel_left₀ _ h₃]
    norm_num
    linarith only [h₁,hg]
  simp only [Entry.box,read,Nat.cast_mul,Nat.cast_add,mul_div_cancel_left₀ _ h₃]
  norm_num
  linarith only [h₂,hg']
end Ranking

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterRankRules -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Ranking
def qs0 : Query := ⟨0,5000,⟨6400001,6629999,960001,1079999,1,19999999,8349999,1,19999999⟩⟩
def qs1 : Query := ⟨5000,10000,⟨6500001,6769999,990001,1119999,1,19999999,8349999,1,19999999⟩⟩
def qs2 : Query := ⟨10000,15000,⟨6660001,7009999,1010001,1139999,1,19999999,8349999,1,19999999⟩⟩
def qs3 : Query := ⟨15000,20000,⟨6890001,7309999,1010001,1159999,1,19999999,8349999,1,19999999⟩⟩
def qs4 : Query := ⟨20000,25000,⟨7190001,7669999,1010001,1229999,3470001,3769999,8349999,1,19999999⟩⟩
def qs5 : Query := ⟨25000,30000,⟨7500001,8019999,1000001,1229999,1,19999999,8349999,1,19999999⟩⟩
def qs6 : Query := ⟨30000,34500,⟨7850001,8369999,980001,1239999,3470001,4149999,8349999,5800001,19999999⟩⟩
def qlong : Query := ⟨23500,34500,⟨1,14999999,10001,1989999,3470001,4149999,8349999,5600001,19999999⟩⟩
def qshort : Query := ⟨23500,32470,⟨1,14999999,10001,1989999,1,19999999,8349999,5600001,10059999⟩⟩
def qbroad : Query := ⟨31460,32560,⟨7850001,14999999,10001,1989999,1,19999999,8349999,1,19999999⟩⟩
def qnarrow : Query := ⟨24060,24280,⟨1,14999999,10001,1989999,3585001,3734999,8349999,7600001,8019999⟩⟩
def qpair : Query := ⟨27550,32360,⟨7690001,8180000,10001,1989999,3677001,4044999,8349999,1,19999999⟩⟩
def qcore : Query := ⟨31590,32360,⟨7970001,8180000,10001,1989999,3819001,4044999,8349999,1,19999999⟩⟩
def qpin : Query := ⟨31900,32040,⟨7990001,8152999,10001,1989999,3819001,4028999,8349999,1,19999999⟩⟩

def rules : List Query := [qs0,qs1,qs2,qs3,qs4,qs5,qs6,qlong,qshort,qbroad,qnarrow,qpair,qcore,qpin]

def tested (r : Entry) := rules.all fun q => q.test r

def Placed (x : State) := ∃ r : Entry, r.covers x ∧ tested r = true

variable {x : State}

theorem Placed.answer (hx : Placed x) (q : Query) (hq : q ∈ rules) (h : q.support x) :
    Fit x 1 q.box := by
  obtain ⟨r,hr,ht⟩ := hx
  exact Query.obtain_fit (List.all_eq_true.mp ht q hq) hr h

theorem Placed.s0 (hx : Placed x) (hc : x.c ∈ Icc (0:ℝ) 5) :
    6.4 < x.g ∧ x.g < 6.63 ∧ (-0.04) < x.e ∧ x.e < 0.08 ∧ x.L < 8.35 := by
  have hq : qs0 ∈ rules := by simp [rules]
  have h := hx.answer qs0 hq (by unfold Query.support qs0; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs0] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Placed.s1 (hx : Placed x) (hc : x.c ∈ Icc (5:ℝ) 10) :
    6.5 < x.g ∧ x.g < 6.77 ∧ (-0.01) < x.e ∧ x.e < 0.12 ∧ x.L < 8.35 := by
  have hq : qs1 ∈ rules := by simp [rules]
  have h := hx.answer qs1 hq (by unfold Query.support qs1; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs1] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Placed.s2 (hx : Placed x) (hc : x.c ∈ Icc (10:ℝ) 15) :
    6.66 < x.g ∧ x.g < 7.01 ∧ 0.01 < x.e ∧ x.e < 0.14 ∧ x.L < 8.35 := by
  have hq : qs2 ∈ rules := by simp [rules]
  have h := hx.answer qs2 hq (by unfold Query.support qs2; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs2] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Placed.s3 (hx : Placed x) (hc : x.c ∈ Icc (15:ℝ) 20) :
    6.89 < x.g ∧ x.g < 7.31 ∧ 0.01 < x.e ∧ x.e < 0.16 ∧ x.L < 8.35 := by
  have hq : qs3 ∈ rules := by simp [rules]
  have h := hx.answer qs3 hq (by unfold Query.support qs3; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs3] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Placed.s4 (hx : Placed x) (hc : x.c ∈ Icc (20:ℝ) 25) :
    7.19 < x.g ∧ x.g < 7.67 ∧ 0.01 < x.e ∧ x.e < 0.23 ∧ 3.47 < x.dr ∧ x.dr < 3.77 ∧ x.L < 8.35 := by
  have hq : qs4 ∈ rules := by simp [rules]
  have h := hx.answer qs4 hq (by unfold Query.support qs4; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs4] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

theorem Placed.s5 (hx : Placed x) (hc : x.c ∈ Icc (25:ℝ) 30) :
    7.5 < x.g ∧ x.g < 8.02 ∧ 0 < x.e ∧ x.e < 0.23 ∧ x.L < 8.35 := by
  have hq : qs5 ∈ rules := by simp [rules]
  have h := hx.answer qs5 hq (by unfold Query.support qs5; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs5] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Placed.s6 (hx : Placed x) (hc : x.c ∈ Icc (30:ℝ) 34.5) :
    7.85 < x.g ∧ x.g < 8.37 ∧ (-0.02) < x.e ∧ x.e < 0.24 ∧ 3.47 < x.dr ∧ x.dr < 4.15 ∧ x.L < 8.35 ∧ 5.8 < x.R := by
  have hq : qs6 ∈ rules := by simp [rules]
  have h := hx.answer qs6 hq (by unfold Query.support qs6; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs6] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇],
    by linarith only [h₈]⟩

theorem Placed.long (hx : Placed x) (hc : x.c ∈ Icc (23.5:ℝ) 34.5) :
    3.47 < x.dr ∧ x.dr < 4.15 ∧ x.L < 8.35 ∧ 5.6 < x.R := by
  have hq : qlong ∈ rules := by simp [rules]
  have h := hx.answer qlong hq (by unfold Query.support qlong; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qlong] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇],
    by linarith only [h₈]⟩

theorem Placed.short (hx : Placed x) (hc : x.c ∈ Icc (23.5:ℝ) 32.47) :
    x.L < 8.35 ∧ 5.6 < x.R ∧ x.R < 10.06 := by
  have hq : qshort ∈ rules := by simp [rules]
  have h := hx.answer qshort hq (by unfold Query.support qshort; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qshort] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₇],
    by linarith only [h₈],
    by linarith only [h₉]⟩

theorem Placed.broad (hx : Placed x) (hc : x.c ∈ Icc (31.46:ℝ) 32.56) :
    7.85 < x.g ∧ x.L < 8.35 := by
  have hq : qbroad ∈ rules := by simp [rules]
  have h := hx.answer qbroad hq (by unfold Query.support qbroad; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qbroad] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₇]⟩

theorem Placed.narrow (hx : Placed x) (hc : x.c ∈ Icc (24.06:ℝ) 24.28) :
    3.585 < x.dr ∧ x.dr < 3.735 ∧ x.L < 8.35 ∧ 7.6 < x.R ∧ x.R < 8.02 := by
  have hq : qnarrow ∈ rules := by simp [rules]
  have h := hx.answer qnarrow hq (by unfold Query.support qnarrow; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qnarrow] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇],
    by linarith only [h₈],
    by linarith only [h₉]⟩

theorem Placed.pair (hx : Placed x) (hc : x.c ∈ Icc (27.55:ℝ) 32.36) :
    7.69 < x.g ∧ x.g ≤ 8.18 ∧ 3.677 < x.dr ∧ x.dr < 4.045 ∧ x.L < 8.35 := by
  have hq : qpair ∈ rules := by simp [rules]
  have h := hx.answer qpair hq (by unfold Query.support qpair; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qpair] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

theorem Placed.core (hx : Placed x) (hc : x.c ∈ Icc (31.59:ℝ) 32.36) :
    7.97 < x.g ∧ x.g ≤ 8.18 ∧ 3.819 < x.dr ∧ x.dr < 4.045 ∧ x.L < 8.35 := by
  have hq : qcore ∈ rules := by simp [rules]
  have h := hx.answer qcore hq (by unfold Query.support qcore; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qcore] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

theorem Placed.pin (hx : Placed x) (hc : x.c ∈ Icc (31.9:ℝ) 32.04) :
    7.99 < x.g ∧ x.g < 8.153 ∧ 3.819 < x.dr ∧ x.dr < 4.029 ∧ x.L < 8.35 := by
  have hq : qpin ∈ rules := by simp [rules]
  have h := hx.answer qpin hq (by unfold Query.support qpin; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qpin] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩
end Ranking

end Wits.Gaussian.V14.Outer
end
end
