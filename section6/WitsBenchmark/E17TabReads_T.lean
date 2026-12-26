/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP60Shore_T
public import WitsBenchmark.CP63Physical_T

@[expose] public section

/-! E.17, replacement table: the facts that the later proof reads from the retained table.

`Reads x` contains no table. It is the conjunction of everything that the users of
`actualRetained` use, so it is the weakest premise for which they can be proved. Every list of
entries that passes the Boolean tests `Passes` implies `Reads`; in particular the published table. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Ranking
open InnerPaper.Near InnerPaper.Near.TrialGrid
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {x : State}

/-- The answers to the fourteen queries of `rules`. -/
def Asked (x : State) : Prop := ∀ q ∈ rules, q.support x → Fit x 1 q.box

theorem Placed.asked (h : Placed x) : Asked x := fun q hq hs => h.answer q hq hs

theorem Asked.s0 (hx : Asked x) (hc : x.c ∈ Icc (0:ℝ) 5) :
    6.4 < x.g ∧ x.g < 6.63 ∧ (-0.04) < x.e ∧ x.e < 0.08 ∧ x.L < 8.35 := by
  have hq : qs0 ∈ rules := by simp [rules]
  have h := hx qs0 hq (by unfold Query.support qs0; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs0] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Asked.s1 (hx : Asked x) (hc : x.c ∈ Icc (5:ℝ) 10) :
    6.5 < x.g ∧ x.g < 6.77 ∧ (-0.01) < x.e ∧ x.e < 0.12 ∧ x.L < 8.35 := by
  have hq : qs1 ∈ rules := by simp [rules]
  have h := hx qs1 hq (by unfold Query.support qs1; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs1] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Asked.s2 (hx : Asked x) (hc : x.c ∈ Icc (10:ℝ) 15) :
    6.66 < x.g ∧ x.g < 7.01 ∧ 0.01 < x.e ∧ x.e < 0.14 ∧ x.L < 8.35 := by
  have hq : qs2 ∈ rules := by simp [rules]
  have h := hx qs2 hq (by unfold Query.support qs2; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs2] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Asked.s3 (hx : Asked x) (hc : x.c ∈ Icc (15:ℝ) 20) :
    6.89 < x.g ∧ x.g < 7.31 ∧ 0.01 < x.e ∧ x.e < 0.16 ∧ x.L < 8.35 := by
  have hq : qs3 ∈ rules := by simp [rules]
  have h := hx qs3 hq (by unfold Query.support qs3; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs3] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Asked.s4 (hx : Asked x) (hc : x.c ∈ Icc (20:ℝ) 25) :
    7.19 < x.g ∧ x.g < 7.67 ∧ 0.01 < x.e ∧ x.e < 0.23 ∧ 3.47 < x.dr ∧ x.dr < 3.77 ∧ x.L < 8.35 := by
  have hq : qs4 ∈ rules := by simp [rules]
  have h := hx qs4 hq (by unfold Query.support qs4; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs4] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

theorem Asked.s5 (hx : Asked x) (hc : x.c ∈ Icc (25:ℝ) 30) :
    7.5 < x.g ∧ x.g < 8.02 ∧ 0 < x.e ∧ x.e < 0.23 ∧ x.L < 8.35 := by
  have hq : qs5 ∈ rules := by simp [rules]
  have h := hx qs5 hq (by unfold Query.support qs5; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qs5] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₃],
    by linarith only [h₄],
    by linarith only [h₇]⟩

theorem Asked.s6 (hx : Asked x) (hc : x.c ∈ Icc (30:ℝ) 34.5) :
    7.85 < x.g ∧ x.g < 8.37 ∧ (-0.02) < x.e ∧ x.e < 0.24 ∧ 3.47 < x.dr ∧ x.dr < 4.15 ∧ x.L < 8.35 ∧ 5.8 < x.R := by
  have hq : qs6 ∈ rules := by simp [rules]
  have h := hx qs6 hq (by unfold Query.support qs6; norm_num; constructor <;> linarith only [hc.1,hc.2])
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

theorem Asked.long (hx : Asked x) (hc : x.c ∈ Icc (23.5:ℝ) 34.5) :
    3.47 < x.dr ∧ x.dr < 4.15 ∧ x.L < 8.35 ∧ 5.6 < x.R := by
  have hq : qlong ∈ rules := by simp [rules]
  have h := hx qlong hq (by unfold Query.support qlong; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qlong] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇],
    by linarith only [h₈]⟩

theorem Asked.short (hx : Asked x) (hc : x.c ∈ Icc (23.5:ℝ) 32.47) :
    x.L < 8.35 ∧ 5.6 < x.R ∧ x.R < 10.06 := by
  have hq : qshort ∈ rules := by simp [rules]
  have h := hx qshort hq (by unfold Query.support qshort; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qshort] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₇],
    by linarith only [h₈],
    by linarith only [h₉]⟩

theorem Asked.broad (hx : Asked x) (hc : x.c ∈ Icc (31.46:ℝ) 32.56) :
    7.85 < x.g ∧ x.L < 8.35 := by
  have hq : qbroad ∈ rules := by simp [rules]
  have h := hx qbroad hq (by unfold Query.support qbroad; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qbroad] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₇]⟩

theorem Asked.narrow (hx : Asked x) (hc : x.c ∈ Icc (24.06:ℝ) 24.28) :
    3.585 < x.dr ∧ x.dr < 3.735 ∧ x.L < 8.35 ∧ 7.6 < x.R ∧ x.R < 8.02 := by
  have hq : qnarrow ∈ rules := by simp [rules]
  have h := hx qnarrow hq (by unfold Query.support qnarrow; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qnarrow] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇],
    by linarith only [h₈],
    by linarith only [h₉]⟩

theorem Asked.pair (hx : Asked x) (hc : x.c ∈ Icc (27.55:ℝ) 32.36) :
    7.69 < x.g ∧ x.g ≤ 8.18 ∧ 3.677 < x.dr ∧ x.dr < 4.045 ∧ x.L < 8.35 := by
  have hq : qpair ∈ rules := by simp [rules]
  have h := hx qpair hq (by unfold Query.support qpair; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qpair] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

theorem Asked.core (hx : Asked x) (hc : x.c ∈ Icc (31.59:ℝ) 32.36) :
    7.97 < x.g ∧ x.g ≤ 8.18 ∧ 3.819 < x.dr ∧ x.dr < 4.045 ∧ x.L < 8.35 := by
  have hq : qcore ∈ rules := by simp [rules]
  have h := hx qcore hq (by unfold Query.support qcore; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qcore] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

theorem Asked.pin (hx : Asked x) (hc : x.c ∈ Icc (31.9:ℝ) 32.04) :
    7.99 < x.g ∧ x.g < 8.153 ∧ 3.819 < x.dr ∧ x.dr < 4.029 ∧ x.L < 8.35 := by
  have hq : qpin ∈ rules := by simp [rules]
  have h := hx qpin hq (by unfold Query.support qpin; norm_num; constructor <;> linarith only [hc.1,hc.2])
  norm_num [Fit,read,qpin] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨by linarith only [h₁],
    by linarith only [h₂],
    by linarith only [h₅],
    by linarith only [h₆],
    by linarith only [h₇]⟩

/-- What the later proof reads from the retained table at one cut. -/
structure Reads (x : State) : Prop where
  bounds : Asked x
  improved : Improved x
  span : x.c ∈ Icc (3.294:ℝ) 3.295 → x.L ≤ 6.695 ∧ 6.568 ≤ x.R ∧ x.R ≤ 6.766
  nearest : x.c < 5.4 → 2*x.c ≤ x.L → x.c ≤ 3.348
  band : ∀ u : Travel.Band, u ∈ Travel.bands → (u.lo ≤ 1000*x.c ∧ 1000*x.c ≤ u.hi) →
    Travel.Measurement u x
  center : x.c ≤ 3.348 → 3.1999 ≤ x.dr ∧ x.dr ≤ 3.311 - 0.0074*x.c ∧ x.L ≤ 6.74
  extra : ∀ u : Query, u ∈ Travel.extra → u.support x → Fit x 1 u.box
  width : x.c ∈ Icc (31.59:ℝ) 32.36 → x.L ≤ 8.04 ∧ x.g ∈ Icc (7.97:ℝ) 8.18

theorem Reads.width_at {a r c m n : ℝ} (h : Reads (atCut a r c m n)) (ha : a ∈ Icc (31.59:ℝ) 32.36) :
    a-r ≤ 8.04 ∧ n-m ∈ Icc (7.97:ℝ) 8.18 := h.width ha

/-! ### One row: the reading lemmas of the consumers, for an entry that passes its test -/

theorem Entry.covers.span {r : Entry} (hh : r.covers x) (he : central_span r = true) (hc : x.c ∈ Icc (3.294:ℝ) 3.295) :
    x.L ≤ 6.695 ∧ 6.568 ≤ x.R ∧ x.R ≤ 6.766 := by
  have hb : (r.index:ℝ) < 264 := by linarith only [hh.1,hc.2]
  have ha : (262:ℝ) < r.index := by linarith only [hh.2.1,hc.1]
  have h₁ : r.index < 264 := by exact_mod_cast hb
  have h₀ : 262 < r.index := by exact_mod_cast ha
  rw [central_span,if_pos (show r.index = 263 by omega),decide_eq_true_eq] at he
  obtain ⟨_,_,_,_,_,_,hl,hs,hu⟩ := hh.2.2
  have hl' := hl.trans (Outer.Ranking.upper he.1)
  have hs' := (Outer.Ranking.lower he.2.1).trans hs
  have hu' := hu.trans (Outer.Ranking.upper he.2.2)
  norm_num [Outer.Ranking.read] at hl' hs' hu'
  exact ⟨by linarith only [hl'],by linarith only [hs'],by linarith only [hu']⟩

theorem Entry.covers.nearest {r : Entry} (hh : r.covers x) (hc : nearestTest r = true)
    (hl : 2*x.c ≤ x.L) : x.c ≤ 3.348 := by
  have h₀ := hh.1
  have h₁ := hh.2.1
  have h₂ : 1000000*x.L ≤ Outer.Ranking.read Outer.Ranking.Den r.lh := hh.2.2.2.2.2.2.2.2.1
  simp only [nearestTest,decide_eq_true_eq] at hc
  rcases hc with hc|hc|hc
  · have hv : (r.index:ℝ) ≤ 266 := by exact_mod_cast hc
    linarith only [hv,h₁]
  · have hv := h₂.trans (Outer.Ranking.upper hc)
    norm_num [Outer.Ranking.read] at hv
    linarith only [hv,hl]
  have hv : Outer.Ranking.read Outer.Ranking.Den r.lh < (r.index:ℝ)*25000 := by
    rw [Outer.Ranking.read,div_lt_iff₀ (by unfold Outer.Ranking.Den;positivity),mul_comm _ (Outer.Ranking.Den:ℝ)]
    exact_mod_cast hc
  linarith only [hv,h₂,h₀,hl]

theorem Entry.covers.measure {r : Entry} {s : State} (hh : r.covers s) (ha : Travel.checkAll r = true)
    (u : Travel.Band) (hu : u ∈ Travel.bands) (hc : u.lo ≤ 1000*s.c ∧ 1000*s.c ≤ u.hi) : Travel.Measurement u s := by
  rw [Travel.checkAll,Bool.and_eq_true] at ha
  have hn := ha.2
  have he := List.all_eq_true.mp hn u hu
  have h₀ := hh.1
  have h₁ := hh.2.1
  have hp : (u.lo:ℝ)*80 ≤ 1000*((r.index:ℝ)+1) ∧ 1000*(r.index:ℝ) ≤ (u.hi:ℝ)*80 := by
    constructor <;> linarith only [hc.1,hc.2,h₀,h₁]
  change Travel.check u r = true at he
  rw [Travel.check,if_pos (show u.lo*80 ≤ 1000*(r.index+1) ∧
    1000*r.index ≤ u.hi*80 by exact_mod_cast hp),decide_eq_true_eq] at he
  obtain ⟨hl,hh',hd,hd',hg,hg'⟩ := he
  obtain ⟨hlg,hug,_⟩ := covered_gap hh
  obtain ⟨_,_,_,_,h₄,h₅,_,_,_,h₉,h₁₀⟩ := hh
  have hrl := (Outer.Ranking.lower hl).trans h₉
  have hrh := h₁₀.trans (Outer.Ranking.upper hh')
  norm_num [Outer.Ranking.read] at hrl hrh
  have h₆ : (r.el:ℝ) ≤ (1000000*(s.e+1))*Outer.Ranking.Den :=
    (div_le_iff₀ Travel.den_pos).mp h₄
  have h₇ : 1000000*(s.e+1)*Outer.Ranking.Den ≤ (r.eh:ℝ) :=
    (le_div_iff₀ Travel.den_pos).mp h₅
  have hc₁ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) u.db)
  have hc₂ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) u.dd)
  have ho := (Nat.cast_le (α:=ℝ)).mpr hd
  have ho' := (Nat.cast_le (α:=ℝ)).mpr hd'
  have hp := (Nat.cast_le (α:=ℝ)).mpr hg
  have hp' := (Nat.cast_le (α:=ℝ)).mpr hg'
  push_cast at ho ho' hp hp'
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [hrl]
  · linarith only [hrh]
  · apply (mul_le_mul_iff_of_pos_right Travel.den_pos).mp
    linarith only [ho,h₆,mul_le_mul_of_nonneg_right hc₁ Travel.den_pos.le,
      mul_le_mul_of_nonneg_right hlg Travel.den_pos.le]
  · apply (mul_le_mul_iff_of_pos_right Travel.den_pos).mp
    linarith only [ho',h₇,mul_le_mul_of_nonneg_right hc₂ Travel.den_pos.le,
      mul_le_mul_of_nonneg_right hug Travel.den_pos.le]
  · linarith only [hp,hlg,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) u.gb)]
  linarith only [hp',hug,mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) u.gd)]

theorem Entry.covers.center {r : Entry} {s : State} (hh : r.covers s) (ha : Travel.checkAll r = true) (hp : s.c ≤ 3.348) :
    3.1999 ≤ s.dr ∧ s.dr ≤ 3.311 - 0.0074*s.c ∧ s.L ≤ 6.74 := by
  rw [Travel.checkAll,Bool.and_eq_true] at ha
  have hn := ha.1
  have h₀ := hh.1
  have h₁ := hh.2.1
  have hi : r.index ≤ 267 := by
    have hv : (r.index:ℝ) < 268 := by linarith only [hp,h₀]
    have : r.index < 268 := by exact_mod_cast hv
    omega
  rw [Travel.initial,if_pos hi,decide_eq_true_eq] at hn
  obtain ⟨_,_,_,_,_,_,hl,hu,hv,_⟩ := hh
  have hl₁ := (Outer.Ranking.lower hn.1).trans hl
  have hl₂ := hv.trans (Outer.Ranking.upper hn.2.2)
  norm_num [Outer.Ranking.read] at hl₁ hl₂
  refine ⟨by linarith only [hl₁],?_,by linarith only [hl₂]⟩
  have hd : 1000000*s.dr*Outer.Ranking.Den ≤ (r.dh:ℝ) := (le_div_iff₀ Travel.den_pos).mp hu
  have he := (Nat.cast_le (α:=ℝ)).mpr hn.2.1
  push_cast at he
  apply (mul_le_mul_iff_of_pos_right Travel.den_pos).mp
  linarith only [hd,he,mul_le_mul_of_nonneg_right h₁ Travel.den_pos.le]

theorem Entry.covers.width {r : Entry} (hh : r.covers x) (h : queryWidth.test r = true)
    (ha : x.c ∈ Icc (31.59:ℝ) 32.36) : x.L ≤ 8.04 ∧ x.g ∈ Icc (7.97:ℝ) 8.18 := by
  have hv := Query.obtain_fit h hh (by
    norm_num [Query.support,queryWidth]
    constructor <;> linarith only [ha.1,ha.2])
  norm_num [Fit,Outer.Ranking.read,queryWidth] at hv
  obtain ⟨h₁,h₂,_,_,_,_,h₇,_⟩ := hv
  exact ⟨by linarith only [h₇],by constructor <;> linarith only [h₁,h₂]⟩

theorem row_reads {r : Entry} (hh : r.covers x) (t₁ : tested r = true) (t₂ : progress r = true)
    (t₃ : central_span r = true) (t₄ : nearestTest r = true) (t₅ : Travel.checkAll r = true)
    (t₆ : Travel.extra.all (fun q => q.test r) = true) (t₇ : queryWidth.test r = true) : Reads x :=
  ⟨Placed.asked ⟨r,hh,t₁⟩,improved hh t₂,hh.span t₃,fun _ => hh.nearest t₄,hh.measure t₅,hh.center t₅,
    fun u hu hw => Query.obtain_fit (List.all_eq_true.mp t₆ u hu) hh hw,hh.width t₇⟩

/-! ### Tables -/

/-- `x` lies in a row of the table `t`. The published predicate is `Retained = Among table`. -/
def Among (t : List Entry) (x : State) : Prop := ∃ r ∈ t, r.covers x

/-- All tests of the consumers on one row. -/
def rowTest (r : Entry) : Bool :=
  tested r && (progress r && (central_span r && (nearestTest r && (Travel.checkAll r &&
    (Travel.extra.all (fun q => q.test r) && queryWidth.test r)))))

/-- The Boolean tests of a table that the later proof needs. -/
structure Passes (t : List Entry) : Prop where
  rows : ∀ r ∈ t, rowTest r = true

theorem Passes.of_all {t : List Entry} (h : t.all rowTest = true) : Passes t :=
  ⟨List.all_eq_true.mp h⟩
theorem Passes.append {s t : List Entry} (h : Passes s) (h' : Passes t) : Passes (s ++ t) :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.rows r) (h'.rows r)⟩

/-- Every table that passes the tests gives the facts used later. -/
theorem Passes.reads {t : List Entry} (h : Passes t) (hx : Among t x) : Reads x := by
  obtain ⟨r,hr,hh⟩ := hx
  have ht := h.rows r hr
  simp only [rowTest,Bool.and_eq_true] at ht
  obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆,t₇⟩ := ht
  exact row_reads hh t₁ t₂ t₃ t₄ t₅ t₆ t₇


end Wits.Gaussian.V14.Outer.Ranking
end

noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking Set
set_option autoImplicit false

/-- `actualRetained` for an arbitrary property of the cut states. -/
def actually (P : State → Prop) := ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
  a ∈ jumps T → p ∈ jumps T → q ∈ jumps T → Next T a p → Next T p q →
    P (atCut p a q (Outer.intervalMean classical T a p) (Outer.intervalMean classical T p q))

/-- The premise of the later proof, without a table. -/
def actualReads := ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
  a ∈ jumps T → p ∈ jumps T → q ∈ jumps T → Next T a p → Next T p q →
    Reads (atCut p a q (Outer.intervalMean classical T a p) (Outer.intervalMean classical T p q))

theorem actually.mono {P Q : State → Prop} (h : actually P) (e : ∀ x, P x → Q x) : actually Q :=
  fun T ht a p q hw ha hp hq hn hm => e _ (h T ht a p q hw ha hp hq hn hm)

theorem reads_iff : actualReads ↔ actually Reads := Iff.rfl

theorem reads_of_passes {t : List Entry} (h : Passes t) (hr : actually (Among t)) : actualReads :=
  hr.mono fun _ hx => h.reads hx


end Wits.Gaussian.V14.InnerPaper.Near
end
