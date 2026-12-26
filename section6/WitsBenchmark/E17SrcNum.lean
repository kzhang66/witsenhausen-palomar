/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightTie
public import WitsBenchmark.E17SrcCell

@[expose] public section

/-! E.17, light route: total integer functions for the distance of a cut from the mean of its cell and
for the source variance, the context data `TC` built from them (`Ctx.tc_num` holds for every context),
and the Boolean test of the two packet-variance ranges of a context (`Ctx.pack_ok`). -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Outer Outer.Debit
open Src
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {a p q w L U : ℝ} {c l h z i j : ℤ}

namespace Src
/-! ### Distance from the mean -/
def distLo (i j G : ℤ) : ℤ :=
  if inside i j G = true then max 0 (i*5242880-mHi (wA i j) (wB i) G) else 0
def distHi (i j G z : ℤ) : ℤ :=
  if inside i j G = true then i*5242880-mLo (wA i j) (wB i) G else z
def dLoG (i j : ℤ) : ℤ := distLo i j (wG i j)
def dHiG (i j z : ℤ) : ℤ := distHi i j (wG i j) z
/-- Lower and upper bound of `p - meanX (p-w) p`; `c` bounds the cut, `z` the width. -/
def dLo (c z : ℤ) : ℤ := dLoG (gdown c) (gdown z)
def dHi (c z : ℤ) : ℤ := dHiG (gupp c) (gupp z) z

theorem gz_sub (i j : ℤ) : gz (i-j) = gz i-gz j := by unfold gz;push_cast;ring

theorem dLo_ok (hp : rd c ≤ p) (hw : 0 < w) (hz : rd z ≤ w) :
    0 ≤ rd (dLo c z) ∧ rd (dLo c z) ≤ p-meanX classical (p-w) p := by
  have hd : 0 ≤ p-meanX classical (p-w) p :=
    sub_nonneg.mpr (mean_inside (p:=classical) rfl (sub_lt_self p hw)).2.le
  unfold dLo dLoG distLo
  split_ifs with hi
  · refine ⟨rd_nonneg (le_max_left _ _),?_⟩
    obtain ⟨h₁,⟨_,h₂⟩,_⟩ := cell_ok hi
    rw [rd_max]
    refine max_le (by simpa [rd] using hd) ?_
    rw [rd_sub,←gz_rd]
    refine le_trans (sub_le_sub_left h₂ _) (mean_moves (p:=classical) rfl h₁ (sub_lt_self p hw)
      ((gdown_le c).trans hp) ?_)
    rw [gz_sub]
    linarith only [gdown_le z,hz]
  have e : rd 0 = 0 := by norm_num [rd]
  rw [e]
  exact ⟨le_rfl,hd⟩

theorem dHi_ok (hp : p ≤ rd c) (hw : 0 < w) (hz : w ≤ rd z) :
    p-meanX classical (p-w) p ≤ rd (dHi c z) := by
  unfold dHi dHiG distHi
  split_ifs with hi
  · obtain ⟨h₁,⟨h₂,_⟩,_⟩ := cell_ok hi
    rw [rd_sub,←gz_rd]
    refine le_trans (mean_moves (p:=classical) rfl (sub_lt_self p hw) h₁ (hp.trans (le_gupp c)) ?_)
      (sub_le_sub_left h₂ _)
    rw [gz_sub]
    linarith only [le_gupp z,hz]
  linarith only [(mean_inside (p:=classical) rfl (sub_lt_self p hw)).1,hz]

/-! ### Variance -/
def capG (i j G z : ℤ) : ℤ := if inside i j G = true then cellHi i j (wA i j) (wB i) G else up z z
def lowG (i j G : ℤ) : ℤ := if inside i j G = true then cellLo i j (wA i j) (wB i) G else 0
def capV (i j z : ℤ) : ℤ := capG i j (wG i j) z
def lowV (i j : ℤ) : ℤ := lowG i j (wG i j)
def vHiG (i₁ i₂ j z : ℤ) : ℤ :=
  if 2*i₂ ≤ j then capV i₂ j z else if j ≤ 2*i₁ then capV i₁ j z else capV (cup j 2) (2*cup j 2) z
/-- Upper bound of the variance of `(p-w,p)` for `p` between `l` and `h` and `w` up to `z`. -/
def vHi (l h z : ℤ) : ℤ := vHiG (gdown l) (gupp h) (gupp z) z
/-- Lower bound of the variance of `(p-w,p)` for `p` between `l` and `h` and `w` from `z` on. -/
def vLo (l h z : ℤ) : ℤ := min (lowV (gdown l) (gdown z)) (lowV (gupp h) (gdown z))

theorem var_center {p₁ p₂ : ℝ} (hw : 0 < w) (h : |p₁-w/2| ≤ |p₂-w/2|) :
    Source.variance classical (p₂-w) p₂ ≤ Source.variance classical (p₁-w) p₁ := by
  have := translate_order (p:=classical) rfl hw h
  rwa [trVar,trVar,show p₂-w/2-w/2 = p₂-w by ring,show p₂-w/2+w/2 = p₂ by ring,
    show p₁-w/2-w/2 = p₁-w by ring,show p₁-w/2+w/2 = p₁ by ring] at this
theorem var_wider {w' : ℝ} (hw : 0 < w) (h : w ≤ w') :
    Source.variance classical (p-w) p ≤ Source.variance classical (p-w') p :=
  VarStep.nested (sub_lt_self p hw) (by linarith only [h]) le_rfl
theorem var_nonneg (h : a < p) : 0 ≤ Source.variance classical a p :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Source.pos classical h).le
theorem var_square (hw : 0 < w) (hz : w ≤ rd z) : Source.variance classical (p-w) p ≤ rd (up z z) := by
  have hl : p-w < p := sub_lt_self p hw
  refine le_trans (VarStep.second_about (m:=p) (t:=w^2) hl ?_) ?_
  · have hc : Continuous (dens classical) := continuous_iff_continuousAt.mpr fun t => (Geo.dens_diff (p:=classical) rfl t).continuousAt
    have h₀ : (∫ x in (p-w)..p, (0:ℝ)) = 0 := by simp
    rw [←h₀]
    refine intervalIntegral.integral_mono_on hl.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_const.intervalIntegrable _ _) ?_
    intro x hx
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (gaussianPDFReal_nonneg ..)
    have h₁ : (p-x)^2 ≤ w^2 := pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith only [hx.1]) 2
    linarith only [h₁]
  refine le_trans ?_ (rd_up z z)
  rw [sq]
  exact mul_le_mul hz hz hw.le (hw.le.trans hz)

theorem capV_ok {p' : ℝ} (hw : 0 < w) (hz : w ≤ rd z) (hj : w ≤ gz j)
    (hc : |gz i-gz j/2| ≤ |p'-gz j/2|) : Source.variance classical (p'-w) p' ≤ rd (capV i j z) := by
  unfold capV capG
  split_ifs with hi
  · obtain ⟨_,_,_,h₂⟩ := cell_ok hi
    rw [gz_sub] at h₂
    exact ((var_wider hw hj).trans (var_center (hw.trans_le hj) hc)).trans h₂
  exact var_square hw hz

theorem vHi_ok (hp : p ∈ Icc (rd l) (rd h)) (hw : 0 < w) (hz : w ≤ rd z) :
    Source.variance classical (p-w) p ≤ rd (vHi l h z) := by
  have h₁ := (gdown_le l).trans hp.1
  have h₂ := hp.2.trans (le_gupp h)
  have h₃ := hz.trans (le_gupp z)
  unfold vHi vHiG
  generalize gdown l = i₁ at *
  generalize gupp h = i₂ at *
  generalize gupp z = j at *
  split_ifs with c₁ c₂
  · refine capV_ok hw hz h₃ ?_
    have : gz i₂ ≤ gz j/2 := by
      have : ((2*i₂:ℤ):ℝ) ≤ j := by exact_mod_cast c₁
      push_cast at this
      unfold gz
      linarith only [this]
    rw [abs_of_nonpos (sub_nonpos.mpr this),abs_of_nonpos (sub_nonpos.mpr (h₂.trans this))]
    linarith only [h₂]
  · refine capV_ok hw hz h₃ ?_
    have : gz j/2 ≤ gz i₁ := by
      have : ((j:ℤ):ℝ) ≤ ((2*i₁:ℤ):ℝ) := by exact_mod_cast c₂
      push_cast at this
      unfold gz
      linarith only [this]
    rw [abs_of_nonneg (sub_nonneg.mpr this),abs_of_nonneg (sub_nonneg.mpr (this.trans h₁))]
    linarith only [h₁]
  have e : gz (2*cup j 2)/2 = gz (cup j 2) := by unfold gz;push_cast;ring
  refine capV_ok hw hz (h₃.trans ?_) ?_
  · have := le_cup (n:=j) (d:=2) (by norm_num)
    unfold gz
    push_cast at this ⊢
    linarith only [this]
  rw [e,sub_self,abs_zero]
  exact abs_nonneg _

theorem lowV_ok (hj : 0 < j) {p' : ℝ} (hw : gz j ≤ w) (hc : |p'-gz j/2| ≤ |gz i-gz j/2|) :
    rd (lowV i j) ≤ Source.variance classical (p'-w) p' := by
  have j₀ : 0 < gz j := by
    have : (0:ℝ) < j := by exact_mod_cast hj
    unfold gz
    positivity
  unfold lowV lowG
  split_ifs with hi
  · obtain ⟨_,_,h₂,_⟩ := cell_ok hi
    rw [gz_sub] at h₂
    exact h₂.trans ((var_center j₀ hc).trans (var_wider j₀ hw))
  have e : rd 0 = 0 := by norm_num [rd]
  rw [e]
  exact var_nonneg (sub_lt_self p' (j₀.trans_le hw))

theorem vLo_ok (hp : p ∈ Icc (rd l) (rd h)) (hw : 0 < w) (hz : rd z ≤ w) :
    rd (vLo l h z) ≤ Source.variance classical (p-w) p := by
  have h₁ := (gdown_le l).trans hp.1
  have h₂ := hp.2.trans (le_gupp h)
  have h₃ := (gdown_le z).trans hz
  unfold vLo
  generalize gdown l = i₁ at *
  generalize gupp h = i₂ at *
  generalize gdown z = j at *
  rw [rd_min]
  rcases lt_or_ge 0 j with hj|hj
  · rcases le_total p (gz j/2) with c|c
    · refine (min_le_left _ _).trans (lowV_ok hj h₃ ?_)
      rw [abs_of_nonpos (sub_nonpos.mpr c),abs_of_nonpos (sub_nonpos.mpr (h₁.trans c))]
      linarith only [h₁]
    refine (min_le_right _ _).trans (lowV_ok hj h₃ ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr c),abs_of_nonneg (sub_nonneg.mpr (c.trans h₂))]
    linarith only [h₂]
  have e : lowV i₁ j = 0 := by
    unfold lowV lowG
    refine if_neg fun hi => ?_
    simp only [inside,decide_eq_true_eq] at hi
    exact absurd hi.1 (not_lt.mpr hj)
  have e' : rd 0 = 0 := by norm_num [rd]
  rw [e,e']
  exact (min_le_left _ _).trans (var_nonneg (sub_lt_self p hw))

theorem cut_left (h : a < p) : |p-meanX classical a p| = p-meanX classical (p-(p-a)) p := by
  rw [sub_sub_cancel]
  exact abs_of_pos (sub_pos.mpr (mean_inside (p:=classical) rfl h).2)
theorem cut_right (h : p < q) : |p-meanX classical p q| = -p-meanX classical (-p-(q-p)) (-p) := by
  rw [show -p-(q-p) = -q by ring,reverse_id (p:=classical) rfl h,neg_sub_neg,abs_sub_comm]
  exact abs_of_pos (sub_pos.mpr (mean_inside (p:=classical) rfl h).1)
theorem var_right (h : p < q) :
    Source.variance classical p q = Source.variance classical (-p-(q-p)) (-p) := by
  rw [show -p-(q-p) = -q by ring,mirror_variance (p:=classical) rfl h]

end Src

/-! ### The data of a context -/
/-- Means and variances of the two middle cells as functions of the box, from the table. -/
def Ctx.tc (k : Ctx) (west east : IS) (cls : ℕ) : TC :=
  ⟨west,east,cls,dLo k.c.lo,dHi k.c.hi,vHi k.c.lo k.c.hi,
    dLo (-k.c.hi),dHi (-k.c.lo),vHi (-k.c.hi) (-k.c.lo)⟩

/-- No test is needed: the functions are right for every context and every width. -/
theorem Ctx.tc_num (k : Ctx) (west east : IS) (cls : ℕ) : (k.tc west east cls).Num k where
  left_lo z a p hp h hz := by
    rw [cut_left h]
    exact dLo_ok hp.1 (sub_pos.mpr h) hz
  left_hi z a p _ hp h hz := by
    rw [cut_left h]
    refine ⟨dHi_ok hp.2 (sub_pos.mpr h) hz,?_⟩
    have := vHi_ok (l:=k.c.lo) (h:=k.c.hi) hp (sub_pos.mpr h) hz
    rwa [sub_sub_cancel] at this
  right_lo z p q hp h hz := by
    rw [cut_right h]
    refine dLo_ok ?_ (sub_pos.mpr h) hz
    rw [rd_neg]
    exact neg_le_neg hp.2
  right_hi z p q _ hp h hz := by
    rw [cut_right h,var_right h]
    refine ⟨dHi_ok ?_ (sub_pos.mpr h) hz,vHi_ok ⟨?_,?_⟩ (sub_pos.mpr h) hz⟩ <;> rw [rd_neg]
    · exact neg_le_neg hp.1
    · exact neg_le_neg hp.2
    exact neg_le_neg hp.1

namespace Src
/-! ### The packet variances of a context -/
/-- `x`, `y`: lower and upper bound of the source variance; `v`: claimed range of the packet variance. -/
def packIn (x y : ℤ) (v : IS) : Bool :=
  decide (v.lo ≤ max 0 (441*x/1000000) ∧ min 21390951 (cup (1764*y) 1000000) ≤ v.hi ∧ y ≤ 48234496000)
theorem span_eq (c w : ℝ) : spanVar c w = Source.variance classical (c-w) c := rfl

theorem pack_side {l h L₀ U₀ : ℤ} {v : IS} (hl : rd l ≤ rd h)
    (t : packIn (vLo l h L₀) (vHi l h U₀) v = true) (h₁ : rd L₀ ≤ L) (h₂ : U ≤ rd U₀) (h₃ : 0 < L) (h₄ : L ≤ U) :
    v.re.has (minPacket (rd l) (rd h) L) ∧ v.re.has (maxPacket (rd l) (rd h) U) := by
  simp only [packIn,decide_eq_true_eq] at t
  obtain ⟨t₁,t₂,t₃⟩ := t
  have ml : rd l ∈ Icc (rd l) (rd h) := ⟨le_rfl,hl⟩
  have mh : rd h ∈ Icc (rd l) (rd h) := ⟨hl,le_rfl⟩
  have hU := h₃.trans_le h₄
  have k₁ : rd (vLo l h L₀) ≤ minVar (rd l) (rd h) L :=
    le_min (by rw [span_eq];exact vLo_ok ml h₃ h₁) (by rw [span_eq];exact vLo_ok mh h₃ h₁)
  have k₂ : maxVar (rd l) (rd h) U ≤ rd (vHi l h U₀) := by
    rw [maxVar,span_eq]
    exact vHi_ok ⟨le_max_left _ _,max_le hl (min_le_left _ _)⟩ hU h₂
  have k₃ : minVar (rd l) (rd h) L ≤ maxVar (rd l) (rd h) U := by
    refine (min_le_left _ _).trans (le_trans ?_ (nearer_variance ml hU))
    rw [span_eq,span_eq]
    exact var_wider h₃ h₄
  have k₄ : 0 ≤ minVar (rd l) (rd h) L := by
    refine le_min ?_ ?_ <;> rw [span_eq] <;> exact var_nonneg (sub_lt_self _ h₃)
  have k₅ : rd (vHi l h U₀) ≤ 23 := (rd_mono t₃).trans (by norm_num [rd])
  have k₆ : minPacket (rd l) (rd h) L ≤ maxPacket (rd l) (rd h) U := by
    refine max_le (le_min (by norm_num) (mul_nonneg (sq_nonneg _) (k₄.trans k₃))) (le_min ?_ ?_)
    · norm_num
      linarith only [k₃,k₂,k₅]
    norm_num
    linarith only [k₃,k₄]
  have k₇ : rd v.lo ≤ minPacket (rd l) (rd h) L := by
    refine (rd_mono t₁).trans ?_
    rw [rd_max]
    refine max_le_max (by norm_num [rd]) ?_
    have := rd_floor (n:=441*vLo l h L₀) (d:=1000000) (by norm_num)
    have e : ((441*vLo l h L₀:ℤ):ℝ)/((1000000:ℤ)*2097152000) = 0.000441*rd (vLo l h L₀) := by
      unfold rd;push_cast;ring
    rw [e] at this
    norm_num at this ⊢
    linarith only [this,k₁]
  have k₈ : maxPacket (rd l) (rd h) U ≤ rd v.hi := by
    refine le_trans ?_ (rd_mono t₂)
    rw [rd_min]
    refine min_le_min (by norm_num [rd]) ?_
    have := rd_cup (n:=1764*vHi l h U₀) (d:=1000000) (by norm_num)
    have e : ((1764*vHi l h U₀:ℤ):ℝ)/((1000000:ℤ)*2097152000) = 0.001764*rd (vHi l h U₀) := by
      unfold rd;push_cast;ring
    rw [e] at this
    norm_num at this ⊢
    linarith only [this,k₂]
  exact ⟨⟨k₇,k₆.trans k₈⟩,k₇.trans k₆,k₈⟩

end Src

def Ctx.packTest (k : Ctx) : Bool :=
  decide (k.c.lo ≤ k.c.hi) &&
    (packIn (vLo k.c.lo k.c.hi k.L₀) (vHi k.c.lo k.c.hi k.U₀) k.va &&
      packIn (vLo (-k.c.hi) (-k.c.lo) k.R₀) (vHi (-k.c.hi) (-k.c.lo) k.S₀) k.vb)

/-- The fields `left` and `right` of `Ctx.Num` from the table. -/
theorem Ctx.pack_ok {k : Ctx} (t : k.packTest = true) :
    (∀ L U, rd k.L₀ ≤ L → U ≤ rd k.U₀ → 0 < L → L ≤ U →
      k.va.re.has (minPacket (rd k.c.lo) (rd k.c.hi) L) ∧ k.va.re.has (maxPacket (rd k.c.lo) (rd k.c.hi) U)) ∧
    (∀ R S, rd k.R₀ ≤ R → S ≤ rd k.S₀ → 0 < R → R ≤ S →
      k.vb.re.has (minPacket (-rd k.c.hi) (-rd k.c.lo) R) ∧ k.vb.re.has (maxPacket (-rd k.c.hi) (-rd k.c.lo) S)) := by
  simp only [Ctx.packTest,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨t₀,t₁,t₂⟩ := t
  refine ⟨fun L U h₁ h₂ h₃ h₄ => pack_side (rd_mono t₀) t₁ h₁ h₂ h₃ h₄,fun R S h₁ h₂ h₃ h₄ => ?_⟩
  rw [←rd_neg,←rd_neg]
  exact pack_side (rd_mono (neg_le_neg t₀)) t₂ h₁ h₂ h₃ h₄

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
