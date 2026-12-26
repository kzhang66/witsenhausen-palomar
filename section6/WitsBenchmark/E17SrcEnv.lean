/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightHull
public import WitsBenchmark.E17SrcNum

@[expose] public section

/-! E.17, light route: the numbers of one source interval. `Env` is the record of the certificate;
`numTest` is a Boolean test on integers that gives `Ctx.Num` and `TC.Num`. This is E17LightEnv with the
same names and statements; only means and variances of the two cells come from the proved table of
E17SrcNum (relative accuracy of every cell mass on both sides), not from differences of `Q₀`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Src
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {t : Tabs} {d : DT} {C R v : IS} {L U V y z : ℤ} {a b p q u : ℝ}

/-- A grid point `exp (k/10+w/5120)` for a mass ratio, also below one. -/
structure Pt where
  k : ℤ
  w : ℕ

/-- One source interval of a group: the context, the two outer risks, the variance class, the caps of
the source variance, the hulls of the neighbouring rows, and grid points for the outer ratios. -/
structure Env where
  k : Ctx
  west : IS
  east : IS
  cls : ℕ
  VL : ℤ
  VR : ℤ
  F₁ : IB
  F₂ : IB
  V₁ : IB
  V₂ : IB
  V₃ : IB
  wd : Pt
  wu : Pt
  ed : Pt
  eu : Pt

def Env.tc (_t : Tabs) (_d : DT) (x : Env) : TC :=
  ⟨x.west,x.east,x.cls,dLo x.k.c.lo,dHi x.k.c.hi,fun _ => x.VL,dLo (-x.k.c.hi),dHi (-x.k.c.lo),fun _ => x.VR⟩
def Env.view (t : Tabs) (d : DT) (x : Env) : View := ⟨x.k,x.tc t d⟩

def IS.turn (a : IS) : IS := ⟨-a.hi,-a.lo⟩

/-! ### Ratios of the survival function -/
/-- Bounds of `Q z / Q y`. -/
def ratUp (t : Tabs) (y z : ℤ) : ℤ := cup (t.qhi (kdn z)*2097152000) (t.qlo (kup y))
def ratDn (t : Tabs) (y z : ℤ) : ℤ := t.qlo (kup z)*2097152000/t.qhi (kdn y)

theorem rat_up (ok : t.OK) (h : 0 < t.qlo (kup y)) : Q₀ (rd z)/Q₀ (rd y) ≤ rd (ratUp t y z) := by
  obtain ⟨κ,hκ,hq⟩ := ok.tail
  have Q (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _
  have c₀ : (0:ℝ) < t.qlo (kup y) := by exact_mod_cast h
  refine le_trans ?_ (rd_cup h)
  push_cast
  rw [mul_div_mul_right _ _ (by norm_num : (2097152000:ℝ) ≠ 0),←mul_div_mul_left (Q₀ (rd z)) _ hκ.ne']
  exact div_le_div₀ ((mul_pos hκ (Q _)).le.trans (hq z).2) (hq z).2 c₀ (hq y).1

theorem rat_dn (ok : t.OK) (h : 0 < t.qhi (kdn y)) : rd (ratDn t y z) ≤ Q₀ (rd z)/Q₀ (rd y) := by
  obtain ⟨κ,hκ,hq⟩ := ok.tail
  have Q (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _
  refine (rd_floor h).trans ?_
  push_cast
  rw [mul_div_mul_right _ _ (by norm_num : (2097152000:ℝ) ≠ 0),←mul_div_mul_left (Q₀ (rd z)) _ hκ.ne']
  exact div_le_div₀ (mul_pos hκ (Q _)).le (hq z).1 (mul_pos hκ (Q _)) (hq y).2

theorem prior_eq (x y : ℝ) : priorRatio x y = Q₀ x/Q₀ y-1 := by
  rw [priorRatio,sub_div,div_self (Geo.tpos classical y).ne']

/-! ### Source variance -/
theorem wider {A B : ℝ} (h₁ : A ≤ a) (h : a < b) (h₂ : b ≤ B) :
    Outer.Debit.Source.variance classical a b ≤ Outer.Debit.Source.variance classical A B := by
  have h₃ : A < b := h₁.trans_lt h
  have h₄ : Outer.Debit.Source.variance classical a b ≤ Outer.Debit.Source.variance classical A b :=
    longer (p:=classical) rfl b (mem_Iio.mpr h₃) (mem_Iio.mpr h) h₁
  have h₅ : Outer.Debit.Source.variance classical (-b) (-A) ≤ Outer.Debit.Source.variance classical (-B) (-A) :=
    longer (p:=classical) rfl (-A) (mem_Iio.mpr (neg_lt_neg (h₃.trans_le h₂))) (mem_Iio.mpr (neg_lt_neg h₃))
      (neg_le_neg h₂)
  rw [mirror_variance (p:=classical) rfl h₃,mirror_variance (p:=classical) rfl (h₃.trans_le h₂)] at h₅
  exact h₄.trans h₅

theorem varianceNN (a b : ℝ) (h : a < b) : 0 ≤ Outer.Debit.Source.variance classical a b := by
  unfold Outer.Debit.Source.variance
  exact div_nonneg (integral_nonneg fun x => sq_nonneg _) (Outer.Debit.Source.pos classical h).le

/-- `V` is above the source variance of every cell that ends in `C` and has width at most `U`. -/
def capTest (C : IS) (U V : ℤ) : Bool := decide (vHi C.lo C.hi U ≤ V)
/-- `V` is below the source variance of every cell that ends in `C` and has width at least `L`. -/
def footTest (C : IS) (L V : ℤ) : Bool := decide (V ≤ vLo C.lo C.hi L)

theorem cap_all (h : capTest C U V = true) (hp : p ∈ Icc (rd C.lo) (rd C.hi)) (h₀ : 0 < u) (h₁ : u ≤ rd U) :
    Outer.Debit.Source.variance classical (p-u) p ≤ rd V :=
  (vHi_ok hp h₀ h₁).trans (rd_mono (of_decide_eq_true h))
theorem cap_ok (h : capTest C U V = true) (hc : C.lo ≤ C.hi) (h₀ : 0 < u) (h₁ : u ≤ rd U) :
    maxVar (rd C.lo) (rd C.hi) u ≤ rd V :=
  cap_all h ⟨le_max_left _ _,max_le (rd_mono hc) (min_le_left _ _)⟩ h₀ h₁
theorem foot_ok (h : footTest C L V = true) (hc : C.lo ≤ C.hi) (h₀ : 0 < u) (h₁ : rd L ≤ u) :
    rd V ≤ minVar (rd C.lo) (rd C.hi) u :=
  le_min ((rd_mono (of_decide_eq_true h)).trans (vLo_ok ⟨le_rfl,rd_mono hc⟩ h₀ h₁))
    ((rd_mono (of_decide_eq_true h)).trans (vLo_ok ⟨rd_mono hc,le_rfl⟩ h₀ h₁))

/-- The range `v` of the packet variance of all cells that end in `C`. -/
def packTest (C : IS) (L U V : ℤ) (v : IS) : Bool :=
  capTest C U V && (footTest C L (cup (v.lo*1000000) 441) &&
    decide (C.lo ≤ C.hi ∧ v.lo*10000 ≤ 213909504000 ∧ 0 ≤ v.hi ∧ 441*V ≤ v.hi*1000000 ∧
      (1764*V ≤ v.hi*1000000 ∨ 213909504000 ≤ v.hi*10000)))

theorem pack_ok (h : packTest C L U V v = true) : ∀ l u : ℝ, rd L ≤ l → u ≤ rd U →
    0 < l → l ≤ u → v.re.has (minPacket (rd C.lo) (rd C.hi) l) ∧ v.re.has (maxPacket (rd C.lo) (rd C.hi) u) := by
  intro l u h₁ h₂ h₀ h₃
  simp only [packTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a₁,a₂,hc,b₁,b₂,b₃,b₄⟩ := h
  have hc' := rd_mono hc
  have cap (w : ℝ) (hw : 0 < w) (hw' : w ≤ u) := cap_ok a₁ hc hw (hw'.trans h₂)
  have foot (w : ℝ) (h₀ : 0 < w) (hw : rd L ≤ w) := foot_ok a₂ hc h₀ hw
  have w₁ : rd v.lo ≤ 0.021^2*rd (cup (v.lo*1000000) 441) := by
    have h₄ := rd_cup (n:=v.lo*1000000) (d:=441) (by norm_num)
    have e : ((v.lo*1000000:ℤ):ℝ)/((441:ℤ)*2097152000) = rd v.lo*1000000/441 := by unfold rd;push_cast;ring
    rw [e,div_le_iff₀ (by norm_num)] at h₄
    linarith only [h₄]
  have w₂ : rd v.lo ≤ 0.0102 := by
    have h₄ : (v.lo:ℝ)*10000 ≤ 213909504000 := by exact_mod_cast b₁
    unfold rd
    rw [div_le_iff₀ (by norm_num)]
    linarith only [h₄]
  have w₃ : 0.021^2*rd V ≤ rd v.hi := by
    have h₄ : (441:ℝ)*V ≤ v.hi*1000000 := by exact_mod_cast b₃
    unfold rd
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right (by norm_num)]
    linarith only [h₄]
  have s₁ (w : ℝ) (hw : 0 < w) : minVar (rd C.lo) (rd C.hi) w ≤ maxVar (rd C.lo) (rd C.hi) w :=
    (min_le_left _ _).trans (nearer_variance ⟨le_rfl,hc'⟩ hw)
  constructor
  · constructor
    · exact w₁.trans ((mul_le_mul_of_nonneg_left (foot l h₀ h₁) (by norm_num)).trans (le_max_right _ _))
    refine max_le (rd_nonneg b₂) (le_trans ?_ w₃)
    exact mul_le_mul_of_nonneg_left ((s₁ l h₀).trans (cap l h₀ h₃)) (by norm_num)
  have pu := h₀.trans_le h₃
  constructor
  · refine le_min w₂ (w₁.trans ?_)
    have h₄ := (foot u pu (h₁.trans h₃)).trans (s₁ u pu)
    have h₅ : 0 ≤ maxVar (rd C.lo) (rd C.hi) u := by
      unfold maxVar spanVar
      exact varianceNN _ _ (by linarith only [pu])
    have h₆ := mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 0.021^2)
    exact h₆.trans (mul_le_mul_of_nonneg_right (by norm_num) h₅)
  rcases b₄ with h₄|h₄
  · refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (cap u pu le_rfl) (by norm_num)).trans ?_)
    have h₅ : (1764:ℝ)*V ≤ v.hi*1000000 := by exact_mod_cast h₄
    change _ ≤ rd v.hi
    unfold rd
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right (by norm_num)]
    linarith only [h₅]
  refine (min_le_left _ _).trans ?_
  have h₅ : (213909504000:ℝ) ≤ v.hi*10000 := by exact_mod_cast h₄
  change _ ≤ rd v.hi
  unfold rd
  rw [le_div_iff₀ (by norm_num)]
  linarith only [h₅]

/-! ### The numbers of a context -/
def numTest (t : Tabs) (d : DT) (x : Env) : Bool :=
  let k := x.k
  packTest k.c k.L₀ k.U₀ x.VL k.va && (packTest k.c.turn k.R₀ k.S₀ x.VR k.vb &&
  decide (0 < t.qlo (kup k.c.hi) ∧ d.tot*2097152000 ≤ k.E*t.qlo (kup k.c.hi) ∧ 0 ≤ k.q₂ ∧
    k.E*2097152000 ≤ k.q₂*k.q₂ ∧ 0 < t.qlo (kup (k.c.hi-k.L₀)) ∧ 0 ≤ k.K ∧ 0 ≤ k.Bm ∧ 0 ≤ k.q₁ ∧
    (ratUp t (k.c.hi-k.L₀) (k.c.hi-k.L₀-k.K)-2097152000)*(2097152000+k.Bm) ≤ k.q₁*k.q₁ ∧
    0 < t.qlo (kup k.c.lo) ∧ 0 ≤ k.R₀ ∧ 0 ≤ k.q₃ ∧
    k.Bm*ratUp t k.c.lo (k.c.lo+k.R₀) ≤ k.q₃*k.q₃))

theorem sqrt_unit {n s : ℤ} {y : ℝ} (hs : 0 ≤ s) (hy : y ≤ rd n) (h : n*2097152000 ≤ s*s) : Real.sqrt y ≤ rd s := by
  apply Real.sqrt_le_iff.mpr ⟨rd_nonneg hs,hy.trans ?_⟩
  have h' : (n:ℝ)*2097152000 ≤ s*s := by exact_mod_cast h
  unfold rd
  rw [div_pow,div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith only [h']

theorem sqrt_prod {m n s : ℤ} {y : ℝ} (hs : 0 ≤ s) (hy : y ≤ rd m*rd n) (h : m*n ≤ s*s) : Real.sqrt y ≤ rd s := by
  apply Real.sqrt_le_iff.mpr ⟨rd_nonneg hs,hy.trans ?_⟩
  have h' : (m:ℝ)*n ≤ s*s := by exact_mod_cast h
  unfold rd
  rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith only [h']

theorem num_ok (ok : t.OK) (hd : DT.OK t d) {x : Env} (h : numTest t d x = true) :
    x.k.Num ∧ (x.tc t d).Num x.k := by
  simp only [numTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a₁,a₂,e₀,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,f₁,f₂,f₃⟩ := h
  have Q (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _
  have hE : 1/Q₀ (rd x.k.c.hi) ≤ rd x.k.E := by
    obtain ⟨κ,hκ,ht,hk⟩ := hd.ok
    have h₁ : (t.qlo (kup x.k.c.hi):ℝ) ≤ κ*Q₀ (rd x.k.c.hi) :=
      (hk (kup x.k.c.hi)).1.1.trans (mul_le_mul_of_nonneg_left (tail_anti (le_kup _)) hκ.le)
    have h₂ : (d.tot:ℝ)*2097152000 ≤ x.k.E*t.qlo (kup x.k.c.hi) := by exact_mod_cast e₁
    have h₃ : (0:ℝ) < t.qlo (kup x.k.c.hi) := by exact_mod_cast e₀
    have h₄ : (0:ℝ) ≤ x.k.E := by
      by_contra hn
      nlinarith only [h₂,h₃,not_le.mp hn,hκ.trans_le ht]
    rw [div_le_iff₀ (Q _)]
    apply le_of_mul_le_mul_left _ hκ
    have h₅ := mul_le_mul_of_nonneg_left h₁ h₄
    unfold rd at h₅ ⊢
    linarith only [h₂,h₅,ht]
  have B₀ := rd_nonneg e₆
  constructor
  · refine ⟨?_,sqrt_unit e₂ hE e₃,?_,hE,pack_ok a₁,?_⟩
    · intro L hL
      apply sqrt_prod e₇ _ e₈
      rw [rd_add,rd_one]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith only [B₀])
      have h₁ := (prior_box (p:=rd x.k.c.hi-L) (a:=rd x.k.c.hi-L-rd x.k.K) (l:=rd x.k.c.hi-L)
        (h:=rd x.k.c.hi-rd x.k.L₀) (L:=rd x.k.K) (U:=rd x.k.K) ⟨le_rfl,sub_le_sub le_rfl hL⟩
        ⟨by rw [sub_sub_cancel],by rw [sub_sub_cancel]⟩ (rd_nonneg e₅)).2
      refine h₁.trans ?_
      rw [prior_eq,rd_sub,rd_one,←rd_sub,←rd_sub]
      exact sub_le_sub (rat_up ok e₄) le_rfl
    · intro R hR
      apply sqrt_prod f₂ _ f₃
      refine mul_le_mul_of_nonneg_left ?_ B₀
      refine (probability_down le_rfl (rd_nonneg f₁) hR).trans ?_
      rw [←rd_add]
      exact rat_up ok e₉
    have h₁ := pack_ok a₂
    simp only [IS.turn,rd_neg] at h₁
    exact h₁
  have cl := (show x.k.c.lo ≤ x.k.c.hi by
    simp only [packTest,Bool.and_eq_true,decide_eq_true_eq] at a₁
    exact a₁.2.2.1)
  have cl' : x.k.c.turn.lo ≤ x.k.c.turn.hi := neg_le_neg cl
  simp only [packTest,Bool.and_eq_true] at a₁ a₂
  refine ⟨?_,?_,?_,?_⟩
  · intro z a p hp ha hz
    rw [abs_of_pos (sub_pos.mpr (mean_inside (p:=classical) rfl ha).2)]
    rw [show a = p-(p-a) by ring]
    exact dLo_ok hp.1 (sub_pos.mpr ha) hz
  · intro z a p hu hp ha hz
    rw [abs_of_pos (sub_pos.mpr (mean_inside (p:=classical) rfl ha).2)]
    have h₁ : (0:ℝ) < p-a := sub_pos.mpr ha
    rw [show a = p-(p-a) by ring]
    exact ⟨dHi_ok hp.2 h₁ hz,cap_all a₁.1 hp h₁ (hz.trans (rd_mono hu))⟩
  · intro z p q hp hq hz
    have hm : |p-meanX classical p q| = -p-meanX classical (-q) (-p) := by
      rw [reverse_id (p:=classical) rfl hq,abs_sub_comm,abs_of_pos (sub_pos.mpr (mean_inside (p:=classical) rfl hq).1)]
      ring
    rw [hm]
    rw [show -q = -p-(q-p) by ring]
    refine dLo_ok ?_ (sub_pos.mpr hq) hz
    rw [rd_neg];exact neg_le_neg hp.2
  intro z p q hu hp hq hz
  have hm : |p-meanX classical p q| = -p-meanX classical (-q) (-p) := by
    rw [reverse_id (p:=classical) rfl hq,abs_sub_comm,abs_of_pos (sub_pos.mpr (mean_inside (p:=classical) rfl hq).1)]
    ring
  rw [hm]
  have h₁ : (0:ℝ) < q-p := sub_pos.mpr hq
  have h₃ : -p ∈ Icc (rd x.k.c.turn.lo) (rd x.k.c.turn.hi) := by
    simp only [IS.turn,rd_neg]
    exact ⟨neg_le_neg hp.2,neg_le_neg hp.1⟩
  rw [←mirror_variance (p:=classical) rfl hq,show -q = -p-(q-p) by ring]
  refine ⟨dHi_ok ?_ h₁ hz,cap_all a₂.1 h₃ h₁ (hz.trans (rd_mono hu))⟩
  rw [rd_neg];exact neg_le_neg hp.1

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
