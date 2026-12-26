/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17SrcEnv

@[expose] public section

/-! E.17, light route: the context checker. `hullTest` compares the record of a source interval with
the integer book; it gives everything that the box test needs about the neighbours. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {t : Tabs} {d : DT} {G : ℕ → IB} {A B C D : IS} {Z : IB} {x : Env} {T : ℝ → ℝ}
  {a b p q u v y z : ℝ}

/-! ### Ratio of the survival function over ranges -/
def frI (t : Tabs) (A B : IS) : IS := ⟨max 0 (ratDn t A.hi (A.hi+B.hi)),ratUp t A.lo (A.lo+B.lo)⟩
def frTest (t : Tabs) (A B : IS) : Bool :=
  decide (0 ≤ B.lo ∧ 0 < t.qhi (kdn A.hi) ∧ 0 < t.qlo (kup A.lo))

theorem fr_ok (ok : t.OK) (h : frTest t A B = true) (hu : A.re.has u) (hv : B.re.has v) :
    0 ≤ rd (frI t A B).lo ∧ (frI t A B).re.has (ratioQ u (u+v)) := by
  simp only [frTest,decide_eq_true_eq] at h
  obtain ⟨h₀,h₁,h₂⟩ := h
  have hb := next_bound hu hv (rd_nonneg h₀)
  have Q (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _
  have r₀ : rd 0 = 0 := by norm_num [rd]
  refine ⟨rd_nonneg (le_max_left _ _),?_,?_⟩
  · refine le_trans ?_ hb.1
    change rd (max 0 (ratDn t A.hi (A.hi+B.hi))) ≤ Q₀ (rd A.hi+rd B.hi)/Q₀ (rd A.hi)
    rw [rd_max,r₀,←rd_add]
    exact max_le (div_pos (Q _) (Q _)).le (rat_dn ok h₁)
  refine hb.2.trans ?_
  change Q₀ (rd A.lo+rd B.lo)/Q₀ (rd A.lo) ≤ rd (ratUp t A.lo (A.lo+B.lo))
  rw [←rd_add]
  exact rat_up ok h₂

/-- `f*x` for a ratio `f` and a nonnegative range. -/
def IS.times (f B : IS) : IS := ⟨dn f.lo B.lo,up f.hi B.hi⟩
theorem times_ok (h : 0 ≤ rd A.lo) (hu : A.re.has u) (hv : B.re.has v) (hB : 0 ≤ B.lo) : (A.times B).re.has (u*v) := by
  have h₀ := (rd_nonneg hB).trans hv.1
  exact ⟨dn_ok hu.1 hv.1 h h₀,up_ok hu.2 hv.2 (h.trans hu.1) h₀⟩

def shortI : IS := ⟨3984588800,30618419200⟩
def longI : IS := ⟨8178892800,44040192000⟩
theorem short_re : shortI.re = shortEnd := by unfold shortI shortEnd IS.re rd;norm_num
theorem long_re : longI.re = longEnd := by unfold longI longEnd IS.re rd;norm_num

/-! ### Hulls of the neighbouring rows -/
def Env.at₂ (x : Env) : IS := ⟨x.k.c.lo+x.k.R₀,x.k.c.hi+x.k.S₀⟩
def Env.at₃ (x : Env) : IS := x.at₂.plus x.V₂.right
def Env.short (x : Env) : IS := x.V₃.dl.plus shortI
def Env.long (t : Tabs) (x : Env) : IS := x.V₃.gap.plus ((frI t x.at₃ x.V₃.right).times longI)
def Env.outer (t : Tabs) (x : Env) (Y : IS) : IS := x.V₂.gap.plus ((frI t x.at₂ x.V₂.right).times Y)

/-- The range of the bracket behind the first survival ratio: three forms, by the position. -/
def pieceTest (t : Tabs) (x : Env) : Bool :=
  if x.k.c.hi ≤ 20971520000 then
    frTest t x.at₂ x.V₂.right && (frTest t x.at₃ x.V₃.right && (decide (0 ≤ (x.long t).lo) &&
      (x.outer t (x.long t)).sub x.k.piece))
  else if x.k.c.hi ≤ 44040192000 then
    frTest t x.at₂ x.V₂.right && (decide (0 ≤ x.short.lo) && (x.outer t x.short).sub x.k.piece)
  else decide (17616076800 ≤ x.at₂.lo) && (x.V₂.dl.plus shortI).sub x.k.piece

def nearTest (G : ℕ → IB) (Z : IB) (x : Env) : Bool :=
  let k := x.k
  backTest G (k.c.lo-Z.left.hi) (k.c.hi-Z.left.lo) x.F₁ &&
  (frontTest G (k.c.lo+Z.right.lo) (k.c.hi+Z.right.hi) x.F₂ &&
  ((Z.left.clip (Z.dl.plus x.F₁.dr)).sub ⟨k.L₀,k.U₀⟩ &&
  ((Z.right.clip (Z.dr.plus x.F₂.dl)).sub ⟨k.R₀,k.S₀⟩ &&
  (backTest G (k.c.lo-k.U₀) (k.c.hi-k.L₀) x.V₁ &&
  frontTest G x.at₂.lo x.at₂.hi x.V₂))))

def hullTest (t : Tabs) (d : DT) (G : ℕ → IB) (Z : IB) (x : Env) : Bool :=
  let k := x.k
  nearTest G Z x && ((decide (44040192000 < k.c.hi) || frontTest G x.at₃.lo x.at₃.hi x.V₃) &&
  (x.V₁.dr.sub k.l && (x.V₂.dl.sub k.r &&
  (decide (x.V₁.left.hi ≤ k.K ∧ k.gl ≤ x.V₁.gap.lo ∧ (k.gr ≤ 0 ∧ 0 ≤ x.V₂.gap.lo ∨ k.c.hi ≤ 44040192000 ∧ k.gr ≤ x.V₂.gap.lo) ∧
    0 < t.qhi (kup k.c.hi) ∧ 0 ≤ d.flo (kup k.c.hi) ∧ 0 < t.qlo (kdn k.c.lo) ∧
    k.tau.lo ≤ tauDn t d k.c.hi ∧ tauUp t d k.c.lo ≤ k.tau.hi) &&
  pieceTest t x))))

/-- What the hulls say about the states at the neighbouring cuts. -/
structure Near (s : Spot (real G) T a p q) (x : Env) : Prop where
  L : (IS.mk x.k.L₀ x.k.U₀).re.has (p-a)
  R : (IS.mk x.k.R₀ x.k.S₀).re.has (q-p)
  back : x.V₁.re.holds (stats T (leftN s.ht a) a p)
  dl : x.V₂.dl.re.has (stats T p q (rightN s.ht q)).dl
  front : p ≤ 21 → x.V₂.re.holds (stats T p q (rightN s.ht q))

theorem near_ok (s : Spot (real G) T a p q) (hz : Z.re.holds (stats T a p q)) (h : nearTest G Z x = true)
    (hp : x.k.c.re.has p) : Near s x := by
  have ho := orientations_of_passages all_passages103
  simp only [nearTest,Bool.and_eq_true] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨_,u,v,hL,hR,w,_⟩ := s.hG.neighbors s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm
  have zl : Z.left.re.has (p-a) := hz.2.2.2.2.1
  have zr : Z.right.re.has (q-p) := hz.2.2.2.2.2
  have p₁ : rd x.k.c.lo ≤ p := hp.1
  have p₂ : p ≤ rd x.k.c.hi := hp.2
  have l₁ : rd Z.left.lo ≤ p-a := zl.1
  have l₂ : p-a ≤ rd Z.left.hi := zl.2
  have r₁ : rd Z.right.lo ≤ q-p := zr.1
  have r₂ : q-p ≤ rd Z.right.hi := zr.2
  have f₁ := back_ok h₁ (x:=stats T (leftN s.ht a) a p)
    (by rw [rd_sub];change _ ≤ a;linarith only [p₁,l₂]) (by rw [rd_sub];change a ≤ _;linarith only [p₂,l₁]) u
  have f₂ := front_dl h₂ (x:=stats T p q (rightN s.ht q))
    (by rw [rd_add];change _ ≤ q;linarith only [p₁,r₁]) (by rw [rd_add];change q ≤ _;linarith only [p₂,r₂]) v
  have e₁ := IS.sub_ok h₃ (IS.clip_ok zl (by
    have := IS.plus_ok (A:=Z.dl) hz.2.2.1 (B:=x.F₁.dr) f₁.2.2.2.1
    rwa [←hL] at this))
  have e₂ := IS.sub_ok h₄ (IS.clip_ok zr (by
    have := IS.plus_ok (A:=Z.dr) hz.2.2.2.1 (B:=x.F₂.dl) f₂
    rwa [←hR] at this))
  have l₃ : rd x.k.L₀ ≤ p-a := e₁.1
  have l₄ : p-a ≤ rd x.k.U₀ := e₁.2
  have r₃ : rd x.k.R₀ ≤ q-p := e₂.1
  have r₄ : q-p ≤ rd x.k.S₀ := e₂.2
  have q₁ : rd x.at₂.lo ≤ q := by
    change rd (x.k.c.lo+x.k.R₀) ≤ q
    rw [rd_add];linarith only [p₁,r₃]
  have q₂ : q ≤ rd x.at₂.hi := by
    change q ≤ rd (x.k.c.hi+x.k.S₀)
    rw [rd_add];linarith only [p₂,r₄]
  exact ⟨e₁,e₂,back_ok h₅ (x:=stats T (leftN s.ht a) a p)
    (by rw [rd_sub];change _ ≤ a;linarith only [p₁,l₄]) (by rw [rd_sub];change a ≤ _;linarith only [p₂,l₃]) u,
    front_dl h₆ (x:=stats T p q (rightN s.ht q)) q₁ q₂ v,
    fun h => front_hit h₆ (x:=stats T p q (rightN s.ht q)) q₁ q₂ (w h).1⟩

theorem gap_eq (T : ℝ → ℝ) (a p q : ℝ) : (stats T a p q).g = μ T p q-μ T a p := by
  simp only [stats,Outer.Ranking.atCut]

theorem known_ok (ok : t.OK) (hd : DT.OK t d) (s : Spot (real G) T a p q) (hz : Z.re.holds (stats T a p q))
    (h : hullTest t d G Z x = true) (hp : x.k.c.re.has p) : Known s x.k ∧ Near s x := by
  have ho := orientations_of_passages all_passages103
  simp only [hullTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄,⟨h₅,h₆,h₇,h₈,h₉,g₁,g₂,g₃⟩,g₄⟩ := h
  have n := near_ok s hz h₁ hp
  have fut := future_of_book s.hG s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm
  have p₁ : rd x.k.c.lo ≤ p := hp.1
  have p₂ : p ≤ rd x.k.c.hi := hp.2
  have e₁ : rd 20971520000 = 10 := by norm_num [rd]
  have e₂ : rd 44040192000 = 21 := by norm_num [rd]
  have e₃ : rd 17616076800 = 8.4 := by norm_num [rd]
  have hq₂ : x.at₂.re.has q := by
    have r₃ : rd x.k.R₀ ≤ q-p := n.R.1
    have r₄ : q-p ≤ rd x.k.S₀ := n.R.2
    constructor
    · change rd (x.k.c.lo+x.k.R₀) ≤ q
      rw [rd_add];linarith only [p₁,r₃]
    change q ≤ rd (x.k.c.hi+x.k.S₀)
    rw [rd_add];linarith only [p₂,r₄]
  refine ⟨⟨hp,IS.sub_ok h₃ n.back.2.2.2.1,IS.sub_ok h₄ n.dl,?_,?_,?_,?_,?_⟩,n⟩
  · have : a-leftN s.ht a ≤ rd x.V₁.left.hi := n.back.2.2.2.2.1.2
    exact this.trans (rd_mono h₅)
  · have : rd x.V₁.gap.lo ≤ (stats T (leftN s.ht a) a p).g := n.back.1.1
    rw [gap_eq] at this
    exact (rd_mono h₆).trans this
  · have r₀ : rd 0 = 0 := by norm_num [rd]
    unfold rightGap
    split_ifs with h21
    · have : rd x.V₂.gap.lo ≤ (stats T p q (rightN s.ht q)).g := (n.front h21).1.1
      rw [gap_eq] at this
      rcases h₇ with h|h
      · exact (rd_mono (h.1.trans h.2)).trans this
      exact (rd_mono h.2).trans this
    rcases h₇ with h|h
    · have h₀ := rd_mono h.1
      rwa [r₀] at h₀
    have h₀ := rd_mono h.1
    rw [e₂] at h₀
    exact absurd (p₂.trans h₀) h21
  · exact ⟨(rd_mono g₂).trans (tau_dn hd h₈ p₂ h₉),(tau_up hd g₁ p₁).trans (rd_mono g₃)⟩
  have hR₂ (h : p ≤ 21) : x.V₂.right.re.has (stats T p q (rightN s.ht q)).R := (n.front h).2.2.2.2.2
  have hg₂ (h : p ≤ 21) : x.V₂.gap.re.has (stats T p q (rightN s.ht q)).g := (n.front h).1
  have hq₃ (h : p ≤ 21) : x.at₃.re.has (rightN s.ht q) := by
    have h' := IS.plus_ok hq₂ (hR₂ h)
    have e : q+(stats T p q (rightN s.ht q)).R = rightN s.ht q := by
      change q+(rightN s.ht q-q) = _;ring
    rwa [e] at h'
  have at3 (h : p ≤ 21) (h' : x.k.c.hi ≤ 44040192000) : frontTest G x.at₃.lo x.at₃.hi x.V₃ = true := by
    rcases (Bool.or_eq_true _ _).mp h₂ with k|k
    · rw [decide_eq_true_eq] at k
      omega
    exact k
  unfold pieceTest at g₄
  split_ifs at g₄ with c₁ c₂
  · have b₁ : p ≤ 10 := by have := rd_mono c₁;rw [e₁] at this;exact p₂.trans this
    have b₂ : p ≤ 21 := b₁.trans (by norm_num)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g₄
    obtain ⟨k₁,k₂,k₃,k₄⟩ := g₄
    obtain ⟨K,hK,he⟩ := fut.three b₁
    have hn := front_hit (at3 b₂ (c₁.trans (by norm_num)))
      (x:=stats T q (rightN s.ht q) (rightN s.ht (rightN s.ht q))) (hq₃ b₂).1 (hq₃ b₂).2 (fut.core b₁)
    obtain ⟨m₁,m₂⟩ := fr_ok ok k₂ (hq₃ b₂) (B:=x.V₃.right) hn.2.2.2.2.2
    obtain ⟨m₃,m₄⟩ := fr_ok ok k₁ hq₂ (hR₂ b₂)
    rw [←long_re] at hK
    refine ⟨_,IS.sub_ok k₄ (IS.plus_ok (hg₂ b₂) (times_ok m₃ m₄ (IS.plus_ok (A:=x.V₃.gap) hn.1
      (times_ok m₁ m₂ hK (by decide))) k₃)),?_⟩
    exact he
  · have b₂ : p ≤ 21 := by have := rd_mono c₂;rw [e₂] at this;exact p₂.trans this
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g₄
    obtain ⟨k₁,k₃,k₄⟩ := g₄
    obtain ⟨K,hK,he⟩ := fut.two b₂
    have hn := front_dl (at3 b₂ c₂) (x:=stats T q (rightN s.ht q) (rightN s.ht (rightN s.ht q)))
      (hq₃ b₂).1 (hq₃ b₂).2 (fut.near b₂).2
    obtain ⟨m₃,m₄⟩ := fr_ok ok k₁ hq₂ (hR₂ b₂)
    rw [←short_re] at hK
    refine ⟨_,IS.sub_ok k₄ (IS.plus_ok (hg₂ b₂) (times_ok m₃ m₄ (IS.plus_ok hn hK) k₃)),?_⟩
    exact he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g₄
  have b₁ : 8.4 ≤ q := by have := rd_mono g₄.1;rw [e₃] at this;exact this.trans hq₂.1
  obtain ⟨K,hK,he⟩ := fut.one b₁
  rw [←short_re] at hK
  exact ⟨_,IS.sub_ok g₄.2 (IS.plus_ok n.dl hK),he⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
