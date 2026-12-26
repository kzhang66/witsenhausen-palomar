/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightCtx

@[expose] public section

/-! E.17, light route: the two outer half lines of the tie, `Sided`. The left one is the reflected
packet of the cell before the cut, seen at the previous jump; the right one is the packet of the cell
behind the cut, seen at the next jump, or the bound without a next gap when the cut is above 21. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Wits.Gaussian.V14.Outer (interval_mass_pos)
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {t : Tabs} {d : DT} {r : RTabs} {G : ℕ → IB} {Z : IB} {x : Env} {T S : ℝ → ℝ}
  {a b p q ρ y : ℝ} {Φ : Measure ℝ}

/-- The risk above 21, where the next gap is not used: node `k/10` of the log ratio. -/
structure OT where
  out : ℤ → ℤ
structure OT.OK (o : OT) : Prop where
  out : ∀ (k : ℤ) (w : ℕ), w ≤ 512 → ∀ (Φ : Measure ℝ) (r : ℝ), absentPacket Φ r → r ≤ Real.exp (xr k w) →
    halfPaid Φ ≤ rd (chordUp w (o.out k) (o.out (k+1)))

/-! ### The packet variance on both sides of the origin -/
theorem mom_cell (ht : T ∈ classical.canonical) (a b : ℝ) : rawMoment (centered T a b) 2 =
    (∫ x in Ioc a b, (T x-μ T a b)^2 ∂classical.source)/weight a b := by
  rw [rawMoment,centered,OneSided.LaterVerified.Restored.part,
    integral_map (ht.1.sig.fun_sub measurable_const).aemeasurable
    (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable,ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,weight,Measure.real,div_eq_mul_inv,mul_comm]

theorem mom_mirror (ht : T ∈ classical.canonical) (hs : S ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] S) (h : a < p) :
    rawMoment (centered S (-p) (-a)) 2 = rawMoment (centered T a p) 2 := by
  rw [mom_cell hs,mom_cell ht,mirror_mean he h,weight_mirror h,
    ←reverse_int (p:=classical) rfl h (fun x => (T x-μ T a p)^2)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [←hx]
  unfold flipLaw
  ring

theorem mom_le (ht : T ∈ classical.canonical) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T p q) (h₁ : p ≤ 34.5) (h₂ : -34.5 ≤ q) :
    rawMoment (centered T p q) 2 ≤ 0.0102 := by
  have ho := orientations_of_passages all_passages103
  rcases le_total 0 q with h|h
  · exact ((located ht (ho T ht).1 (canonical_main _ ht) (later132 _ ht) h h₁ hp hq hn).narrow ht).variance
  obtain ⟨hu,hf⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu hf,neg_neg]
  have h₃ : 0 ≤ -p := by linarith only [hn.1,h]
  have h₄ : -q ≤ 34.5 := by linarith only [h₂]
  have hm := mirror_next ht hu hf hn
  have l := ((located hu (ho _ hu).1 (canonical_main _ hu) (later132 _ hu) h₃ h₄ (hj q hq) (hj p hp) hm).narrow hu).variance
  change rawMoment (centered (sideLaw false T) (-q) (-p)) 2 ≤ _ at l
  rwa [mom_mirror ht hu hf hn.1] at l

theorem half_nn (Φ : Measure ℝ) : 0 ≤ halfPaid Φ := integral_nonneg fun _ => sq_nonneg _

/-! ### Grid points of the log ratio -/
/-- `exp (xr k w/2)` from above and from below, in the fine unit. -/
def expUp (t : Tabs) (e : Pt) : ℤ :=
  if -20 ≤ e.k then t.pu (e.k+20).toNat e.w else t.mu (19-e.k).toNat (512-e.w)
def expDn (t : Tabs) (e : Pt) : ℤ :=
  if -20 ≤ e.k then t.pl (e.k+20).toNat e.w else t.ml (19-e.k).toNat (512-e.w)
def Pt.fits (e : Pt) : Bool := decide (-160 ≤ e.k ∧ e.k < 160 ∧ e.w ≤ 512)

theorem Pt.up {e : Pt} (ok : t.OK) (h : e.fits = true) : Real.exp (xr e.k e.w/2) ≤ rx (expUp t e) := by
  simp only [Pt.fits,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold expUp
  split_ifs with hk
  · have hh := ok.pu (e.k+20).toNat e.w (by omega) h₃
    rwa [th_xr,show (((e.k+20).toNat:ℕ):ℤ)-20=e.k by omega] at hh
  have hh := ok.mu (19-e.k).toNat (512-e.w) (by omega) (Nat.sub_le _ _)
  rwa [←neg_div,th_turn (Nat.sub_le _ _),show (19:ℤ)-(((19-e.k).toNat:ℕ):ℤ)=e.k by omega,
    Nat.sub_sub_self h₃] at hh

theorem Pt.dn {e : Pt} (ok : t.OK) (h : e.fits = true) : rx (expDn t e) ≤ Real.exp (xr e.k e.w/2) := by
  simp only [Pt.fits,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold expDn
  split_ifs with hk
  · have hh := ok.pl (e.k+20).toNat e.w (by omega) h₃
    rwa [th_xr,show (((e.k+20).toNat:ℕ):ℤ)-20=e.k by omega] at hh
  have hh := ok.ml (19-e.k).toNat (512-e.w) (by omega) (Nat.sub_le _ _)
  rwa [←neg_div,th_turn (Nat.sub_le _ _),show (19:ℤ)-(((19-e.k).toNat:ℕ):ℤ)=e.k by omega,
    Nat.sub_sub_self h₃] at hh

/-- `m/n` lies below, above the grid point `e`. -/
def belowPt (t : Tabs) (e : Pt) (m n : ℤ) : Bool :=
  e.fits && decide (0 ≤ expDn t e ∧ 0 < n ∧ m*4835703278458516698824704000000 ≤ expDn t e*expDn t e*n)
def abovePt (t : Tabs) (e : Pt) (m n : ℤ) : Bool :=
  e.fits && decide (0 < n ∧ expUp t e*expUp t e*n ≤ m*4835703278458516698824704000000)

theorem below_ok {e : Pt} {m n : ℤ} (ok : t.OK) (h : belowPt t e m n = true) (hy : y ≤ (m:ℝ)/n) :
    y ≤ Real.exp (xr e.k e.w) := by
  simp only [belowPt,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have k := Pt.dn ok h₁
  have k₀ : 0 ≤ rx (expDn t e) := div_nonneg (by exact_mod_cast h₂) (by norm_num)
  have k₁ := mul_self_le_mul_self k₀ k
  rw [half_sq] at k₁
  refine hy.trans (le_trans ?_ k₁)
  have n₀ : (0:ℝ) < n := by exact_mod_cast h₃
  have h₅ : (m:ℝ)*4835703278458516698824704000000 ≤ expDn t e*expDn t e*n := by exact_mod_cast h₄
  unfold rx
  rw [div_mul_div_comm,div_le_div_iff₀ n₀ (by norm_num)]
  linarith only [h₅]

theorem above_ok {e : Pt} {m n : ℤ} (ok : t.OK) (h : abovePt t e m n = true) (hy : (m:ℝ)/n ≤ y) :
    Real.exp (xr e.k e.w) ≤ y := by
  simp only [abovePt,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h₁,h₃,h₄⟩ := h
  have k := Pt.up ok h₁
  have k₁ := mul_self_le_mul_self (Real.exp_pos _).le k
  rw [half_sq] at k₁
  refine k₁.trans (le_trans ?_ hy)
  have n₀ : (0:ℝ) < n := by exact_mod_cast h₃
  have h₅ : (expUp t e:ℝ)*expUp t e*n ≤ m*4835703278458516698824704000000 := by exact_mod_cast h₄
  unfold rx
  rw [div_mul_div_comm,div_le_div_iff₀ (by norm_num) n₀]
  linarith only [h₅]

/-! ### One facing law against the risk table -/
def riskUp (r : RTabs) (g : IS) (e : Pt) : ℤ := chordUp e.w (r.hi 0 (gdn g.lo) e.k) (r.hi 0 (gdn g.lo) (e.k+1))
def riskDn (r : RTabs) (g : IS) (e : Pt) : ℤ := chordDn e.w (r.lo 0 (gup g.hi) e.k) (r.lo 0 (gup g.hi) (e.k+1))

theorem risk_up {g : IS} {e : Pt} (rk : r.OK) (f : Faced (rd (r.v 0)) Φ y ρ) (hg : g.re.has y)
    (he : e.w ≤ 512) (h : ρ ≤ Real.exp (xr e.k e.w)) : halfPaid Φ ≤ rd (riskUp r g e) :=
  rk.hi 0 _ _ _ he _ _ _ f ((gdn_le g.lo).trans hg.1) h
theorem risk_dn {g : IS} {e : Pt} (rk : r.OK) (f : Faced (rd (r.v 0)) Φ y ρ) (hg : g.re.has y)
    (he : e.w ≤ 512) (h : Real.exp (xr e.k e.w) ≤ ρ) : rd (riskDn r g e) ≤ halfPaid Φ :=
  rk.lo 0 _ _ _ he _ _ _ f (hg.2.trans (le_gup g.hi)) h

theorem fits_w {e : Pt} (h : e.fits = true) : e.w ≤ 512 := by
  simp only [Pt.fits,decide_eq_true_eq] at h
  exact h.2.2
theorem below_w {e : Pt} {m n : ℤ} (h : belowPt t e m n = true) : e.w ≤ 512 := by
  simp only [belowPt,Bool.and_eq_true] at h
  exact fits_w h.1
theorem above_w {e : Pt} {m n : ℤ} (h : abovePt t e m n = true) : e.w ≤ 512 := by
  simp only [abovePt,Bool.and_eq_true] at h
  exact fits_w h.1

/-! ### The test -/
/-- Bounds of the mass ratio of the two cells before the cut. -/
def westTest (t : Tabs) (r : RTabs) (x : Env) : Bool :=
  let k := x.k
  let Bl := ratDn t k.c.lo (k.c.lo-k.L₀)-2097152000
  let Bh := ratUp t k.c.hi (k.c.hi-k.U₀)-2097152000
  let bl := ratDn t (k.c.lo-k.U₀) (k.c.lo-k.U₀-x.V₁.left.lo)-2097152000
  let bh := ratUp t (k.c.hi-k.L₀) (k.c.hi-k.L₀-x.V₁.left.hi)-2097152000
  decide (0 ≤ x.V₁.left.lo ∧ 0 < k.L₀ ∧ 0 < Bl ∧ 0 < t.qhi (kdn k.c.lo) ∧ 0 < t.qlo (kup (k.c.hi-k.L₀))) &&
  (belowPt t x.wu (bh*(2097152000+Bl)) (2097152000*Bl) && (decide (riskUp r x.V₁.gap x.wu ≤ x.west.hi) &&
  (decide (x.west.lo ≤ 0) || (decide (0 < Bh ∧ 0 < t.qlo (kup k.c.hi) ∧ 0 < t.qhi (kdn (k.c.lo-k.U₀))) &&
    (abovePt t x.wd (bl*(2097152000+Bh)) (2097152000*Bh) && decide (x.west.lo ≤ riskDn r x.V₁.gap x.wd))))))

/-- The same for the two cells behind the cut; without a next gap above 21. -/
def eastTest (t : Tabs) (r : RTabs) (o : OT) (x : Env) : Bool :=
  let k := x.k
  let f := frI t k.c ⟨k.R₀,k.S₀⟩
  let f' := frI t x.at₂ x.V₂.right
  frTest t k.c ⟨k.R₀,k.S₀⟩ && (decide (f.hi < 2097152000) &&
  (if k.c.hi ≤ 44040192000 then
    frTest t x.at₂ x.V₂.right &&
    (belowPt t x.eu (f.hi*(2097152000-f'.lo)) (2097152000*(2097152000-f.hi)) &&
    (decide (riskUp r x.V₂.gap x.eu ≤ x.east.hi) &&
    (decide (x.east.lo ≤ 0) || (abovePt t x.ed (f.lo*(2097152000-f'.hi)) (2097152000*(2097152000-f.lo)) &&
      decide (x.east.lo ≤ riskDn r x.V₂.gap x.ed)))))
  else belowPt t x.eu f.hi (2097152000-f.hi) &&
    decide (chordUp x.eu.w (o.out x.eu.k) (o.out (x.eu.k+1)) ≤ x.east.hi ∧ x.east.lo ≤ 0)))

def sideTest (t : Tabs) (r : RTabs) (o : OT) (x : Env) : Bool :=
  decide (21390951 ≤ r.v 0) && (westTest t r x && eastTest t r o x)

theorem prior_nn (h : a < p) : 0 < priorRatio a p := by
  have := interval_mass_pos classical h
  change 0 < weight a p at this
  rw [weight_tail h] at this
  exact div_pos this (Geo.tpos classical _)

theorem quot_west (b : ℤ) {B : ℤ} (h : 0 < B) :
    ((b*(2097152000+B):ℤ):ℝ)/((2097152000*B:ℤ):ℝ) = rd b*(1+1/rd B) := by
  have e (z : ℤ) : (z:ℝ) = 2097152000*rd z := by unfold rd;ring
  have hB : rd B ≠ 0 := (rd_pos h).ne'
  push_cast
  rw [e b,e B]
  generalize rd b = u at *
  generalize rd B = v at *
  rw [div_eq_iff (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hB))]
  have e₁ : 1/v*v = 1 := one_div_mul_cancel hB
  linear_combination (-2097152000*u*2097152000)*e₁

theorem west_ok (ok : t.OK) (rk : r.OK) (s : Spot (real G) T a p q) (hp : x.k.c.re.has p) (n : Near s x)
    (hv : 0.0102 ≤ rd (r.v 0)) (h : westTest t r x = true) :
    x.west.re.has (halfPaid (Adjacent.turn (signal T a p) 0)) := by
  obtain ⟨hb,hb'⟩ := leftN_spec s.ht a
  have ho := orientations_of_passages all_passages103
  have w := (pair s.ht (ho T s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw s.ha s.hp s.hq s.hn s.hm).1
  have ha : a ∈ Icc (-34.5:ℝ) 34.5 := ⟨by linarith only [s.hw.1,w.width],s.hn.1.le.trans s.hw.2⟩
  have f : Faced (rd (r.v 0)) (Adjacent.turn (signal T a p) 0) (μ T a p-μ T (leftN s.ht a) a)
      (weight (leftN s.ht a) a/weight a p) :=
    ⟨T,s.ht,_,a,p,hb,s.ha,s.hp,hb',s.hn,ha,rfl,
      (mom_le s.ht hb s.ha hb' (hb'.1.le.trans ha.2) ha.1).trans hv,
      (mom_le s.ht s.ha s.hp s.hn ha.2 (by linarith only [s.hw.1])).trans hv,.inr ⟨rfl,rfl⟩⟩
  have hg : x.V₁.gap.re.has (μ T a p-μ T (leftN s.ht a) a) := by
    have := n.back.1
    rwa [gap_eq] at this
  simp only [westTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨c₀,c₁,c₂,c₃,c₄⟩,h₁,h₂,h₃⟩ := h
  set Bl := ratDn t x.k.c.lo (x.k.c.lo-x.k.L₀)-2097152000 with eBl
  set Bh := ratUp t x.k.c.hi (x.k.c.hi-x.k.U₀)-2097152000 with eBh
  set bl := ratDn t (x.k.c.lo-x.k.U₀) (x.k.c.lo-x.k.U₀-x.V₁.left.lo)-2097152000 with ebl
  set bh := ratUp t (x.k.c.hi-x.k.L₀) (x.k.c.hi-x.k.L₀-x.V₁.left.hi)-2097152000 with ebh
  have p₁ : rd x.k.c.lo ≤ p := hp.1
  have p₂ : p ≤ rd x.k.c.hi := hp.2
  have l₁ : rd x.k.L₀ ≤ p-a := n.L.1
  have l₂ : p-a ≤ rd x.k.U₀ := n.L.2
  have hw : a-leftN s.ht a ∈ Icc (rd x.V₁.left.lo) (rd x.V₁.left.hi) := n.back.2.2.2.2.1
  have B := prior_box ⟨p₁,p₂⟩ ⟨l₁,l₂⟩ (rd_pos c₁).le
  have b := prior_box (a:=leftN s.ht a) (p:=a) (l:=rd x.k.c.lo-rd x.k.U₀) (h:=rd x.k.c.hi-rd x.k.L₀)
    ⟨by linarith only [p₁,l₂],by linarith only [p₂,l₁]⟩ hw (rd_nonneg c₀)
  have e : weight (leftN s.ht a) a/weight a p =
      priorRatio (leftN s.ht a) a*(1+1/priorRatio a p) := by
    have h₅ := prior_nn s.hn.1
    have qa : 0 < Q₀ a := Geo.tpos _ _
    have qp : 0 < Q₀ p := Geo.tpos _ _
    rw [weight_tail hb'.1,weight_tail s.hn.1]
    unfold priorRatio at h₅ ⊢
    have h₆ : 0 < Q₀ a-Q₀ p := by
      by_contra hn
      exact absurd h₅ (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) qp.le))
    field_simp
    ring
  have b₀ := prior_nn hb'.1
  have B₀ := prior_nn s.hn.1
  have hb₂ : priorRatio (leftN s.ht a) a ≤ rd bh := by
    refine b.2.trans ?_
    rw [prior_eq,ebh,rd_sub,rd_one,←rd_sub,←rd_sub]
    exact sub_le_sub (rat_up ok c₄) le_rfl
  have hB₁ : rd Bl ≤ priorRatio a p := by
    refine le_trans ?_ B.1
    rw [prior_eq,eBl,rd_sub,rd_one,←rd_sub]
    exact sub_le_sub (rat_dn ok c₃) le_rfl
  have hBl := rd_pos c₂
  constructor
  · rcases h₃ with h₃|⟨⟨k₀,k₁,k₂⟩,k₃,k₄⟩
    · refine le_trans (rd_mono h₃) ?_
      rw [show rd 0=0 by norm_num [rd]]
      exact half_nn _
    refine (rd_mono k₄).trans (risk_dn rk f hg (above_w k₃) (above_ok ok k₃ ?_))
    have hB₂ : priorRatio a p ≤ rd Bh := by
      refine B.2.trans ?_
      rw [prior_eq,eBh,rd_sub,rd_one,←rd_sub]
      exact sub_le_sub (rat_up ok k₁) le_rfl
    have hb₁ : rd bl ≤ priorRatio (leftN s.ht a) a := by
      refine le_trans ?_ b.1
      rw [prior_eq,ebl,rd_sub,rd_one,←rd_sub,←rd_sub]
      exact sub_le_sub (rat_dn ok k₂) le_rfl
    have hBh := rd_pos k₀
    have e₂ := quot_west bl k₀
    rw [e₂,e]
    refine (mul_le_mul_of_nonneg_right hb₁ (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ b₀.le)
    exact add_le_add le_rfl (one_div_le_one_div_of_le B₀ hB₂)
  refine (risk_up rk f hg (below_w h₁) (below_ok ok h₁ ?_)).trans (rd_mono h₂)
  have e₂ := quot_west bh c₂
  rw [e₂,e]
  refine (mul_le_mul_of_nonneg_left ?_ b₀.le).trans (mul_le_mul_of_nonneg_right hb₂ (by positivity))
  exact add_le_add le_rfl (one_div_le_one_div_of_le hBl hB₁)

theorem weight_ratio (h : p < q) : weight p q = Q₀ p*(1-ratioQ p q) := by
  have e : ratioQ p q = Q₀ q/Q₀ p := rfl
  have h₀ : 0 < Q₀ p := Geo.tpos _ _
  rw [weight_tail h,e]
  field_simp

theorem east_ok {o : OT} (ok : t.OK) (rk : r.OK) (oo : o.OK) (s : Spot (real G) T a p q) (hp : x.k.c.re.has p)
    (n : Near s x) (hv : 0.0102 ≤ rd (r.v 0)) (h : eastTest t r o x = true) :
    x.east.re.has (halfPaid (signal T p q)) := by
  obtain ⟨hr,hr'⟩ := rightN_spec s.ht q
  have ho := orientations_of_passages all_passages103
  have v := (pair s.ht (ho T s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw s.ha s.hp s.hq s.hn s.hm).2
  simp only [eastTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨f₀,f₁⟩ := fr_ok ok h₁ hp n.R
  rw [show p+(q-p)=q by ring] at f₁
  set f := frI t x.k.c ⟨x.k.R₀,x.k.S₀⟩ with ef
  have g₁ : rd f.lo ≤ ratioQ p q := f₁.1
  have g₂ : ratioQ p q ≤ rd f.hi := f₁.2
  have g₀ : 0 < ratioQ p q := div_pos (Geo.tpos classical _) (Geo.tpos classical _)
  have r₀ : rd 0 = 0 := by norm_num [rd]
  have h₄ : 0 < rd (2097152000-f.hi) := rd_pos (by omega)
  rw [rd_sub,rd_one] at h₄
  have wp : 0 < Q₀ p := Geo.tpos _ _
  have wq : 0 < Q₀ q := Geo.tpos _ _
  have eq : Q₀ q = Q₀ p*ratioQ p q := by
    have e : ratioQ p q = Q₀ q/Q₀ p := rfl
    rw [e]
    field_simp
  split_ifs at h₃ with c
  · have c' := rd_mono c
    rw [show rd 44040192000 = 21 by norm_num [rd]] at c'
    have b₂ : p ≤ 21 := hp.2.trans c'
    have hn := n.front b₂
    have hq : q ∈ Icc (0:ℝ) 34.5 := ⟨s.hw.1.trans s.hm.1.le,by linarith only [b₂,v.width]⟩
    have F : Faced (rd (r.v 0)) (signal T p q) (μ T q (rightN s.ht q)-μ T p q)
        (weight q (rightN s.ht q)/weight p q) :=
      ⟨T,s.ht,p,q,_,s.hp,s.hq,hr,s.hm,hr',⟨by linarith only [hq.1],hq.2⟩,rfl,
        (mom_le s.ht s.hp s.hq s.hm s.hw.2 (by linarith only [hq.1])).trans hv,
        (mom_le s.ht s.hq hr hr' hq.2 (by linarith only [hq.1,hr'.1])).trans hv,.inl ⟨hq.1,rfl,rfl⟩⟩
    have hg : x.V₂.gap.re.has (μ T q (rightN s.ht q)-μ T p q) := by
      have := hn.1
      rwa [gap_eq] at this
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h₃
    obtain ⟨k₁,k₂,k₃,k₄⟩ := h₃
    have hq₂ : x.at₂.re.has q := by
      have h' := IS.plus_ok (A:=x.k.c) hp n.R
      rwa [show p+(q-p)=q by ring] at h'
    obtain ⟨m₀,m₁⟩ := fr_ok ok k₁ hq₂ (v:=rightN s.ht q-q) hn.2.2.2.2.2
    rw [show q+(rightN s.ht q-q)=rightN s.ht q by ring] at m₁
    set f' := frI t x.at₂ x.V₂.right with ef'
    have n₁ : rd f'.lo ≤ ratioQ q (rightN s.ht q) := m₁.1
    have n₂ : ratioQ q (rightN s.ht q) ≤ rd f'.hi := m₁.2
    have n₃ : ratioQ q (rightN s.ht q) ≤ 1 :=
      (div_le_one wq).mpr (tail_anti hr'.1.le)
    have e : weight q (rightN s.ht q)/weight p q =
        ratioQ p q/(1-ratioQ p q)*(1-ratioQ q (rightN s.ht q)) := by
      rw [weight_ratio hr'.1,weight_ratio s.hm.1,eq]
      have : 0 < 1-ratioQ p q := by linarith only [g₂,h₄]
      field_simp
      try ring
    have pos : 0 < 1-ratioQ p q := by linarith only [g₂,h₄]
    constructor
    · rcases k₄ with h₅|⟨h₅,h₆⟩
      · refine le_trans (rd_mono h₅) ?_
        rw [r₀]
        exact half_nn _
      refine (rd_mono h₆).trans (risk_dn rk F hg (above_w h₅) (above_ok ok h₅ ?_))
      have pl : 0 < 1-rd f.lo := by linarith only [g₁,pos]
      have e₂ : ((f.lo*(2097152000-f'.hi):ℤ):ℝ)/((2097152000*(2097152000-f.lo):ℤ):ℝ) =
          rd f.lo/(1-rd f.lo)*(1-rd f'.hi) := by
        have e₃ : (2097152000:ℝ)-f.lo = 2097152000*(1-rd f.lo) := by unfold rd;ring
        have e₄ : (2097152000:ℝ)-f'.hi = 2097152000*(1-rd f'.hi) := by unfold rd;ring
        push_cast
        rw [e₃,e₄]
        have e₅ : (f.lo:ℝ) = 2097152000*rd f.lo := by unfold rd;ring
        rw [e₅]
        field_simp
        try ring
      rw [e₂,e]
      refine (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl n₂) (div_nonneg f₀ pl.le)).trans
        (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr n₃))
      exact div_le_div₀ g₀.le g₁ pos (sub_le_sub le_rfl g₁)
    refine (risk_up rk F hg (below_w k₂) (below_ok ok k₂ ?_)).trans (rd_mono k₃)
    have e₂ : ((f.hi*(2097152000-f'.lo):ℤ):ℝ)/((2097152000*(2097152000-f.hi):ℤ):ℝ) =
        rd f.hi/(1-rd f.hi)*(1-rd f'.lo) := by
      have e₃ : (2097152000:ℝ)-f.hi = 2097152000*(1-rd f.hi) := by unfold rd;ring
      have e₄ : (2097152000:ℝ)-f'.lo = 2097152000*(1-rd f'.lo) := by unfold rd;ring
      push_cast
      rw [e₃,e₄]
      have e₅ : (f.hi:ℝ) = 2097152000*rd f.hi := by unfold rd;ring
      rw [e₅]
      field_simp
      try ring
    rw [e₂,e]
    refine (mul_le_mul_of_nonneg_right (div_le_div₀ (g₀.le.trans g₂) g₂ h₄ (sub_le_sub le_rfl g₂))
      (sub_nonneg.mpr n₃)).trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl n₁)
        (div_nonneg (g₀.le.trans g₂) h₄.le))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h₃
  obtain ⟨k₁,k₂,k₃⟩ := h₃
  constructor
  · refine le_trans (rd_mono k₃) ?_
    rw [r₀]
    exact half_nn _
  have tp := (twin_packets s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm).2.2
  refine (oo.out _ _ (below_w k₁) _ _ tp (below_ok ok k₁ ?_)).trans (rd_mono k₂)
  have pos : 0 < 1-ratioQ p q := by linarith only [g₂,h₄]
  have e₂ : ((f.hi:ℤ):ℝ)/((2097152000-f.hi:ℤ):ℝ) = rd f.hi/(1-rd f.hi) := by
    have e₃ : (2097152000:ℝ)-f.hi = 2097152000*(1-rd f.hi) := by unfold rd;ring
    push_cast
    rw [e₃]
    have e₅ : (f.hi:ℝ) = 2097152000*rd f.hi := by unfold rd;ring
    rw [e₅,mul_div_mul_left _ _ (by norm_num)]
  rw [e₂,weight_ratio s.hm.1,eq,mul_div_mul_left _ _ wp.ne']
  exact div_le_div₀ (g₀.le.trans g₂) g₂ h₄ (sub_le_sub le_rfl g₂)

theorem side_ok {o : OT} (ok : t.OK) (rk : r.OK) (oo : o.OK) (s : Spot (real G) T a p q) (hp : x.k.c.re.has p)
    (n : Near s x) (h : sideTest t r o x = true) : Sided T a p q (x.tc t d) := by
  simp only [sideTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have hv : 0.0102 ≤ rd (r.v 0) := le_trans (by norm_num [rd]) (rd_mono h.1)
  exact ⟨west_ok ok rk s hp n hv h.2.1,east_ok ok rk oo s hp n hv h.2.2⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
