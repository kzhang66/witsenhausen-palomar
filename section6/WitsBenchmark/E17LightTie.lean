/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColReal_M

@[expose] public section

/-! E.17, light route: the integer bound of the offset from the tie equation, and its soundness
through `tie_bounds`. The risk of a half line is read from tables whose meaning is `Faced`: a
statement about consecutive jumps of a canonical optimum with a bound for the two variances.
The mass ratio is enclosed with its true extremes `B/j` and `b/J`. -/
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

variable {G : Book} {T : ℝ → ℝ} {a p q : ℝ} {t : Tabs} {r x y v : ℝ} {Φ : Measure ℝ}

/-! ### Risk tables -/
/-- `Φ` is one of the two facing laws of three consecutive jumps, `y` the gap, `r` the mass
ratio seen from `Φ`, and both cells have variance at most `v`. -/
def Faced (v : ℝ) (Φ : Measure ℝ) (y r : ℝ) : Prop :=
  ∃ T ∈ classical.canonical, ∃ a p q : ℝ, a ∈ jumps T ∧ p ∈ jumps T ∧ q ∈ jumps T ∧
    MatrixProof.Next T a p ∧ MatrixProof.Next T p q ∧ p ∈ Icc (-34.5:ℝ) 34.5 ∧
    y = μ T p q-μ T a p ∧ rawMoment (centered T a p) 2 ≤ v ∧ rawMoment (centered T p q) 2 ≤ v ∧
    ((0 ≤ p ∧ Φ = signal T a p ∧ r = weight p q/weight a p) ∨
      (Φ = Adjacent.turn (signal T p q) 0 ∧ r = weight a p/weight p q))

/-- The packet that the project already bounds: `face_paid` gives table entries. -/
theorem Faced.packet (h : Faced v Φ y r) : facingPacket Φ y r := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,rfl,_,_,h⟩ := h
  have ho := orientations_of_passages all_passages103
  rcases h with ⟨h₀,rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (twin_packets ht ho canonical_main later132 ⟨h₀,hw.2⟩ ha hp hq hn hm).1
  exact previous_packet ht ho canonical_main later132 hw ha hp hq hn hm

/-- Every pair of spans that passes `faceCharge` is a risk fact. -/
theorem Faced.paid (h : Faced v Φ y r) {A B : Span} (hg : A.has y) (hl : 4.2 ≤ A.lo)
    (hr : B.has r) (hp : 0 ≤ B.lo) : (faceCharge A B).has (halfPaid Φ) :=
  face_paid h.packet hg hl hr hp

def xr (k : ℤ) (w : ℕ) : ℝ := (k:ℝ)/10+(w:ℝ)/5120
def chordUp (w : ℕ) (f g : ℤ) : ℤ := cup (mix w f g) 512
def chordDn (w : ℕ) (f g : ℤ) : ℤ := (mix w f g)/512

structure RTabs where
  v : ℕ → ℤ
  hi : ℕ → ℤ → ℤ → ℤ
  lo : ℕ → ℤ → ℤ → ℤ

/-- Meaning of the risk tables: class `c` (a variance bound), gap `i/100`, log ratio `k/10`. -/
structure RTabs.OK (t : RTabs) : Prop where
  hi : ∀ (c : ℕ) (i k : ℤ) (w : ℕ), w ≤ 512 → ∀ (Φ : Measure ℝ) (y r : ℝ), Faced (rd (t.v c)) Φ y r →
    (i:ℝ)/100 ≤ y → r ≤ Real.exp (xr k w) →
      halfPaid Φ ≤ rd (chordUp w (t.hi c i k) (t.hi c i (k+1)))
  lo : ∀ (c : ℕ) (i k : ℤ) (w : ℕ), w ≤ 512 → ∀ (Φ : Measure ℝ) (y r : ℝ), Faced (rd (t.v c)) Φ y r →
    y ≤ (i:ℝ)/100 → Real.exp (xr k w) ≤ r →
      rd (chordDn w (t.lo c i k) (t.lo c i (k+1))) ≤ halfPaid Φ

def gdn (z : ℤ) : ℤ := z/20971520
def gup (z : ℤ) : ℤ := cup z 20971520
theorem gdn_le (z : ℤ) : (gdn z:ℝ)/100 ≤ rd z := by
  have h := floor_le (n:=z) (d:=20971520) (by norm_num)
  unfold gdn rd
  push_cast at h
  linarith only [h]
theorem le_gup (z : ℤ) : rd z ≤ (gup z:ℝ)/100 := by
  have h := le_cup (n:=z) (d:=20971520) (by norm_num)
  unfold gup rd
  push_cast at h
  linarith only [h]

/-- A grid point for the ratio `b/j`: `exp (th n w)`. -/
structure Rat where
  n : ℕ
  w : ℕ

theorem th_xr (n w : ℕ) : th n w = xr ((n:ℤ)-20) w := by unfold th tn xr;push_cast;ring
theorem th_turn {n w : ℕ} (hw : w ≤ 512) : -th n w = xr (19-(n:ℤ)) (512-w) := by
  unfold th tn xr
  rw [Nat.cast_sub hw]
  push_cast
  ring

/-- `u` is above every ratio of the frame, `d` below. -/
def ratioTest (t : Tabs) (h h' : Hint) (d u : Rat) : Bool :=
  decide (d.n < 180 ∧ d.w ≤ 512 ∧ u.n < 180 ∧ u.w ≤ 512 ∧
    upx h'.s (upx (t.pu h'.n h'.w) (t.pu h.n h.w)) ≤ dnx h.s (dnx (t.pl u.n u.w) (t.pl u.n u.w)) ∧
    upx h'.s (upx (t.pu d.n d.w) (t.pu d.n d.w)) ≤ dnx h.s (dnx (t.pl h.n h.w) (t.pl h'.n h'.w)))

theorem half_sq (x : ℝ) : Real.exp (x/2)*Real.exp (x/2) = Real.exp x := by
  rw [←Real.exp_add];ring_nf

theorem dn_ok {a b : ℤ} {A B : ℝ} (h₁ : rd a ≤ A) (h₂ : rd b ≤ B) (ha : 0 ≤ rd a) (hB : 0 ≤ B) :
    rd (dn a b) ≤ A*B := (rd_dn a b).trans ((mul_le_mul_of_nonneg_left h₂ ha).trans
      (mul_le_mul_of_nonneg_right h₁ hB))
theorem up_ok {a b : ℤ} {A B : ℝ} (h₁ : A ≤ rd a) (h₂ : B ≤ rd b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A*B ≤ rd (up a b) := (mul_le_mul h₁ h₂ hB (hA.trans h₁)).trans (rd_up a b)

theorem dnx_ok {a b : ℤ} {A B : ℝ} (h₁ : rx a ≤ A) (h₂ : rx b ≤ B) (ha : 0 ≤ rx a) (hB : 0 ≤ B) :
    rx (dnx a b) ≤ A*B := (rx_dnx a b).trans ((mul_le_mul_of_nonneg_left h₂ ha).trans
      (mul_le_mul_of_nonneg_right h₁ hB))
theorem upx_ok {a b : ℤ} {A B : ℝ} (h₁ : A ≤ rx a) (h₂ : B ≤ rx b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A*B ≤ rx (upx a b) := (mul_le_mul h₁ h₂ hB (hA.trans h₁)).trans (rx_upx a b)

/-- The true mass ratio lies between the two grid points. The extremes are `b/J` and `B/j`. -/
theorem ratio_ok (ok : t.OK) (s : Spot G T a p q) {k : Ctx} (kn : Known s k) {Z : IB}
    (hz : Z.re.holds (stats T a p q)) {h h' : Hint} {d u : Rat} (h₀ : Z.sane k = true)
    (h₁ : h.fits t Z.gap = true) (h₂ : h'.fits t Z.gap = true)
    (h₃ : lowTest t k Z h = true) (h₄ : highTest t k Z h' = true) (h₅ : ratioTest t h h' d u = true) :
    Real.exp (th d.n d.w) ≤ weight a p/weight p q ∧ weight a p/weight p q ≤ Real.exp (th u.n u.w) := by
  have ho := orientations_of_passages all_passages103
  obtain ⟨valid,hit⟩ := frame_ok ok s kn hz h₀ h₁ h₂ h₃ h₄
  have hb := (coefficient_range (pair s.ht (ho T s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    s.hw s.ha s.hp s.hq s.hn s.hm).1 s.hw.2).2
  have h₆ := actual_trace s.ht (ho T s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    s.hw s.ha s.hp s.hq s.hn s.hm
  obtain ⟨B,J⟩ := ForceFrame.costs valid hit hb h₆
  change priorRatio a p ∈ Icc (big h.s h.n h.w) (big h'.s h'.n h'.w) at B
  change 1-ratioQ p q ∈ Icc (small h.s h.n h.w) (small h'.s h'.n h'.w) at J
  simp only [Hint.fits,Bool.and_eq_true,decide_eq_true_eq] at h₁ h₂
  obtain ⟨⟨hs,hn,hw,_⟩,_⟩ := h₁
  obtain ⟨⟨hs',hn',hw',_⟩,_⟩ := h₂
  simp only [ratioTest,decide_eq_true_eq] at h₅
  obtain ⟨dn₁,dw,un,uw,e₁,e₂⟩ := h₅
  have hQ : 0 < Q₀ p := Geo.tpos _ _
  have he : weight a p/weight p q = priorRatio a p/(1-ratioQ p q) := by
    have e₃ : 1-ratioQ p q = (Q₀ p-Q₀ q)/Q₀ p := by
      have e₅ : ratioQ p q = Q₀ q/Q₀ p := rfl
      rw [e₅]
      field_simp
    have e₄ : priorRatio a p = (Q₀ a-Q₀ p)/Q₀ p := rfl
    rw [weight_tail s.hn.1,weight_tail s.hm.1,e₃,e₄,div_div_div_cancel_right₀ hQ.ne']
  have sp := rd_pos hs
  have sp' := rd_pos hs'
  have ex (x : ℝ) := Real.exp_pos x
  have pj : 0 < small h.s h.n h.w := mul_pos sp (ex _)
  have pb : 0 < big h.s h.n h.w := mul_pos sp (ex _)
  have pJ : 0 < 1-ratioQ p q := pj.trans_le J.1
  have t₁ : rd h'.s*(Real.exp (th h'.n h'.w/2)*Real.exp (th h.n h.w/2)) ≤ rd h.s*Real.exp (th u.n u.w) := by
    refine (mul_le_mul_of_nonneg_left (upx_ok (ok.pu _ _ hn' hw') (ok.pu _ _ hn hw) (ex _).le (ex _).le) sp'.le).trans ?_
    refine (rd_upx _ _).trans ((rd_mono e₁).trans ((rd_dnx _ _).trans (mul_le_mul_of_nonneg_left ?_ sp.le)))
    rw [←half_sq]
    exact dnx_ok (ok.pl _ _ un uw) (ok.pl _ _ un uw) (ok.pp _ _) (ex _).le
  have t₂ : rd h'.s*Real.exp (th d.n d.w) ≤ rd h.s*(Real.exp (th h.n h.w/2)*Real.exp (th h'.n h'.w/2)) := by
    rw [←half_sq]
    refine (mul_le_mul_of_nonneg_left (upx_ok (ok.pu _ _ dn₁ dw) (ok.pu _ _ dn₁ dw) (ex _).le (ex _).le) sp'.le).trans ?_
    refine (rd_upx _ _).trans ((rd_mono e₂).trans ((rd_dnx _ _).trans (mul_le_mul_of_nonneg_left ?_ sp.le)))
    exact dnx_ok (ok.pl _ _ hn hw) (ok.pl _ _ hn' hw') (ok.pp _ _) (ex _).le
  rw [he]
  constructor
  · rw [le_div_iff₀ pJ]
    refine (mul_le_mul_of_nonneg_left J.2 (ex _).le).trans (le_trans ?_ B.1)
    have h₇ : Real.exp (th h'.n h'.w/2)*Real.exp (-(th h'.n h'.w/2)) = 1 := by
      rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc Real.exp (th d.n d.w)*small h'.s h'.n h'.w
        = (rd h'.s*Real.exp (th d.n d.w))*Real.exp (-(th h'.n h'.w/2)) := by unfold small;ring
      _ ≤ (rd h.s*(Real.exp (th h.n h.w/2)*Real.exp (th h'.n h'.w/2)))*Real.exp (-(th h'.n h'.w/2)) :=
        mul_le_mul_of_nonneg_right t₂ (ex _).le
      _ = big h.s h.n h.w*(Real.exp (th h'.n h'.w/2)*Real.exp (-(th h'.n h'.w/2))) := by unfold big;ring
      _ = big h.s h.n h.w := by rw [h₇,mul_one]
  rw [div_le_iff₀ pJ]
  refine B.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left J.1 (ex _).le))
  have h₇ : Real.exp (th h.n h.w/2)*Real.exp (-(th h.n h.w/2)) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  calc big h'.s h'.n h'.w
      = big h'.s h'.n h'.w*(Real.exp (th h.n h.w/2)*Real.exp (-(th h.n h.w/2))) := by rw [h₇,mul_one]
    _ = (rd h'.s*(Real.exp (th h'.n h'.w/2)*Real.exp (th h.n h.w/2)))*Real.exp (-(th h.n h.w/2)) := by unfold big;ring
    _ ≤ (rd h.s*Real.exp (th u.n u.w))*Real.exp (-(th h.n h.w/2)) := mul_le_mul_of_nonneg_right t₁ (ex _).le
    _ = Real.exp (th u.n u.w)*small h.s h.n h.w := by unfold small;ring

/-! ### The two faces of the box -/
/-- A missing lower entry of the table is a very negative number; zero is always a lower bound. -/
theorem floor_nn {z : ℤ} (h : rd z ≤ halfPaid Φ) : rd (max 0 z) ≤ halfPaid Φ := by
  rw [rd_max]
  exact max_le (le_trans (by norm_num [rd]) (integral_nonneg fun _ => sq_nonneg _ : 0 ≤ halfPaid Φ)) h

/-- Risk of `signal T a p` on the positive half line (ratio `j/b`). -/
def face₁ (r : RTabs) (c : ℕ) (g : IS) (d u : Rat) : IS :=
  ⟨max 0 (chordDn (512-u.w) (r.lo c (gup g.hi) (19-u.n)) (r.lo c (gup g.hi) (19-u.n+1))),
    chordUp (512-d.w) (r.hi c (gdn g.lo) (19-d.n)) (r.hi c (gdn g.lo) (19-d.n+1))⟩
/-- Risk of the reflected `signal T p q` on the positive half line (ratio `b/j`). -/
def face₂ (r : RTabs) (c : ℕ) (g : IS) (d u : Rat) : IS :=
  ⟨max 0 (chordDn d.w (r.lo c (gup g.hi) (d.n-20)) (r.lo c (gup g.hi) (d.n-20+1))),
    chordUp u.w (r.hi c (gdn g.lo) (u.n-20)) (r.hi c (gdn g.lo) (u.n-20+1))⟩

theorem faces_ok {r : RTabs} (rk : r.OK) (s : Spot G T a p q) {g : IS} {c : ℕ} {d u : Rat}
    (dw : d.w ≤ 512) (uw : u.w ≤ 512) (hg : g.re.has (μ T p q-μ T a p))
    (hd : Real.exp (th d.n d.w) ≤ weight a p/weight p q)
    (hu : weight a p/weight p q ≤ Real.exp (th u.n u.w))
    (v₁ : rawMoment (centered T a p) 2 ≤ rd (r.v c)) (v₂ : rawMoment (centered T p q) 2 ≤ rd (r.v c)) :
    (face₁ r c g d u).re.has (halfPaid (signal T a p)) ∧
    (face₂ r c g d u).re.has (halfPaid (Adjacent.turn (signal T p q) 0)) := by
  have hw : p ∈ Icc (-34.5:ℝ) 34.5 := ⟨by linarith only [s.hw.1],s.hw.2⟩
  have f₁ : Faced (rd (r.v c)) (signal T a p) (μ T p q-μ T a p) (weight p q/weight a p) :=
    ⟨T,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw,rfl,v₁,v₂,.inl ⟨s.hw.1,rfl,rfl⟩⟩
  have f₂ : Faced (rd (r.v c)) (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p)
      (weight a p/weight p q) :=
    ⟨T,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw,rfl,v₁,v₂,.inr ⟨rfl,rfl⟩⟩
  have g₁ := (gdn_le g.lo).trans hg.1
  have g₂ := hg.2.trans (le_gup g.hi)
  have wa : 0 < weight a p := interval_mass_pos classical s.hn.1
  have wb : 0 < weight p q := interval_mass_pos classical s.hm.1
  have wi : weight p q/weight a p = (weight a p/weight p q)⁻¹ := (inv_div _ _).symm
  have hr : 0 < weight a p/weight p q := div_pos wa wb
  have k₁ : weight p q/weight a p ≤ Real.exp (xr (19-(d.n:ℤ)) (512-d.w)) := by
    rw [wi,←th_turn dw,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hd
  have k₂ : Real.exp (xr (19-(u.n:ℤ)) (512-u.w)) ≤ weight p q/weight a p := by
    rw [wi,←th_turn uw,Real.exp_neg]
    exact inv_anti₀ hr hu
  rw [th_xr] at hd hu
  exact ⟨⟨floor_nn (rk.lo c _ _ _ (Nat.sub_le _ _) _ _ _ f₁ g₂ k₂),rk.hi c _ _ _ (Nat.sub_le _ _) _ _ _ f₁ g₁ k₁⟩,
    floor_nn (rk.lo c _ _ _ dw _ _ _ f₂ g₂ hd),rk.hi c _ _ _ uw _ _ _ f₂ g₁ hu⟩

/-! ### The tie -/
/-- Per source interval: the risks of the two outer half lines, the variance class, and tables for
the distance of the cut from the mean of a cell and for the source variance of a cell. -/
structure TC where
  west : IS
  east : IS
  c : ℕ
  loL : ℤ → ℤ
  hiL : ℤ → ℤ
  vaL : ℤ → ℤ
  loR : ℤ → ℤ
  hiR : ℤ → ℤ
  vaR : ℤ → ℤ

structure TC.Num (m : TC) (k : Ctx) : Prop where
  left_lo : ∀ (z : ℤ) (a p : ℝ), k.c.re.has p → a < p → rd z ≤ p-a →
    0 ≤ rd (m.loL z) ∧ rd (m.loL z) ≤ |p-meanX classical a p|
  left_hi : ∀ (z : ℤ) (a p : ℝ), z ≤ k.U₀ → k.c.re.has p → a < p → p-a ≤ rd z →
    |p-meanX classical a p| ≤ rd (m.hiL z) ∧ Outer.Debit.Source.variance classical a p ≤ rd (m.vaL z)
  right_lo : ∀ (z : ℤ) (p q : ℝ), k.c.re.has p → p < q → rd z ≤ q-p →
    0 ≤ rd (m.loR z) ∧ rd (m.loR z) ≤ |p-meanX classical p q|
  right_hi : ∀ (z : ℤ) (p q : ℝ), z ≤ k.S₀ → k.c.re.has p → p < q → q-p ≤ rd z →
    |p-meanX classical p q| ≤ rd (m.hiR z) ∧ Outer.Debit.Source.variance classical p q ≤ rd (m.vaR z)

structure Sided (T : ℝ → ℝ) (a p q : ℝ) (m : TC) : Prop where
  west : m.west.re.has (halfPaid (Adjacent.turn (signal T a p) 0))
  east : m.east.re.has (halfPaid (signal T p q))

def credLo (x : ℤ) : ℤ := (84*dn x x)/100000
def credHi (x v : ℤ) : ℤ := cup (168*up x x+84*v) 100000

theorem credit_ok {x y v : ℤ} {V : ℝ} (hV : V = rd v) :
    rd (credLo x) ≤ (credit ⟨rd x,rd y⟩ V).lo ∧ (credit ⟨rd x,rd y⟩ V).hi ≤ rd (credHi y v) := by
  subst hV
  constructor
  · refine (rd_floor (by norm_num)).trans ?_
    have h := rd_dn x x
    change _ ≤ 0.04*0.021*(rd x)^2
    have e : ((84*dn x x:ℤ):ℝ)/((100000:ℤ)*2097152000) = 0.00084*rd (dn x x) := by unfold rd;push_cast;ring
    rw [e]
    linarith only [h]
  refine le_trans ?_ (rd_cup (by norm_num))
  have h := rd_up y y
  change 0.04*(0.042*(rd y)^2+(0.042-0.021)*rd v) ≤ _
  have e : ((168*up y y+84*v:ℤ):ℝ)/((100000:ℤ)*2097152000) = 0.00168*rd (up y y)+0.00084*rd v := by
    unfold rd;push_cast;ring
  rw [e]
  linarith only [h]

def tieLo (r : RTabs) (m : TC) (Z : IB) (d u : Rat) : ℤ :=
  (face₂ r m.c Z.gap d u).lo+m.east.lo-min 629145600 (m.west.hi+(face₁ r m.c Z.gap d u).hi+247464)
    +credLo (m.loL Z.left.lo)-credHi (m.hiR Z.right.hi) (m.vaR Z.right.hi)
def tieHi (r : RTabs) (m : TC) (Z : IB) (d u : Rat) : ℤ :=
  min 629145600 ((face₂ r m.c Z.gap d u).hi+m.east.hi+247464)-(m.west.lo+(face₁ r m.c Z.gap d u).lo)
    +credHi (m.hiL Z.left.hi) (m.vaL Z.left.hi)-credLo (m.loR Z.right.lo)

/-- Division of the tie value by `0.08*g`. -/
def divLo (g : IS) (s : ℤ) : ℤ := s*26214400000/(if 0 ≤ s then g.hi else g.lo)
def divHi (g : IS) (s : ℤ) : ℤ := cup (s*26214400000) (if 0 ≤ s then g.lo else g.hi)

theorem div_eq {s g : ℤ} (hg : 0 < g) :
    ((s*26214400000:ℤ):ℝ)/(g*2097152000) = rd s/(0.08*rd g) := by
  have h : (0:ℝ) < g := by exact_mod_cast hg
  unfold rd
  push_cast
  field_simp
  ring

theorem scale_ok {g : IS} {l h : ℤ} {C : Span} (g₀ : 0 < g.lo) (g₁ : g.lo ≤ g.hi)
    (hl : rd l ≤ C.lo) (hh : C.hi ≤ rd h) : IntervalScale g.re (IS.mk (divLo g l) (divHi g h)).re C := by
  have p₀ := rd_pos g₀
  have p₁ := rd_pos (g₀.trans_le g₁)
  have pm := rd_mono g₁
  have q₀ : 0 < 0.08*rd g.lo := by positivity
  have q₁ : 0 < 0.08*rd g.hi := by positivity
  have qm : 0.08*rd g.lo ≤ 0.08*rd g.hi := by linarith only [pm]
  have L : 0.08*rd g.lo*rd (divLo g l) ≤ rd l ∧ 0.08*rd g.hi*rd (divLo g l) ≤ rd l := by
    unfold divLo
    split_ifs with hs
    · have h₁ := rd_floor (n:=l*26214400000) (g₀.trans_le g₁)
      rw [div_eq (g₀.trans_le g₁),le_div_iff₀ q₁] at h₁
      have h₂ := rd_nonneg hs
      refine ⟨?_,by linarith only [h₁]⟩
      rcases le_total 0 (rd (l*26214400000/g.hi)) with h₃|h₃
      · nlinarith only [h₁,h₃,qm]
      nlinarith only [h₂,h₃,q₀]
    have h₁ := rd_floor (n:=l*26214400000) g₀
    rw [div_eq g₀,le_div_iff₀ q₀] at h₁
    have h₂ : rd l ≤ 0 := by
      have := rd_mono (not_le.mp hs).le
      simpa only [rd,Int.cast_zero,zero_div] using this
    refine ⟨by linarith only [h₁],?_⟩
    have h₃ : rd (l*26214400000/g.lo) ≤ 0 := by
      by_contra h₄
      nlinarith only [h₁,h₂,not_le.mp h₄,q₀]
    nlinarith only [h₁,h₃,qm]
  have H : rd h ≤ 0.08*rd g.lo*rd (divHi g h) ∧ rd h ≤ 0.08*rd g.hi*rd (divHi g h) := by
    unfold divHi
    split_ifs with hs
    · have h₁ := rd_cup (n:=h*26214400000) g₀
      rw [div_eq g₀,div_le_iff₀ q₀] at h₁
      have h₂ := rd_nonneg hs
      refine ⟨by linarith only [h₁],?_⟩
      have h₃ : 0 ≤ rd (cup (h*26214400000) g.lo) := by
        by_contra h₄
        nlinarith only [h₁,h₂,not_le.mp h₄,q₀]
      nlinarith only [h₁,h₃,qm]
    have h₁ := rd_cup (n:=h*26214400000) (g₀.trans_le g₁)
    rw [div_eq (g₀.trans_le g₁),div_le_iff₀ q₁] at h₁
    have h₂ : rd h ≤ 0 := by
      have := rd_mono (not_le.mp hs).le
      simpa only [rd,Int.cast_zero,zero_div] using this
    refine ⟨?_,by linarith only [h₁]⟩
    rcases le_total 0 (rd (cup (h*26214400000) g.hi)) with h₃|h₃
    · nlinarith only [h₂,h₃,q₀]
    nlinarith only [h₁,h₃,qm]
  exact ⟨p₀,L.1.trans hl,L.2.trans hl,hh.trans H.1,hh.trans H.2⟩

def classTest (r : RTabs) (m : TC) (k : Ctx) : Bool :=
  decide (k.va.hi ≤ r.v m.c ∧ k.vb.hi ≤ r.v m.c)

/-- The integer tie bound of a box is a bound for the actual offset. -/
theorem tie_ok {r : RTabs} (ok : t.OK) (rk : r.OK) (s : Spot G T a p q) {k : Ctx} {m : TC}
    (num : k.Num) (kn : Known s k) (mn : m.Num k) (md : Sided T a p q m) {Z : IB}
    (hz : Z.re.holds (stats T a p q)) {h h' : Hint} {d u : Rat} (h₀ : Z.sane k = true)
    (h₁ : h.fits t Z.gap = true) (h₂ : h'.fits t Z.gap = true)
    (h₃ : lowTest t k Z h = true) (h₄ : highTest t k Z h' = true) (h₅ : ratioTest t h h' d u = true)
    (h₆ : classTest r m k = true) :
    (IS.mk (divLo Z.gap (tieLo r m Z d u)) (divHi Z.gap (tieHi r m Z d u))).re.has (stats T a p q).e := by
  have ho := orientations_of_passages all_passages103
  obtain ⟨hd,hu⟩ := ratio_ok ok s kn hz h₀ h₁ h₂ h₃ h₄ h₅
  simp only [ratioTest,decide_eq_true_eq] at h₅
  obtain ⟨_,dw,_,uw,_,_⟩ := h₅
  simp only [IB.sane,decide_eq_true_eq] at h₀
  obtain ⟨g₀,g₁,l₀,l₁,r₀,r₁,L₀,U₀,R₀,S₀⟩ := h₀
  simp only [classTest,decide_eq_true_eq] at h₆
  have hL : Z.left.re.has (p-a) := hz.2.2.2.2.1
  have hR : Z.right.re.has (q-p) := hz.2.2.2.2.2
  have hG : Z.gap.re.has (μ T p q-μ T a p) := hz.1
  -- variances
  obtain ⟨w,x⟩ := pair s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw s.ha s.hp s.hq s.hn s.hm
  have s₁ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    s.hw.1 (s.hn.1.le.trans s.hw.2) s.ha s.hp s.hn
  have s₂ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    (s.hw.1.trans s.hm.1.le) s.hw.2 s.hp s.hq s.hm
  have va := num.left (rd Z.left.lo) (rd Z.left.hi) (rd_mono L₀) (rd_mono U₀) (rd_pos l₀) (rd_mono l₁)
  have vb := num.right (rd Z.right.lo) (rd Z.right.hi) (rd_mono R₀) (rd_mono S₀) (rd_pos r₀) (rd_mono r₁)
  have v₁ : rawMoment (centered T a p) 2 ≤ rd (r.v m.c) :=
    (packet_variances s.ht w s₁ (source_variance_box kn.pos hL (rd_pos l₀))).2.trans
      (va.2.2.trans (rd_mono h₆.1))
  have v₂ : rawMoment (centered T p q) 2 ≤ rd (r.v m.c) := by
    have h₇ := (turned_variances s.ht x s₂ kn.pos hR (rd_pos r₀)).2.trans (vb.2.2.trans (rd_mono h₆.2))
    have he : rawMoment (Adjacent.turn (centered T p q) 0) 2 = rawMoment (centered T p q) 2 := by
      rw [rawMoment,Adjacent.turn,integral_map (by fun_prop)
        (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable]
      simp only [zero_sub,neg_sq,rawMoment]
    rwa [he] at h₇
  obtain ⟨f₁,f₂⟩ := faces_ok rk s dw uw hG hd hu v₁ v₂
  -- the two debits
  let W : Debit := ⟨⟨rd (m.loL Z.left.lo),rd (m.hiL Z.left.hi)⟩,rd (m.vaL Z.left.hi),m.west.re,
    (face₁ r m.c Z.gap d u).re⟩
  let U : Debit := ⟨⟨rd (m.loR Z.right.lo),rd (m.hiR Z.right.hi)⟩,rd (m.vaR Z.right.hi),
    (face₂ r m.c Z.gap d u).re,m.east.re⟩
  have a₁ := mn.left_lo Z.left.lo a p kn.pos s.hn.1 hL.1
  have a₂ := mn.left_hi Z.left.hi a p U₀ kn.pos s.hn.1 hL.2
  have a₃ := mn.right_lo Z.right.lo p q kn.pos s.hm.1 hR.1
  have a₄ := mn.right_hi Z.right.hi p q S₀ kn.pos s.hm.1 hR.2
  have tw : W.test T a p p := ⟨a₁.1,⟨a₁.2,a₂.1⟩,a₂.2,md.west,f₁⟩
  have tu : U.test T p q p := ⟨a₃.1,⟨a₃.2,a₄.1⟩,a₄.2,f₂,md.east⟩
  refine tie_bounds s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm tw tu hG ?_
  have c₁ := credit_ok (x:=m.loL Z.left.lo) (y:=m.hiL Z.left.hi) (v:=m.vaL Z.left.hi) rfl
  have c₂ := credit_ok (x:=m.loR Z.right.lo) (y:=m.hiR Z.right.hi) (v:=m.vaR Z.right.hi) rfl
  have cap : (0.30:ℝ) = rd 629145600 := by norm_num [rd]
  have rem : (0.000118:ℝ) ≤ rd 247464 := by norm_num [rd]
  apply scale_ok (lt_of_lt_of_le (by norm_num) g₀) g₁
  · change _ ≤ rd (face₂ r m.c Z.gap d u).lo+rd m.east.lo-
      min 0.30 (rd m.west.hi+rd (face₁ r m.c Z.gap d u).hi+0.000118)+(credit _ _).lo-(credit _ _).hi
    unfold tieLo
    rw [rd_sub,rd_add,rd_sub,rd_add,rd_min,rd_add,rd_add,←cap]
    have h₇ : min 0.30 (rd m.west.hi+rd (face₁ r m.c Z.gap d u).hi+0.000118) ≤
        min 0.30 (rd m.west.hi+rd (face₁ r m.c Z.gap d u).hi+rd 247464) :=
      min_le_min le_rfl (add_le_add le_rfl rem)
    exact sub_le_sub (add_le_add (sub_le_sub le_rfl h₇) c₁.1) c₂.2
  change min 0.30 (rd (face₂ r m.c Z.gap d u).hi+rd m.east.hi+0.000118)-
    (rd m.west.lo+rd (face₁ r m.c Z.gap d u).lo)+(credit _ _).hi-(credit _ _).lo ≤ _
  unfold tieHi
  rw [rd_sub,rd_add,rd_sub,rd_add,rd_min,rd_add,rd_add,←cap]
  have h₇ : min 0.30 (rd (face₂ r m.c Z.gap d u).hi+rd m.east.hi+0.000118) ≤
      min 0.30 (rd (face₂ r m.c Z.gap d u).hi+rd m.east.hi+rd 247464) :=
    min_le_min le_rfl (add_le_add le_rfl rem)
  exact sub_le_sub (add_le_add (sub_le_sub h₇ le_rfl) c₁.2) c₂.1

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
