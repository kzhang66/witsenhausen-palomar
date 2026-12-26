/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightSound

@[expose] public section

/-! E.17, light route: fixed-point numbers, the tables with their meaning, and the force bound of
one box. All numbers of the certificate are integers in units of `1/2097152000`, so the grids
`1/80`, `1/400`, `1/500` and the constants 8.4, 4.2, 0.61, 0.5 are exact. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

/-! ### Fixed point -/
def rd (z : ℤ) : ℝ := (z:ℝ)/2097152000
/-- Quotient rounded up, for a positive divisor. -/
def cup (n d : ℤ) : ℤ := -((-n)/d)
def dn (a b : ℤ) : ℤ := (a*b)/2097152000
def up (a b : ℤ) : ℤ := cup (a*b) 2097152000

variable {a b c d m n x y z : ℤ} {r s t u v w : ℝ}

theorem floor_le (hd : 0 < d) : ((n/d:ℤ):ℝ) ≤ (n:ℝ)/d := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ h]
  exact_mod_cast Int.ediv_mul_le n hd.ne'
theorem le_cup (hd : 0 < d) : (n:ℝ)/d ≤ (cup n d:ℤ) := by
  have h := floor_le (n:=-n) hd
  unfold cup
  push_cast at h ⊢
  rw [neg_div] at h
  linarith only [h]
theorem rd_mono (h : a ≤ b) : rd a ≤ rd b := by
  have h' : (a:ℝ) ≤ b := by exact_mod_cast h
  unfold rd
  exact div_le_div_of_nonneg_right h' (by norm_num)
theorem rd_le_iff : rd a ≤ rd b ↔ a ≤ b := by
  constructor
  · intro h
    unfold rd at h
    rw [div_le_div_iff_of_pos_right (by norm_num)] at h
    exact_mod_cast h
  exact rd_mono
theorem rd_pos (h : 0 < a) : 0 < rd a := by
  have h' : (0:ℝ) < a := by exact_mod_cast h
  unfold rd
  positivity
theorem rd_nonneg (h : 0 ≤ a) : 0 ≤ rd a := by
  have h' : (0:ℝ) ≤ a := by exact_mod_cast h
  unfold rd
  positivity
theorem rd_add (a b : ℤ) : rd (a+b) = rd a+rd b := by unfold rd;push_cast;ring
theorem rd_sub (a b : ℤ) : rd (a-b) = rd a-rd b := by unfold rd;push_cast;ring
theorem rd_neg (a : ℤ) : rd (-a) = -rd a := by unfold rd;push_cast;ring
theorem rd_max (a b : ℤ) : rd (max a b) = max (rd a) (rd b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (rd_mono h)]
  rw [max_eq_left h,max_eq_left (rd_mono h)]
theorem rd_min (a b : ℤ) : rd (min a b) = min (rd a) (rd b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (rd_mono h)]
  rw [min_eq_right h,min_eq_right (rd_mono h)]
theorem rd_dn (a b : ℤ) : rd (dn a b) ≤ rd a*rd b := by
  have h := floor_le (n:=a*b) (d:=2097152000) (by norm_num)
  unfold rd dn
  push_cast at h ⊢
  linarith only [h]
theorem rd_up (a b : ℤ) : rd a*rd b ≤ rd (up a b) := by
  have h := le_cup (n:=a*b) (d:=2097152000) (by norm_num)
  unfold rd up
  push_cast at h ⊢
  linarith only [h]
/-- A unit 2^20 times finer, for the exponential tables: the difference of the two roundings of a
mass must be far below one unit, because the last survival ratio itself is some hundred units. -/
def rx (z : ℤ) : ℝ := (z:ℝ)/2199023255552000
def dnx (a b : ℤ) : ℤ := (a*b)/2199023255552000
def upx (a b : ℤ) : ℤ := cup (a*b) 2199023255552000

theorem rd_dnx (a b : ℤ) : rd (dnx a b) ≤ rd a*rx b := by
  have h := floor_le (n:=a*b) (d:=2199023255552000) (by norm_num)
  unfold dnx rd rx
  push_cast at h ⊢
  rw [div_le_iff₀ (by norm_num)]
  refine h.trans (le_of_eq ?_)
  ring
theorem rd_upx (a b : ℤ) : rd a*rx b ≤ rd (upx a b) := by
  have h := le_cup (n:=a*b) (d:=2199023255552000) (by norm_num)
  unfold upx rd rx
  push_cast at h ⊢
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (le_of_eq ?_) h
  ring
theorem rx_dnx (a b : ℤ) : rx (dnx a b) ≤ rx a*rx b := by
  have h := floor_le (n:=a*b) (d:=2199023255552000) (by norm_num)
  unfold dnx rx
  push_cast at h ⊢
  rw [div_le_iff₀ (by norm_num)]
  refine h.trans (le_of_eq ?_)
  ring
theorem rx_upx (a b : ℤ) : rx a*rx b ≤ rx (upx a b) := by
  have h := le_cup (n:=a*b) (d:=2199023255552000) (by norm_num)
  unfold upx rx
  push_cast at h ⊢
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (le_of_eq ?_) h
  ring

/-- A quotient `n/d` in units: the value `rd (n/d)` is at most `n/(d*unit)`. -/
theorem rd_floor (hd : 0 < d) : rd (n/d) ≤ (n:ℝ)/(d*2097152000) := by
  have h := floor_le (n:=n) hd
  unfold rd
  rw [←div_div]
  exact div_le_div_of_nonneg_right h (by norm_num)
theorem rd_cup (hd : 0 < d) : (n:ℝ)/(d*2097152000) ≤ rd (cup n d) := by
  have h := le_cup (n:=n) hd
  unfold rd
  rw [←div_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-! ### Integer spans and boxes -/
structure IS where
  lo : ℤ
  hi : ℤ
deriving DecidableEq
structure IB where
  gap : IS
  off : IS
  dl : IS
  dr : IS
  left : IS
  right : IS
deriving DecidableEq

def IS.re (a : IS) : Span := ⟨rd a.lo,rd a.hi⟩
def IB.re (Z : IB) : Band := ⟨Z.gap.re,Z.off.re,Z.dl.re,Z.dr.re,Z.left.re,Z.right.re⟩
def IS.clip (a b : IS) : IS := ⟨max a.lo b.lo,min a.hi b.hi⟩
def IS.plus (a b : IS) : IS := ⟨a.lo+b.lo,a.hi+b.hi⟩
def IS.minus (a b : IS) : IS := ⟨a.lo-b.hi,a.hi-b.lo⟩
def IS.half (a : IS) : IS := ⟨a.lo/2,cup a.hi 2⟩
def IS.sub (a b : IS) : Bool := decide (b.lo ≤ a.lo) && decide (a.hi ≤ b.hi)
def IS.live (a : IS) : Bool := decide (a.lo ≤ a.hi)

theorem IS.clip_ok {A B : IS} (ha : A.re.has r) (hb : B.re.has r) : (A.clip B).re.has r := by
  constructor
  · change rd (max A.lo B.lo) ≤ r
    rw [rd_max];exact max_le ha.1 hb.1
  change r ≤ rd (min A.hi B.hi)
  rw [rd_min];exact le_min ha.2 hb.2
theorem IS.plus_ok {A B : IS} (ha : A.re.has r) (hb : B.re.has s) : (A.plus B).re.has (r+s) := by
  constructor
  · change rd (A.lo+B.lo) ≤ _
    rw [rd_add];exact add_le_add ha.1 hb.1
  change _ ≤ rd (A.hi+B.hi)
  rw [rd_add];exact add_le_add ha.2 hb.2
theorem IS.minus_ok {A B : IS} (ha : A.re.has r) (hb : B.re.has s) : (A.minus B).re.has (r-s) := by
  constructor
  · change rd (A.lo-B.hi) ≤ _
    rw [rd_sub];exact sub_le_sub ha.1 hb.2
  change _ ≤ rd (A.hi-B.lo)
  rw [rd_sub];exact sub_le_sub ha.2 hb.1
theorem IS.half_ok {A : IS} (ha : A.re.has r) : A.half.re.has (r/2) := by
  have h₁ := rd_floor (n:=A.lo) (d:=2) (by norm_num)
  have h₂ := rd_cup (n:=A.hi) (d:=2) (by norm_num)
  have h₃ : rd A.lo ≤ r := ha.1
  have h₄ : r ≤ rd A.hi := ha.2
  unfold rd at h₃ h₄
  push_cast at h₁ h₂
  constructor
  · change rd (A.lo/2) ≤ _
    linarith only [h₁,h₃]
  change _ ≤ rd (cup A.hi 2)
  linarith only [h₂,h₄]
theorem IS.sub_ok {A B : IS} (h : A.sub B = true) (ha : A.re.has r) : B.re.has r := by
  simp only [IS.sub,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨(rd_mono h.1).trans ha.1,ha.2.trans (rd_mono h.2)⟩
theorem IS.live_ok {A : IS} (ha : A.re.has r) : A.live = true :=
  decide_eq_true (rd_le_iff.mp (ha.1.trans ha.2))

/-! ### Tables -/
def tn (n : ℕ) : ℝ := ((n:ℝ)-20)/10
def th (n w : ℕ) : ℝ := tn n+(w:ℝ)/5120
/-- The product of the small far-field tables is in units `2^(-80)`. -/
def tiny (z : ℤ) : ℝ := (z:ℝ)/2^80

structure IC where
  low : ℤ
  high : ℤ
  lowL : ℤ
  highL : ℤ
  lowR : ℤ
  highR : ℤ
  cost : ℤ
def IC.re (c : IC) : Column :=
  ⟨rd c.low,rd c.high,rd c.lowL,rd c.highL,rd c.lowR,rd c.highR,rd c.cost⟩
def IC.join (c d : IC) : IC :=
  ⟨min c.low d.low,max c.high d.high,min c.lowL d.lowL,max c.highL d.highL,
    min c.lowR d.lowR,max c.highR d.highR,max c.cost d.cost⟩

/-- The column `c` is right at node `n` for every gap in `A`. -/
def ColOK (A : IS) (n : ℕ) (c : IC) : Prop :=
  ∀ (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ],
    Narrow ρ 0.0102 → Narrow ξ 0.0102 → ∀ g, A.re.has g → c.re.holds ρ ξ g (tn n)

theorem IC.join_left {c d : IC} {ρ ξ : Measure ℝ} {g : ℝ} (h : c.re.holds ρ ξ g t) :
    (c.join d).re.holds ρ ξ g t := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩,h₇⟩ := h
  exact ⟨⟨(rd_mono (min_le_left _ _)).trans h₁,h₂.trans (rd_mono (le_max_left _ _))⟩,
    ⟨(rd_mono (min_le_left _ _)).trans h₃,h₄.trans (rd_mono (le_max_left _ _))⟩,
    ⟨(rd_mono (min_le_left _ _)).trans h₅,h₆.trans (rd_mono (le_max_left _ _))⟩,
    h₇.trans (rd_mono (le_max_left _ _))⟩
theorem IC.join_right {c d : IC} {ρ ξ : Measure ℝ} {g : ℝ} (h : d.re.holds ρ ξ g t) :
    (c.join d).re.holds ρ ξ g t := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩,h₇⟩ := h
  exact ⟨⟨(rd_mono (min_le_right _ _)).trans h₁,h₂.trans (rd_mono (le_max_right _ _))⟩,
    ⟨(rd_mono (min_le_right _ _)).trans h₃,h₄.trans (rd_mono (le_max_right _ _))⟩,
    ⟨(rd_mono (min_le_right _ _)).trans h₅,h₆.trans (rd_mono (le_max_right _ _))⟩,
    h₇.trans (rd_mono (le_max_right _ _))⟩

/-- A wide column is the union over all cells of its range. -/
theorem ColOK.join {A B : IS} {n : ℕ} {c d : IC} (h : ColOK A n c) (h' : ColOK B n d)
    (m : B.lo ≤ A.hi) : ColOK ⟨A.lo,B.hi⟩ n (c.join d) := by
  intro ρ ξ _ _ hρ hξ g hg
  rcases le_total g (rd A.hi) with hh|hh
  · exact IC.join_left (h ρ ξ hρ hξ g ⟨hg.1,hh⟩)
  exact IC.join_right (h' ρ ξ hρ hξ g ⟨(rd_mono m).trans hh,hg.2⟩)

structure Ent where
  gap : IS
  node : ℕ
  col : IC

structure Tabs where
  qlo : ℤ → ℤ
  qhi : ℤ → ℤ
  pu : ℕ → ℕ → ℤ
  pl : ℕ → ℕ → ℤ
  mu : ℕ → ℕ → ℤ
  ml : ℕ → ℕ → ℤ
  kap : ℤ → ℤ
  ext : ℤ → ℤ
  cap : ℤ → ℤ
  far : ℤ → ℤ
  count : ℕ
  ent : ℕ → Ent

/-- What the tables say. Every field is a statement about the real functions of the project. -/
structure Tabs.OK (t : Tabs) : Prop where
  q : ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℤ, (t.qlo k:ℝ) ≤ κ*Q₀ ((k:ℝ)/2000) ∧ κ*Q₀ ((k:ℝ)/2000) ≤ t.qhi k
  pu : ∀ n w : ℕ, n < 180 → w ≤ 512 → Real.exp (th n w/2) ≤ rx (t.pu n w)
  pl : ∀ n w : ℕ, n < 180 → w ≤ 512 → rx (t.pl n w) ≤ Real.exp (th n w/2)
  pp : ∀ n w : ℕ, 0 ≤ rx (t.pl n w)
  mu : ∀ n w : ℕ, n < 180 → w ≤ 512 → Real.exp (-(th n w/2)) ≤ rx (t.mu n w)
  ml : ∀ n w : ℕ, n < 180 → w ≤ 512 → rx (t.ml n w) ≤ Real.exp (-(th n w/2))
  kap : ∀ (i : ℤ) (x : ℝ), 2.94 ≤ x → (i:ℝ)/64 ≤ x → (x+2/x)*bell x ≤ tiny (t.kap i)
  ext : ∀ (i : ℤ) (D : ℝ), 8.4 ≤ D → (i:ℝ)/64 ≤ D →
    25*((D-0.131)^2+3)*bell (D-0.131) ≤ tiny (t.ext i)
  cap : ∀ (i : ℤ) (g : ℝ), 4.2 ≤ g → (i:ℝ)/64 ≤ g → capKernel (g-Adjacent.margin g) ≤ tiny (t.cap i)
  far : ∀ (i : ℤ) (D : ℝ), 8.4 ≤ D → (i:ℝ)/64 ≤ D →
    8.84*Real.exp (-D^2/8)*farPolynomial (D+1) ≤ tiny (t.far i)
  ent : ∀ e < t.count, ColOK (t.ent e).gap (t.ent e).node (t.ent e).col

/-- Grid index at or below, at or above, a position. -/
def kdn (z : ℤ) : ℤ := z/1048576
def kup (z : ℤ) : ℤ := cup z 1048576
def ix (z : ℤ) : ℤ := z/32768000

theorem kdn_le (z : ℤ) : (kdn z:ℝ)/2000 ≤ rd z := by
  have h := floor_le (n:=z) (d:=1048576) (by norm_num)
  unfold kdn rd
  push_cast at h
  linarith only [h]
theorem le_kup (z : ℤ) : rd z ≤ (kup z:ℝ)/2000 := by
  have h := le_cup (n:=z) (d:=1048576) (by norm_num)
  unfold kup rd
  push_cast at h
  linarith only [h]
theorem ix_le (z : ℤ) : (ix z:ℝ)/64 ≤ rd z := by
  have h := floor_le (n:=z) (d:=32768000) (by norm_num)
  unfold ix rd
  push_cast at h
  linarith only [h]

theorem tail_anti (h : r ≤ s) : Q₀ s ≤ Q₀ r := measureReal_mono (Ioi_subset_Ioi h)

/-- The survival function at any position, from the grid, in one common scale. -/
theorem Tabs.OK.tail {t : Tabs} (h : t.OK) : ∃ κ : ℝ, 0 < κ ∧ ∀ z : ℤ,
    (t.qlo (kup z):ℝ) ≤ κ*Q₀ (rd z) ∧ κ*Q₀ (rd z) ≤ t.qhi (kdn z) := by
  obtain ⟨κ,hκ,h⟩ := h.q
  refine ⟨κ,hκ,fun z => ⟨(h (kup z)).1.trans ?_,le_trans ?_ (h (kdn z)).2⟩⟩
  · exact mul_le_mul_of_nonneg_left (tail_anti (le_kup z)) hκ.le
  exact mul_le_mul_of_nonneg_left (tail_anti (kdn_le z)) hκ.le

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
