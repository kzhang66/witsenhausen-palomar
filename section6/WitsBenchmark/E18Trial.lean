/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Poly
public import WitsBenchmark.E18Tail

@[expose] public section

/-! Claim E.18. The complex shape of a coefficient table, its finite certificate,
and the geometry that follows from the certificate on a box of complex phases. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Coefficients of the cuts and cells. The translation is a + b x in table units. -/
structure Trial (m : ℕ) where
  cuts : Fin (m+2) → List ℤ
  cells : Fin (m+1) → Outer.Polynomial
  rate : ℝ
  a : ℤ
  b : ℤ

def centre (a : ℤ) : Outer.Polynomial → ℤ
  | (u::_)::_ => u-a
  | _ => 0
def centered (b : ℤ) : Outer.Polynomial → Outer.Polynomial
  | (_::v::l)::p => (0::(v-b)::l)::p
  | p => p
def formed : Outer.Polynomial → Bool
  | (_::_::_)::_ => true
  | _ => false
def gapList (c e : List ℤ) : List ℤ := List.zipWith (fun u v => v-u) c e
def headless : List ℤ → List ℤ
  | _::l => 0::l
  | [] => []

/-- Table units in the certificates. -/
def grain : ℕ := 10^6*Outer.scale

def cellCheck (a b : ℤ) (A E K L : ℕ) (p : Outer.Polynomial) : Bool :=
  let s := centered b p
  formed p && decide (10^6*(centre a p).natAbs+wide Mark.t₀ A (fun _ => 1) 0 s ≤ E) &&
    decide (wide Mark.d₀ A (fun _ => 1) 0 s ≤ K) &&
    decide (wide Mark.d₀ A (fun _ => 1) 0 p ≤ L) &&
    decide (wide Mark.t₀ A (fun k => (mark 100 k).d₀) 0 p ≤ 10^6*grain)
def cutCheck (A K : ℕ) (c : List ℤ) : Bool :=
  decide (charge Mark.t₀ A (mark A 0) c ≤ 50*grain) && decide (charge Mark.d₀ A (mark A 0) c ≤ K)
def gapCheck (A K : ℕ) (c e : List ℤ) : Bool :=
  let g := gapList c e
  decide (c.length = e.length) &&
    decide (34*(grain:ℤ)+10*charge Mark.t₀ A (mark A 0) (headless g) ≤ 10*(10^6*g.headD 0)) &&
    decide (10*charge Mark.t₀ A (mark A 0) g ≤ 126*grain) &&
    decide (charge Mark.d₀ A (mark A 0) g ≤ K)

variable {m : ℕ}

namespace Trial
def check (t : Trial m) (A E K L V : ℕ) : Bool :=
  decide (∀ i, cellCheck t.a t.b A E K L (t.cells i) = true) &&
    decide (∀ j, cutCheck A V (t.cuts j) = true) &&
    decide (∀ i : Fin (m+1), gapCheck A V (t.cuts i.castSucc) (t.cuts i.succ) = true)

def shape (t : Trial m) : Shape m where
  input i x z := ((1-(z:ℂ))*dotC (fun k => T k x) 0 (t.cuts i.castSucc)+
    (1+(z:ℂ))*dotC (fun k => T k x) 0 (t.cuts i.succ))/2
  signal i x z := polyC (fun k => T k x) (fun k => T k z) 0 (t.cells i)-
    ((Outer.ordinate t.a:ℂ)+x*(Outer.ordinate t.b:ℂ))
  ell i x z := (t.rate:ℂ)*polyC (fun k => D k x) (fun k => T k z) 0 (t.cells i)-
    2*(((1-(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.castSucc))+
      (1+(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.succ)))/2)/
      (dotC (fun k => T k x) 0 (t.cuts i.succ)-dotC (fun k => T k x) 0 (t.cuts i.castSucc))*
      polyC (fun k => T k x) (fun k => D k z) 0 (t.cells i)
  length i x := dotC (fun k => T k x) 0 (t.cuts i.succ)-dotC (fun k => T k x) 0 (t.cuts i.castSucc)
  shift x := (Outer.ordinate t.a:ℂ)+x*(Outer.ordinate t.b:ℂ)
  speed k x := (t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts k.castSucc.succ)
end Trial

def box (p q : ℝ) : Set ℂ := {x | |x.re| < p ∧ |x.im| < q}

theorem box_open (p q : ℝ) : IsOpen (box p q) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem box_norm {p q A : ℝ} (hA : 0 ≤ A) (h : p^2+q^2 ≤ A^2) {x : ℂ} (hx : x ∈ box p q) :
    ‖x‖ ≤ A := by
  apply le_of_sq_le_sq _ hA
  rw [Complex.sq_norm,Complex.normSq_apply]
  have h₁ : x.re^2 ≤ p^2 := by
    rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.1.le 2
  have h₂ : x.im^2 ≤ q^2 := by
    rw [←sq_abs x.im]; exact pow_le_pow_left₀ (abs_nonneg _) hx.2.le 2
  nlinarith only [h₁,h₂,h]

theorem grain_pos : (0:ℝ) < (grain:ℝ) := by norm_num [grain,Outer.scale]
theorem grain_cast : ((grain:ℕ):ℝ) = 10^6*(Outer.scale:ℝ) := by unfold grain; push_cast; ring

/-! Linear facts on coefficient lists. -/

theorem ordinate_zero : Outer.ordinate 0 = 0 := by simp [Outer.ordinate]
theorem ordinate_sub (u v : ℤ) : Outer.ordinate (u-v) = Outer.ordinate u-Outer.ordinate v := by
  unfold Outer.ordinate; push_cast; ring

theorem signal_split (a b : ℤ) (x : ℂ) (G : ℕ → ℂ) (hG : G 0 = 1) {p : Outer.Polynomial}
    (hp : formed p = true) :
    polyC (fun k => T k x) G 0 p-((Outer.ordinate a:ℂ)+x*(Outer.ordinate b:ℂ)) =
      (Outer.ordinate (centre a p):ℂ)+polyC (fun k => T k x) G 0 (centered b p) := by
  match p with
  | [] | []::_ | [_]::_ => simp [formed] at hp
  | (u::v::l)::p =>
    simp only [centre,centered,polyC,dotC,hG,ordinate_sub,ordinate_zero,T]
    push_cast
    ring

theorem gap_dot (F : ℕ → ℂ) (k : ℕ) {c e : List ℤ} (h : c.length = e.length) :
    dotC F k (gapList c e) = dotC F k e-dotC F k c := by
  induction c generalizing k e with
  | nil => rw [List.eq_nil_of_length_eq_zero h.symm]; simp [gapList,dotC]
  | cons a c ih =>
    cases e with
    | nil => simp at h
    | cons b e =>
      have h' : gapList (a::c) (b::e) = (b-a)::gapList c e := rfl
      rw [h',dotC,dotC,dotC,ih _ (by simpa using h),ordinate_sub]
      push_cast
      ring

theorem headless_dot (F : ℕ → ℂ) (hF : F 0 = 1) (l : List ℤ) :
    dotC F 0 l = (Outer.ordinate (l.headD 0):ℂ)+dotC F 0 (headless l) := by
  cases l with
  | nil => simp [dotC,headless,ordinate_zero]
  | cons a l => simp [dotC,headless,hF,ordinate_zero]

section bounds
variable {A : ℕ} {x : ℂ}

theorem T_size (hx : ‖x‖ ≤ (A:ℝ)/100) (k : ℕ) : ‖T k x‖ * 10^6 ≤ 1*((mark A k).t₀:ℝ) := by
  rw [one_mul]; exact (mark_ok hx k).1
theorem D_size (hx : ‖x‖ ≤ (A:ℝ)/100) (k : ℕ) : ‖D k x‖ * 10^6 ≤ 1*((mark A k).d₀:ℝ) := by
  rw [one_mul]; exact (mark_ok hx k).2.2.1
theorem T_imag (hx : ‖x‖ ≤ (A:ℝ)/100) (k : ℕ) :
    |(T k x).im| * 10^6 ≤ |x.im| * ((mark A k).d₀:ℝ) := (mark_ok hx k).2.2.2.2.1

theorem T_cell {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) (k : ℕ) :
    |Outer.cheb k z| * 1 ≤ ((1:ℕ):ℝ) := by
  rw [mul_one,Nat.cast_one]; exact T_unit k hz

theorem T_fun (z : ℝ) : (fun k => T k (z:ℂ)) = fun k => (Outer.cheb k z:ℂ) := funext fun k => T_real k z
theorem D_fun (z : ℝ) :
    (fun k => D k (z:ℂ)) = fun k => (Bernstein.Recurrence.tangent z 1 k:ℂ) := by
  funext k
  rw [←D_real]
  push_cast
  ring

theorem D_cell {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) (k : ℕ) :
    |Bernstein.Recurrence.tangent z 1 k| * 10^6 ≤ ((mark 100 k).d₀:ℝ) := by
  have h : ‖(z:ℂ)‖ ≤ ((100:ℕ):ℝ)/100 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr hz).trans (by norm_num)
  have h₁ := (mark_ok h k).2.2.1
  have h₂ := congrFun (D_fun z) k
  try simp only at h₂
  rwa [h₂,Complex.norm_real,Real.norm_eq_abs] at h₁

/-- A certificate in table units gives a bound in physical units. -/
theorem descend {N c : ℝ} {n e : ℕ} (h : N*(10^6*(Outer.scale:ℝ)) ≤ c*n) (hc : 0 ≤ c)
    (hn : n ≤ e) : N ≤ c*((e:ℝ)/grain) := by
  have h₁ : (n:ℝ) ≤ e := by exact_mod_cast hn
  rw [←grain_cast] at h
  rw [←mul_div_assoc,le_div_iff₀ grain_pos]
  exact h.trans (mul_le_mul_of_nonneg_left h₁ hc)

theorem poly_norm (hx : ‖x‖ ≤ (A:ℝ)/100) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1)
    {p : Outer.Polynomial} {e : ℕ} (h : wide Mark.t₀ A (fun _ => 1) 0 p ≤ e) :
    ‖polyC (fun k => T k x) (fun k => T k (z:ℂ)) 0 p‖ ≤ (e:ℝ)/grain := by
  rw [T_fun]
  have h₁ := gauge_norm.poly (T_size hx) (T_cell hz) zero_le_one 0 p
  rw [one_mul (10^6*(Outer.scale:ℝ))] at h₁
  simpa using descend h₁ zero_le_one h

theorem poly_im (hx : ‖x‖ ≤ (A:ℝ)/100) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1)
    {p : Outer.Polynomial} {e : ℕ} (h : wide Mark.d₀ A (fun _ => 1) 0 p ≤ e) :
    |(polyC (fun k => T k x) (fun k => T k (z:ℂ)) 0 p).im| ≤ |x.im| * ((e:ℝ)/grain) := by
  rw [T_fun]
  have h₁ := gauge_im.poly (T_imag hx) (T_cell hz) zero_le_one 0 p
  rw [one_mul (10^6*(Outer.scale:ℝ))] at h₁
  exact descend h₁ (abs_nonneg _) h

theorem poly_rate (hx : ‖x‖ ≤ (A:ℝ)/100) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1)
    {p : Outer.Polynomial} {e : ℕ} (h : wide Mark.d₀ A (fun _ => 1) 0 p ≤ e) :
    ‖polyC (fun k => D k x) (fun k => T k (z:ℂ)) 0 p‖ ≤ (e:ℝ)/grain := by
  rw [T_fun]
  have h₁ := gauge_norm.poly (D_size hx) (T_cell hz) zero_le_one 0 p
  rw [one_mul (10^6*(Outer.scale:ℝ))] at h₁
  simpa using descend h₁ zero_le_one h

theorem poly_slope (hx : ‖x‖ ≤ (A:ℝ)/100) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1)
    {p : Outer.Polynomial} (h : wide Mark.t₀ A (fun k => (mark 100 k).d₀) 0 p ≤ 10^6*grain) :
    ‖polyC (fun k => T k x) (fun k => D k (z:ℂ)) 0 p‖ ≤ 1 := by
  rw [D_fun]
  have h₁ := gauge_norm.poly (T_size hx) (D_cell hz) (by norm_num) 0 p
  have h₂ : ((wide Mark.t₀ A (fun k => (mark 100 k).d₀) 0 p:ℕ):ℝ) ≤ 10^6*(grain:ℝ) := by
    exact_mod_cast h
  rw [one_mul,←grain_cast] at h₁
  have hg := grain_pos
  have h₃ := h₁.trans h₂
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact h₃) (show (0:ℝ) < 10^6*grain by positivity)

theorem dot_norm (hx : ‖x‖ ≤ (A:ℝ)/100) {l : List ℤ} {e : ℕ}
    (h : charge Mark.t₀ A (mark A 0) l ≤ e) : ‖dotC (fun k => T k x) 0 l‖ ≤ (e:ℝ)/grain := by
  simpa using descend (gauge_norm.dot (T_size hx) 0 l) zero_le_one h

theorem dot_im (hx : ‖x‖ ≤ (A:ℝ)/100) {l : List ℤ} {e : ℕ}
    (h : charge Mark.d₀ A (mark A 0) l ≤ e) :
    |(dotC (fun k => T k x) 0 l).im| ≤ |x.im| * ((e:ℝ)/grain) :=
  descend (gauge_im.dot (T_imag hx) 0 l) (abs_nonneg _) h

theorem dot_rate (hx : ‖x‖ ≤ (A:ℝ)/100) {l : List ℤ} {e : ℕ}
    (h : charge Mark.d₀ A (mark A 0) l ≤ e) : ‖dotC (fun k => D k x) 0 l‖ ≤ (e:ℝ)/grain := by
  simpa using descend (gauge_norm.dot (D_size hx) 0 l) zero_le_one h
end bounds

/-- Convex combinations on a cell. -/
theorem blend_norm {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) {u v : ℂ} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖((1-(z:ℂ))*u+(1+(z:ℂ))*v)/2‖ ≤ M := by
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,show (1:ℂ)-z = ((1-z:ℝ):ℂ) by push_cast; rfl,
    show (1:ℂ)+z = ((1+z:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith [hz.2]),
    abs_of_nonneg (by linarith [hz.1])]
  nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-z by linarith [hz.2]),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+z by linarith [hz.1])]

theorem blend_part {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) {u v M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |((1-z)*u+(1+z)*v)/2| ≤ M := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 1-z by linarith [hz.2]),
    abs_of_nonneg (show 0 ≤ 1+z by linarith [hz.1])]
  nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-z by linarith [hz.2]),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+z by linarith [hz.1])]

theorem blend_parts (z : ℝ) (u v : ℂ) :
    (((1-(z:ℂ))*u+(1+(z:ℂ))*v)/2).re = ((1-z)*u.re+(1+z)*v.re)/2 ∧
    (((1-(z:ℂ))*u+(1+(z:ℂ))*v)/2).im = ((1-z)*u.im+(1+z)*v.im)/2 := by
  have h : ((1-(z:ℂ))*u+(1+(z:ℂ))*v)/2 = (((1-z:ℝ):ℂ)*u+((1+z:ℝ):ℂ)*v)/((2:ℝ):ℂ) := by
    push_cast; ring
  rw [h,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.im_ofReal_mul]
  exact ⟨rfl,rfl⟩

/-- Numerical constraints between a certificate and its box of phases. -/
structure Scale (t : Trial m) (A E K L V : ℕ) (p q B : ℝ) : Prop where
  size : m+1 ≤ 14
  phase : p^2+q^2 ≤ ((A:ℝ)/100)^2
  high : B ≤ 60
  low : 56 ≤ B
  edge : (E:ℝ)/grain+14.4 ≤ B
  imag : q*((K:ℝ)/grain) ≤ 0.03
  near : (K:ℝ)/grain ≤ 0.7
  cut : q*((V:ℝ)/grain) ≤ 0.1
  along : |t.rate| * ((L:ℝ)/grain) ≤ 3
  speed : |t.rate| * ((V:ℝ)/grain) ≤ 1.5
  shift : |Outer.ordinate t.a|+(A:ℝ)/100 * |Outer.ordinate t.b| ≤ 5

namespace Trial
variable {t : Trial m} {A E K L V : ℕ} {p q B : ℝ}

theorem unpack (h : t.check A E K L V = true) :
    (∀ i, cellCheck t.a t.b A E K L (t.cells i) = true) ∧ (∀ j, cutCheck A V (t.cuts j) = true) ∧
      ∀ i : Fin (m+1), gapCheck A V (t.cuts i.castSucc) (t.cuts i.succ) = true := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem signal_near (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B) (i : Fin (m+1))
    {x : ℂ} (hx : x ∈ box p q) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) {e : ℕ}
    (he : wide Mark.t₀ A (fun _ => 1) 0 (centered t.b (t.cells i)) ≤ e) :
    |(t.shape.signal i x z).re-Outer.ordinate (centre t.a (t.cells i))| ≤ (e:ℝ)/grain := by
  have hn := box_norm (by positivity) hs.phase hx
  have hc := (unpack h).1 i
  simp only [cellCheck,Bool.and_eq_true] at hc
  have h₁ : t.shape.signal i x z = _ :=
    signal_split t.a t.b x (fun k => T k (z:ℂ)) (by simp [T]) hc.1.1.1.1
  rw [h₁,Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (poly_norm hn hz he)

theorem good (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B)
    (hc : ∀ y : ℝ, |y| ≤ B+1/20 → ∃ i, ∀ x ∈ box p q, ∀ z ∈ Icc (-1:ℝ) 1,
      |y-(t.shape.signal i x z).re| ≤ 17) : t.shape.Good (box p q) B := by
  obtain ⟨h₁,h₂,h₃⟩ := unpack h
  have hn {x} (hx : x ∈ box p q) := box_norm (A := (A:ℝ)/100) (by positivity) hs.phase hx
  have hg := grain_pos
  have hcut {x} (hx : x ∈ box p q) (j) : ‖dotC (fun k => T k x) 0 (t.cuts j)‖ ≤ 50 ∧
      |(dotC (fun k => T k x) 0 (t.cuts j)).im| ≤ 0.1 ∧
      ‖(t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts j)‖ ≤ 1.5 := by
    have h := h₂ j
    simp only [cutCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨?_,?_,?_⟩
    · refine (dot_norm (hn hx) h.1).trans_eq ?_
      push_cast
      field_simp
    · refine (dot_im (hn hx) h.2).trans (le_trans ?_ hs.cut)
      exact mul_le_mul_of_nonneg_right hx.2.le (by positivity)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (dot_rate (hn hx) h.2) (abs_nonneg _)).trans hs.speed
  have hlen {x} (hx : x ∈ box p q) (i) : 3.4 ≤ (t.shape.length i x).re ∧
      |(t.shape.length i x).im| ≤ 0.1 ∧ ‖t.shape.length i x‖ ≤ 12.6 := by
    have h := h₃ i
    simp only [gapCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨h₄,h₅⟩,h₆⟩,h₇⟩ := h
    have he : t.shape.length i x =
        dotC (fun k => T k x) 0 (gapList (t.cuts i.castSucc) (t.cuts i.succ)) := (gap_dot _ 0 h₄).symm
    generalize gapList (t.cuts i.castSucc) (t.cuts i.succ) = g at h₅ h₆ h₇ he
    refine ⟨?_,?_,?_⟩
    · rw [he,headless_dot _ (by simp [T]),Complex.add_re,Complex.ofReal_re]
      have h₈ := (abs_le.mp ((Complex.abs_re_le_norm _).trans (dot_norm (hn hx)
        (le_refl (charge Mark.t₀ A (mark A 0) (headless g)))))).1
      have h₉ : (34*(grain:ℝ)+10*(charge Mark.t₀ A (mark A 0) (headless g):ℝ)) ≤
          10*(10^6*(g.headD 0:ℝ)) := by exact_mod_cast h₅
      have h₀ : Outer.ordinate (g.headD 0) = 10^6*(g.headD 0:ℝ)/grain := by
        rw [Outer.ordinate,grain_cast,mul_div_mul_left _ _ (by norm_num)]
      have ha : 3.4+(charge Mark.t₀ A (mark A 0) (headless g):ℝ)/grain ≤
          Outer.ordinate (g.headD 0) := by
        rw [h₀,←sub_nonneg,show 10^6*(g.headD 0:ℝ)/grain-(3.4+
          (charge Mark.t₀ A (mark A 0) (headless g):ℝ)/grain) = (10^6*(g.headD 0:ℝ)-
          (3.4*grain+(charge Mark.t₀ A (mark A 0) (headless g):ℝ)))/grain by
            field_simp]
        exact div_nonneg (by linarith only [h₉]) hg.le
      linarith only [h₈,ha]
    · rw [he]
      refine (dot_im (hn hx) h₇).trans (le_trans ?_ hs.cut)
      exact mul_le_mul_of_nonneg_right hx.2.le (by positivity)
    rw [he]
    refine (dot_norm (hn hx) (le_refl _)).trans ?_
    rw [div_le_iff₀ hg]
    have h₈ : 10*(charge Mark.t₀ A (mark A 0) g:ℝ) ≤ 126*grain := by exact_mod_cast h₆
    linarith only [h₈]
  have hsig {x} (hx : x ∈ box p q) (i) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
      |(t.shape.signal i x z).re| ≤ (E:ℝ)/grain ∧
      |(t.shape.signal i x z).im| ≤ |x.im| * ((K:ℝ)/grain) := by
    have hc := h₁ i
    simp only [cellCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨h₄,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := hc
    have he : t.shape.signal i x z = _ :=
      signal_split t.a t.b x (fun k => T k (z:ℂ)) (by simp [T]) h₄
    constructor
    · have h₉ := signal_near h hs i hx hz le_rfl
      have h₀ : |Outer.ordinate (centre t.a (t.cells i))| =
          ((10^6*(centre t.a (t.cells i)).natAbs:ℕ):ℝ)/grain := by
        rw [eq_div_iff hg.ne',grain_cast]
        push_cast
        rw [←ordinate_abs]
        ring
      have ha : ((10^6*(centre t.a (t.cells i)).natAbs:ℕ):ℝ)/grain+
          (wide Mark.t₀ A (fun _ => 1) 0 (centered t.b (t.cells i)):ℝ)/grain ≤ (E:ℝ)/grain := by
        rw [←add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h₅) hg.le
      have hb := abs_sub_abs_le_abs_sub (t.shape.signal i x z).re
        (Outer.ordinate (centre t.a (t.cells i)))
      linarith only [h₉,h₀,ha,hb]
    rw [he,Complex.add_im,Complex.ofReal_im,zero_add]
    exact poly_im (hn hx) hz h₆
  have uT (k) : Holo (box p q ×ˢ (univ : Set ℝ)) (fun x _ => T k x) := Holo.entire (T_diff k)
  have uD (k) : Holo (box p q ×ˢ (univ : Set ℝ)) (fun x _ => D k x) := Holo.entire (D_diff k)
  have zT (k) : Holo (box p q ×ˢ (univ : Set ℝ)) (fun _ (z : ℝ) => T k (z:ℂ)) :=
    Holo.param ((T_diff k).continuous.comp Complex.continuous_ofReal)
  have zD (k) : Holo (box p q ×ˢ (univ : Set ℝ)) (fun _ (z : ℝ) => D k (z:ℂ)) :=
    Holo.param ((D_diff k).continuous.comp Complex.continuous_ofReal)
  have hz₀ : Holo (box p q ×ˢ (univ : Set ℝ)) (fun _ (z : ℝ) => (z:ℂ)) :=
    Holo.param Complex.continuous_ofReal
  have sm {u v : ℂ → ℝ → ℂ} (hu : Holo (box p q ×ˢ (univ : Set ℝ)) u)
      (hv : Holo (box p q ×ˢ (univ : Set ℝ)) v) : Holo (box p q ×ˢ (univ : Set ℝ))
        (fun x z => ((1-(z:ℂ))*u x z+(1+(z:ℂ))*v x z)/2) :=
    ((((Holo.const 1).sub hz₀).mul hu).add (((Holo.const 1).add hz₀).mul hv)).div
      (Holo.const 2) fun _ _ _ => two_ne_zero
  have lin : Holo (box p q ×ˢ (univ : Set ℝ))
      (fun x _ => (Outer.ordinate t.a:ℂ)+x*(Outer.ordinate t.b:ℂ)) :=
    Holo.entire ((differentiable_fun_id.mul_const _).const_add _)
  have dT (l) : Differentiable ℂ (fun x => dotC (fun k => T k x) 0 l) := fun x =>
    ((dot_holo (P := Unit) (V := univ) (F := fun k x _ => T k x)
      (fun k => Holo.entire (T_diff k)) 0 l).2 ()).differentiableAt (by simp)
  have dD (l) : Differentiable ℂ (fun x => dotC (fun k => D k x) 0 l) := fun x =>
    ((dot_holo (P := Unit) (V := univ) (F := fun k x _ => D k x)
      (fun k => Holo.entire (D_diff k)) 0 l).2 ()).differentiableAt (by simp)
  have hne {x} (hx : x ∈ box p q) (i) : t.shape.length i x ≠ 0 := by
    intro h0
    have := (hlen hx i).1
    rw [h0,Complex.zero_re] at this
    norm_num at this
  exact {
    isOpen := box_open p q
    size := hs.size
    holoX := fun i => sm (dot_holo uT 0 _) (dot_holo uT 0 _)
    holoR := fun i => (poly_holo uT zT 0 _).sub lin
    holoE := fun i => ((Holo.const _).mul (poly_holo uD zT 0 _)).sub
      ((((Holo.const 2).mul (sm ((Holo.const _).mul (dot_holo uD 0 _))
        ((Holo.const _).mul (dot_holo uD 0 _)))).div
        ((dot_holo uT 0 _).sub (dot_holo uT 0 _)) fun x _ hx => hne hx.1 i).mul
        (poly_holo uT zD 0 _))
    holoL := fun i => ((dT _).sub (dT _)).differentiableOn
    holoS := ((differentiable_fun_id.mul_const _).const_add _).differentiableOn
    holoV := fun k => ((dD _).const_mul _).differentiableOn
    inputRe := fun i x hx z hz => by
      change |(((1-(z:ℂ))*_+(1+(z:ℂ))*_)/2).re| ≤ 50
      rw [(blend_parts z _ _).1]
      exact blend_part hz ((Complex.abs_re_le_norm _).trans (hcut hx _).1)
        ((Complex.abs_re_le_norm _).trans (hcut hx _).1)
    inputIm := fun i x hx z hz => by
      change |(((1-(z:ℂ))*_+(1+(z:ℂ))*_)/2).im| ≤ 0.1
      rw [(blend_parts z _ _).2]
      exact blend_part hz (hcut hx _).2.1 (hcut hx _).2.1
    signalRe := fun i x hx z hz => (hsig hx i hz).1.trans (by linarith [hs.edge,hs.high])
    signalIm := fun i x hx z hz => (hsig hx i hz).2.trans
      ((mul_le_mul_of_nonneg_right hx.2.le (by positivity)).trans hs.imag)
    signalNear := fun i x hx z hz => (hsig hx i hz).2.trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hs.near (abs_nonneg _))
    lengthRe := fun i x hx => (hlen hx i).1
    lengthIm := fun i x hx => (hlen hx i).2.1
    lengthUp := fun i x hx => (hlen hx i).2.2
    ellUp := fun i x hx z hz => by
      have hc := h₁ i
      simp only [cellCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
      have ha : ‖(t.rate:ℂ)*polyC (fun k => D k x) (fun k => T k z) 0 (t.cells i)‖ ≤ 3 := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (poly_rate (hn hx) hz hc.1.2) (abs_nonneg _)).trans hs.along
      have hb := poly_slope (hn hx) hz hc.2
      have hd := blend_norm hz (hcut hx i.castSucc).2.2 (hcut hx i.succ).2.2
      have hl : 3.4 ≤ ‖t.shape.length i x‖ :=
        (hlen hx i).1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hq : ‖2*(((1-(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.castSucc))+
          (1+(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.succ)))/2)/
          t.shape.length i x‖ ≤ 1 := by
        rw [norm_div,norm_mul,Complex.norm_ofNat,div_le_iff₀ (by linarith only [hl])]
        linarith only [hd,hl]
      refine (norm_sub_le _ _).trans ?_
      have hr := norm_mul_le_of_le hq hb
      refine (add_le_add ha hr).trans (by norm_num)
    shiftUp := fun x hx => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hn hx) (abs_nonneg _))).trans hs.shift
    speedUp := fun k x hx => (hcut hx _).2.2.trans (by norm_num)
    high := hs.high
    low := by linarith [hs.low]
    cover := hc }

theorem inner (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B)
    (hg : t.shape.Good (box p q) B) {w : ℝ} (hw : w+1/400 < p) (hq : 1/400 < q) :
    hg.Inner {x | |x| < w} := by
  refine ⟨isOpen_lt continuous_abs continuous_const,fun x hx y hy => ?_,hs.low,
    fun i x hx z hz => ?_⟩
  · have hd := mem_closedBall_iff_norm.mp hy
    have h₁ := (Complex.abs_re_le_norm (y-x)).trans hd
    have h₂ := (Complex.abs_im_le_norm (y-x)).trans hd
    rw [Complex.sub_re,Complex.ofReal_re] at h₁
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h₂
    refine ⟨?_,by linarith only [h₂,hq]⟩
    have h₃ := abs_sub_abs_le_abs_sub y.re x
    have h₄ : |x| < w := hx
    linarith only [h₁,h₃,h₄,hw]
  have hc := (unpack h).1 i
  simp only [cellCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hg' := grain_pos
  have h₉ := signal_near h hs i hx hz le_rfl
  have h₀ : |Outer.ordinate (centre t.a (t.cells i))| =
      ((10^6*(centre t.a (t.cells i)).natAbs:ℕ):ℝ)/grain := by
    rw [eq_div_iff hg'.ne',grain_cast]
    push_cast
    rw [←ordinate_abs]
    ring
  have ha : ((10^6*(centre t.a (t.cells i)).natAbs:ℕ):ℝ)/grain+
      (wide Mark.t₀ A (fun _ => 1) 0 (centered t.b (t.cells i)):ℝ)/grain ≤ (E:ℝ)/grain := by
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc.1.1.1.2) hg'.le
  have hb := abs_sub_abs_le_abs_sub (t.shape.signal i x z).re
    (Outer.ordinate (centre t.a (t.cells i)))
  linarith only [h₉,h₀,ha,hb,hs.edge]

end Trial
end Wits.Gaussian.V14.Interpolation.Extension
