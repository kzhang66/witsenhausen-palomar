/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColReal_M

@[expose] public section

/-! E.17, force columns: the data of one ordinate (`Site`) and their meaning (`Site.Fits`). -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- Bound of the sixth order remainder of the order `k` series at `x`. -/
def Rem (k : ℕ) (x e : ℝ) : Prop := ∀ v, |v| ≤ 0.5 → |Adjacent.translated (k+6) x v| ≤ 11520*e

theorem Rem.ok {ν : Measure ℝ} [IsProbabilityMeasure ν] {V x e : ℝ} {k : ℕ} (h : Rem k x e)
    (hn : Narrow ν V) : |momentCoef ν k x-coeffMean ν k x| ≤ e := by
  refine (coefficient_interval hn k h).2.trans (le_of_eq ?_)
  norm_num
  ring

/-- Bound of a coefficient itself. -/
def size (k : ℕ) (x e : ℝ) := wt (fun i => |hermite (k+2+i) x|)+e
theorem size_ok {ν : Measure ℝ} [IsProbabilityMeasure ν] {V x e : ℝ} {k : ℕ} (h : Rem k x e)
    (hn : Narrow ν V) : |momentCoef ν k x| ≤ size k x e := by
  have hm := moments hn
  have h₁ := h.ok hn
  have h₂ := mix_abs hm.third hm.fourth hm.fifth (fun i => hermite (k+2+i) x)
  rw [←coeffMean_mix] at h₂
  have h₃ := abs_sub_abs_le_abs_sub (momentCoef ν k x) (coeffMean ν k x)
  unfold size
  linarith only [h₁,h₂,h₃]

def crest (x : ℝ) := 1+0.044*(exp (|x|/2)-1-|x|/2)

theorem correction_size {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Narrow ρ 0.011) (k : Narrow ξ 0.011) {z s a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : |momentCoef ρ 1 z| ≤ a₁) (ha₂ : |momentCoef ρ 2 z| ≤ a₂)
    (hb₁ : |momentCoef ξ 1 s| ≤ b₁) (hb₂ : |momentCoef ξ 2 s| ≤ b₂) :
    |correction ρ ξ z s| ≤ 0.0055*(a₁*b₂+a₂*b₁) := by
  have hc := (charge_rate (V:=rawMoment ρ 2) (W:=rawMoment ξ 2)
    ⟨raw_pos ρ,h.variance⟩ ⟨raw_pos ξ,k.variance⟩).1
  unfold correction crossTerm
  rw [abs_mul,abs_of_nonneg hc.1]
  refine mul_le_mul hc.2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha₁ hb₂ (abs_nonneg _) ((abs_nonneg _).trans ha₁))
    (mul_le_mul ha₂ hb₁ (abs_nonneg _) ((abs_nonneg _).trans ha₂))

/-- Size and variation of one numerator form over the block. -/
structure Side (x₀ y₀ κ β V d : ℝ) (B : ℝ → ℝ → Prop) (e : ℕ → ℝ) : Prop where
  size : wt (fun i => |num x₀ y₀ β i|) ≤ V
  move : ∀ x y, B x y → wt (fun i => |num x y β i-num x₀ y₀ β i|)+
    (e 1*|y^2-1|+e 2*|y|+β*(e 0*|Adjacent.poly x y|))+κ ≤ d
  rem : ∀ x y, B x y → ∀ k < 3, Rem k x (e k)

theorem Side.lead {x₀ y₀ κ β V d x y c : ℝ} {B : ℝ → ℝ → Prop} {e : ℕ → ℝ}
    (h : Side x₀ y₀ κ β V d B e) (hβ : 0 ≤ β) (hB : B x y) (hc : |c| ≤ κ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {A : ℝ} (hn : Narrow ν A) :
    |leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β+c-
      mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (num x₀ y₀ β)| ≤ d ∧
    |mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (num x₀ y₀ β)| ≤ V := by
  have hm := moments hn
  have h₀ := lead_split (y:=y) hβ ((h.rem x y hB 0 (by norm_num)).ok hn)
    ((h.rem x y hB 1 (by norm_num)).ok hn) ((h.rem x y hB 2 (by norm_num)).ok hn)
  have h₁ := mix_abs hm.third hm.fourth hm.fifth (fun i => num x y β i-num x₀ y₀ β i)
  rw [mix_sub] at h₁
  have h₂ := h.move x y hB
  refine ⟨?_,(mix_abs hm.third hm.fourth hm.fifth _).trans h.size⟩
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₀
  obtain ⟨b₁,b₂⟩ := abs_le.mp h₁
  obtain ⟨c₁,c₂⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith only [a₁,b₁,c₁,h₂],by linarith only [a₂,b₂,c₂,h₂]⟩

/-- `x = X/N` with the numerator of a side. -/
theorem Side.part {x₀ y₀ κ β V d x y c : ℝ} {B : ℝ → ℝ → Prop} {e : ℕ → ℝ}
    (h : Side x₀ y₀ κ β V d B e) (hβ : 0 ≤ β) (hB : B x y) (hc : |c| ≤ κ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {A : ℝ} (hn : Narrow ν A)
    {N m ρ X w ε θ D K : ℝ} (hN : 0 < N) (hm : 0 ≤ m) (hr : |1/N-m| ≤ ρ) (hw : 0 ≤ w) (hε : 0 ≤ ε)
    (hX : |X-w| ≤ ε*w) (hθ : ρ+ε*(m+ρ) ≤ θ) (hD : θ*V+(m+θ)*d ≤ D) (hK : (m+θ)*(V+d) ≤ K) :
    |X/N*(leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β+c)-
      w*mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (fun i => m*num x₀ y₀ β i)|
      ≤ w*D ∧
    |X/N*(leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β+c)| ≤ w*K := by
  obtain ⟨h₁,h₂⟩ := h.lead hβ hB hc hn
  have hρ := (abs_nonneg _).trans hr
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ
  obtain ⟨h₃,h₄⟩ := Col.part hN hm hr hw hε hX hθ h₁
  rw [mix_smul]
  constructor
  · refine h₃.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hD) hw)
    linarith only [mul_le_mul_of_nonneg_left h₂ hθ0]
  rw [abs_mul]
  set l := leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) β+c with hl
  set q := mix (scaledMoment ν 3) (scaledMoment ν 4) (scaledMoment ν 5) (num x₀ y₀ β) with hq
  have h₅ : |l| ≤ V+d := by
    have := abs_sub_abs_le_abs_sub l q
    linarith only [this,h₁,h₂]
  have h₆ := mul_le_mul h₄ h₅ (abs_nonneg _) ((abs_nonneg _).trans h₄)
  refine h₆.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hK hw

/-- Values of one ordinate: index 1 for the part of the weight with the mass, 0 for the rest. -/
structure Site where
  P : ℝ
  l₁ : ℕ → ℝ
  l₀ : ℕ → ℝ
  r₁ : ℕ → ℝ
  r₀ : ℕ → ℝ
  s₁ : ℝ
  s₀ : ℝ
  p₁ : ℝ
  p₀ : ℝ
  q₁ : ℝ
  q₀ : ℝ
  k₁ : ℝ
  k₀ : ℝ

/-- The four enclosures of one ordinate for the weights `a = exp t*E z`, `b = E y₀`. -/
structure Site.Holds (S : Site) (ρ ξ : Measure ℝ) (z y t a b : ℝ) : Prop where
  main : |centerScale z y t*Adjacent.poly z y-front t*((W1 a b+W0 a b)*S.P)| ≤
    front t*(W1 a b*S.s₁+W0 a b*S.s₀)
  left : |centerScale z y t*leftFactor ρ ξ z y t-
      front t*mix (scaledMoment ρ 3) (scaledMoment ρ 4) (scaledMoment ρ 5)
        (fun i => W1 a b*S.l₁ i+W0 a b*S.l₀ i)| ≤ front t*(W1 a b*S.p₁+W0 a b*S.p₀)
  right : |centerScale z y t*rightFactor ρ ξ z y t-
      front t*mix (scaledMoment ξ 3) (scaledMoment ξ 4) (scaledMoment ξ 5)
        (fun i => W1 a b*S.r₁ i+W0 a b*S.r₀ i)| ≤ front t*(W1 a b*S.q₁+W0 a b*S.q₀)
  cost : |chordPrice ρ ξ (z+y) t z| ≤ front t*(W1 a b*S.k₁+W0 a b*S.k₀)

def Site.Fits (S : Site) (r z y₀ : ℝ) : Prop :=
  ∀ (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ],
    Narrow ρ 0.0102 → Narrow ξ 0.0102 → ∀ y t, |y-y₀| ≤ r →
    S.Holds ρ ξ z y t (exp t*E z) (E y₀)

theorem poly_comm (x y : ℝ) : Adjacent.poly x y = Adjacent.poly y x := by
  unfold Adjacent.poly
  ring

/-- All numerical facts about one ordinate. -/
structure Facts (S : Site) (r z y₀ : ℝ) (e f : ℕ → ℝ) (L e₁ e₀ dP m ρ θ₁ θ₀ κ : ℝ)
    (V₁ V₀ U₁ U₀ d₁ d₀ c₁ c₀ : ℝ) : Prop where
  drift : r*(|y₀|+r/2) ≤ L
  small : 2*L ≤ 1
  grow₁ : L+L^2 ≤ e₁
  grow₀ : 2*L+(2*L)^2 ≤ e₀
  slope : ∀ y, |y-y₀| ≤ r → |Adjacent.poly z y-Adjacent.poly z y₀| ≤ dP
  mid : 0 ≤ m
  norm : ∀ y N, |y-y₀| ≤ r → N ∈ Icc (0.9945:ℝ) (max (crest z) (crest y)) → |1/N-m| ≤ ρ
  mix₁ : ρ+e₁*(m+ρ) ≤ θ₁
  mix₀ : ρ+e₀*(m+ρ) ≤ θ₀
  cross : ∀ y, |y-y₀| ≤ r → 0.0055*(size 1 z (e 1)*size 2 y (f 2)+size 2 z (e 2)*size 1 y (f 1)) ≤ κ
  left₁ : Side z y₀ κ 1 V₁ d₁ (fun x y => x = z ∧ |y-y₀| ≤ r) e
  left₀ : Side z y₀ κ 0 V₀ d₀ (fun x y => x = z ∧ |y-y₀| ≤ r) e
  right₁ : Side y₀ z κ 0 U₁ c₁ (fun x y => y = z ∧ |x-y₀| ≤ r) f
  right₀ : Side y₀ z κ 1 U₀ c₀ (fun x y => y = z ∧ |x-y₀| ≤ r) f
  value : S.P = Adjacent.poly z y₀
  row₁ : S.l₁ = fun i => m*num z y₀ 1 i
  row₀ : S.l₀ = fun i => m*num z y₀ 0 i
  col₁ : S.r₁ = fun i => m*num y₀ z 0 i
  col₀ : S.r₀ = fun i => m*num y₀ z 1 i
  main₁ : e₁*|Adjacent.poly z y₀|+(1+e₁)*dP ≤ S.s₁
  main₀ : e₀*|Adjacent.poly z y₀|+(1+e₀)*dP ≤ S.s₀
  fst₁ : θ₁*V₁+(m+θ₁)*d₁ ≤ S.p₁
  fst₀ : θ₀*V₀+(m+θ₀)*d₀ ≤ S.p₀
  snd₁ : θ₁*U₁+(m+θ₁)*c₁ ≤ S.q₁
  snd₀ : θ₀*U₀+(m+θ₀)*c₀ ≤ S.q₀
  cost₁ : (1+e₁)*(|Adjacent.poly z y₀|+dP)+0.0102*((m+θ₁)*(V₁+d₁)+(m+θ₁)*(U₁+c₁)) ≤ S.k₁
  cost₀ : (1+e₀)*(|Adjacent.poly z y₀|+dP)+0.0102*((m+θ₀)*(V₀+d₀)+(m+θ₀)*(U₀+c₀)) ≤ S.k₀

theorem move_value {x w ε P Q d : ℝ} (hw : 0 ≤ w) (hx : |x-w| ≤ ε*w) (hd : |P-Q| ≤ d) :
    |x*P-w*Q| ≤ w*(ε*|Q|+(1+ε)*d) ∧ |x*P| ≤ w*((1+ε)*(|Q|+d)) := by
  have hq : |x| ≤ w*(1+ε) := by
    have := abs_sub_abs_le_abs_sub x w
    rw [abs_of_nonneg hw] at this
    linarith only [this,hx]
  have hp : |P| ≤ |Q|+d := by
    have := abs_sub_abs_le_abs_sub P Q
    linarith only [this,hd]
  constructor
  · rw [show x*P-w*Q = (x-w)*Q+x*(P-Q) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul_of_nonneg_right hx (abs_nonneg Q)
    have h₂ := mul_le_mul hq hd (abs_nonneg _) ((abs_nonneg _).trans hq)
    linarith only [h₁,h₂]
  rw [abs_mul]
  exact (mul_le_mul hq hp (abs_nonneg _) ((abs_nonneg _).trans hq)).trans_eq (by ring)

theorem two_parts {F a b c d x y u v : ℝ} (hF : 0 < F) (h₁ : |a-c| ≤ u) (h₂ : |b-d| ≤ v)
    (hx : x = F*(a+b)) (hy : y = F*(c+d)) : |x-y| ≤ F*(u+v) := by
  rw [hx,hy,show F*(a+b)-F*(c+d) = F*((a-c)+(b-d)) by ring,abs_mul,abs_of_pos hF]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) hF.le

theorem Facts.fits {S : Site} {r z y₀ : ℝ} {e f : ℕ → ℝ} {L e₁ e₀ dP m ρ θ₁ θ₀ κ : ℝ}
    {V₁ V₀ U₁ U₀ d₁ d₀ c₁ c₀ : ℝ}
    (h : Facts S r z y₀ e f L e₁ e₀ dP m ρ θ₁ θ₀ κ V₁ V₀ U₁ U₀ d₁ d₀ c₁ c₀) :
    S.Fits r z y₀ := by
  intro μ ξ _ _ hμ hξ y t hy
  have hμ' : Narrow μ 0.011 := ⟨hμ.strip,hμ.zero,hμ.variance.trans (by norm_num)⟩
  have hξ' : Narrow ξ 0.011 := ⟨hξ.strip,hξ.zero,hξ.variance.trans (by norm_num)⟩
  have hr := (abs_nonneg _).trans hy
  have hL0 : 0 ≤ L := le_trans (by positivity) h.drift
  have he₁ : 0 ≤ e₁ := le_trans (by positivity) h.grow₁
  have he₀ : 0 ≤ e₀ := le_trans (by positivity) h.grow₀
  set a := exp t*E z with hadef
  have ha : 0 < a := mul_pos (Real.exp_pos _) (E_pos _)
  obtain ⟨hw₁,hw₀⟩ := weights ha hy h.drift h.small h.grow₁ h.grow₀
  have hp₁ := (W1_pos ha (E_pos y₀)).le
  have hp₀ := (W0_pos ha (E_pos y₀)).le
  have hF := front_pos t
  obtain ⟨hs₁,hs₀⟩ := scale_split z y t
  have hs := scale_total z y t
  rw [←hadef] at hs₁ hs₀ hs
  set x₁ := W1 a (E y) with hx₁
  set x₀ := W0 a (E y) with hx₀
  set b₁ := W1 a (E y₀) with hb₁
  set b₀ := W0 a (E y₀) with hb₀
  have hn := normalizer_range hμ' hξ' z y t
  set N := normalizer μ ξ z y t with hNdef
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) hn.1
  have hnr := h.norm y N hy hn
  have hc : |correction μ ξ z y| ≤ κ :=
    (correction_size hμ' hξ' (size_ok (h.left₁.rem z y ⟨rfl,hy⟩ 1 (by norm_num)) hμ)
      (size_ok (h.left₁.rem z y ⟨rfl,hy⟩ 2 (by norm_num)) hμ)
      (size_ok (h.right₁.rem y z ⟨rfl,hy⟩ 1 (by norm_num)) hξ)
      (size_ok (h.right₁.rem y z ⟨rfl,hy⟩ 2 (by norm_num)) hξ)).trans (h.cross y hy)
  set c := correction μ ξ z y with hcdef
  obtain ⟨m₁,n₁⟩ := move_value hp₁ hw₁ (h.slope y hy)
  obtain ⟨m₀,n₀⟩ := move_value hp₀ hw₀ (h.slope y hy)
  obtain ⟨l₁,i₁⟩ := h.left₁.part zero_le_one ⟨rfl,hy⟩ hc hμ hN h.mid hnr hp₁ he₁ hw₁ h.mix₁ h.fst₁ le_rfl
  obtain ⟨l₀,i₀⟩ := h.left₀.part le_rfl ⟨rfl,hy⟩ hc hμ hN h.mid hnr hp₀ he₀ hw₀ h.mix₀ h.fst₀ le_rfl
  obtain ⟨r₁,j₁⟩ := h.right₁.part le_rfl ⟨rfl,hy⟩ hc hξ hN h.mid hnr hp₁ he₁ hw₁ h.mix₁ h.snd₁ le_rfl
  obtain ⟨r₀,j₀⟩ := h.right₀.part zero_le_one ⟨rfl,hy⟩ hc hξ hN h.mid hnr hp₀ he₀ hw₀ h.mix₀ h.snd₀ le_rfl
  have hleft : centerScale z y t*leftFactor μ ξ z y t = front t*
      (x₁/N*(leading z y (momentCoef μ 0 z) (momentCoef μ 1 z) (momentCoef μ 2 z) 1+c)+
       x₀/N*(leading z y (momentCoef μ 0 z) (momentCoef μ 1 z) (momentCoef μ 2 z) 0+c)) := by
    have hh : centerScale z y t*leftFactor μ ξ z y t =
        ((centerScale z y t*centerMass z y t)*
          (leading z y (momentCoef μ 0 z) (momentCoef μ 1 z) (momentCoef μ 2 z) 1+c)+
        (centerScale z y t*(1-centerMass z y t))*
          (leading z y (momentCoef μ 0 z) (momentCoef μ 1 z) (momentCoef μ 2 z) 0+c))/N := by
      unfold leftFactor principal leading
      rw [←hcdef,←hNdef]
      ring
    rw [hh,hs₁,hs₀]
    ring
  have hright : centerScale z y t*rightFactor μ ξ z y t = front t*
      (x₁/N*(leading y z (momentCoef ξ 0 y) (momentCoef ξ 1 y) (momentCoef ξ 2 y) 0+c)+
       x₀/N*(leading y z (momentCoef ξ 0 y) (momentCoef ξ 1 y) (momentCoef ξ 2 y) 1+c)) := by
    have hh : centerScale z y t*rightFactor μ ξ z y t =
        ((centerScale z y t*centerMass z y t)*
          (leading y z (momentCoef ξ 0 y) (momentCoef ξ 1 y) (momentCoef ξ 2 y) 0+c)+
        (centerScale z y t*(1-centerMass z y t))*
          (leading y z (momentCoef ξ 0 y) (momentCoef ξ 1 y) (momentCoef ξ 2 y) 1+c))/N := by
      unfold rightFactor principal leading
      rw [←hcdef,←hNdef]
      ring
    rw [hh,hs₁,hs₀]
    ring
  have hmain : centerScale z y t*Adjacent.poly z y = front t*(x₁*Adjacent.poly z y+x₀*Adjacent.poly z y) := by
    rw [hs];ring
  refine ⟨?_,?_,?_,?_⟩
  · refine (two_parts hF m₁ m₀ hmain (by rw [h.value];ring)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h.main₁ hp₁) (mul_le_mul_of_nonneg_left h.main₀ hp₀)) hF.le)
  · refine two_parts hF l₁ l₀ hleft ?_
    rw [h.row₁,h.row₀,mix_add,mix_smul _ _ _ b₁,mix_smul _ _ _ b₀]
  · refine two_parts hF r₁ r₀ hright ?_
    rw [h.col₁,h.col₀,mix_add,mix_smul _ _ _ b₁,mix_smul _ _ _ b₀]
  rw [price_decomposition hμ' hξ',show z+y-z = y by ring,mul_add,mul_add]
  have t₀ : |centerScale z y t*Adjacent.poly z y| ≤
      front t*(b₁*((1+e₁)*(|Adjacent.poly z y₀|+dP))+b₀*((1+e₀)*(|Adjacent.poly z y₀|+dP))) := by
    rw [hmain,abs_mul,abs_of_pos hF]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add n₁ n₀)) hF.le
  have t₁ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add i₁ i₀)) hF.le
  have t₂ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add j₁ j₀)) hF.le
  rw [←abs_of_pos hF,←abs_mul,abs_of_pos hF,←hleft] at t₁
  rw [←abs_of_pos hF,←abs_mul,abs_of_pos hF,←hright] at t₂
  have hv₁ : rawMoment μ 2 ∈ Icc (0:ℝ) 0.0102 := ⟨raw_pos μ,hμ.variance⟩
  have hv₂ : rawMoment ξ 2 ∈ Icc (0:ℝ) 0.0102 := ⟨raw_pos ξ,hξ.variance⟩
  have t₃ : |centerScale z y t*(rawMoment μ 2*leftFactor μ ξ z y t)| ≤
      0.0102*|centerScale z y t*leftFactor μ ξ z y t| := by
    rw [mul_left_comm,abs_mul,abs_of_nonneg hv₁.1]
    exact mul_le_mul_of_nonneg_right hv₁.2 (abs_nonneg _)
  have t₄ : |centerScale z y t*(rawMoment ξ 2*rightFactor μ ξ z y t)| ≤
      0.0102*|centerScale z y t*rightFactor μ ξ z y t| := by
    rw [mul_left_comm,abs_mul,abs_of_nonneg hv₂.1]
    exact mul_le_mul_of_nonneg_right hv₂.2 (abs_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  have u₁ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h.cost₁ hp₁)
    (mul_le_mul_of_nonneg_left h.cost₀ hp₀)) hF.le
  linarith only [t₀,t₁,t₂,t₃,t₄,u₁]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
