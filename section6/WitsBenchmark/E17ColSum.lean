/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColSite

@[expose] public section

/-! E.17, force columns: the sum over the ordinates of a block and the ordinates left out. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

theorem hermite_crude {x : ℝ} (hx : |x| ≤ 14.5) : ∀ n, n ≤ 7 →
    |hermite n x| ≤ 17.5^n ∧ |hermite (n+1) x| ≤ 17.5^(n+1) := by
  intro n
  induction n with
  | zero => intro _;constructor <;> simp only [hermite] <;> norm_num;linarith only [hx]
  | succ n ih =>
    intro hn
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    refine ⟨h₂,?_⟩
    have hn' : (n:ℝ)+1 ≤ 7 := by exact_mod_cast hn
    have hp : (0:ℝ) ≤ 17.5^n := by positivity
    rw [show hermite (n+1+1) x = x*hermite (n+1) x-((n:ℝ)+1)*hermite n x from rfl]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)]
    have h₃ := mul_le_mul hx h₂ (abs_nonneg _) (by norm_num)
    have h₄ := mul_le_mul hn' h₁ (abs_nonneg _) (by norm_num)
    rw [pow_succ] at h₃
    rw [pow_succ,pow_succ]
    linarith only [h₃,h₄,hp]

theorem hermite_crude' {x : ℝ} (hx : |x| ≤ 14.5) {n : ℕ} (hn : n ≤ 8) : |hermite n x| ≤ 17.5^n := by
  rcases Nat.lt_or_ge n 8 with h|h
  · exact (hermite_crude hx n (by omega)).1
  obtain rfl : n = 8 := by omega
  exact (hermite_crude hx 7 le_rfl).2

theorem exp_seven : exp 7 ≤ 1100 := by
  have h := Real.exp_one_lt_d9.le
  have h' := pow_le_pow_left₀ (Real.exp_pos 1).le h 7
  rw [←Real.exp_nat_mul] at h'
  norm_num at h' ⊢
  linarith only [h']

theorem rem_crude {x : ℝ} (hx : |x| ≤ 14) {k : ℕ} (hk : k ≤ 2) : Rem k x (17.5^(k+6)*1100/11520) := by
  intro v hv
  have h₁ : |x-v| ≤ 14.5 := (abs_sub _ _).trans (by linarith only [hx,hv])
  have h₂ := hermite_crude' h₁ (n:=k+6) (by omega)
  have h₃ : exp (v*x-v^2/2) ≤ 1100 := by
    refine (Real.exp_le_exp.mpr ?_).trans exp_seven
    have h₄ := mul_le_mul hv hx (abs_nonneg _) (by norm_num)
    rw [←abs_mul] at h₄
    have h₅ := le_abs_self (v*x)
    have h₆ := sq_nonneg v
    linarith only [h₄,h₅,h₆]
  unfold Adjacent.translated
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul h₂ h₃ (Real.exp_pos _).le (by positivity)).trans (le_of_eq (by ring))

theorem size_crude {x : ℝ} (hx : |x| ≤ 14) {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ}
    (hn : Narrow ν V) : |momentCoef ν 0 x| ≤ 2.8e6 ∧ |momentCoef ν 1 x| ≤ 4.82e7 ∧
      |momentCoef ν 2 x| ≤ 8.42e8 := by
  have h : ∀ n, n ≤ 7 → |hermite n x| ≤ 17.5^n := fun n hn =>
    hermite_crude' (hx.trans (by norm_num)) (by omega)
  have h₀ := size_ok (rem_crude hx (k:=0) (by norm_num)) hn
  have h₁ := size_ok (rem_crude hx (k:=1) (by norm_num)) hn
  have h₂ := size_ok (rem_crude hx (k:=2) (by norm_num)) hn
  have a₂ := h 2 (by norm_num)
  have a₃ := h 3 (by norm_num)
  have a₄ := h 4 (by norm_num)
  have a₅ := h 5 (by norm_num)
  have a₆ := h 6 (by norm_num)
  have a₇ := h 7 (by norm_num)
  simp only [size,wt,Nat.zero_add,Nat.reduceAdd] at h₀ h₁ h₂
  norm_num at a₂ a₃ a₄ a₅ a₆ a₇ h₀ h₁ h₂ ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [h₀,a₂,a₃,a₄,a₅]
  · linarith only [h₁,a₃,a₄,a₅,a₆]
  linarith only [h₂,a₄,a₅,a₆,a₇]

theorem poly_crude {x y : ℝ} (hx : |x| ≤ 14) (hy : |y| ≤ 14) : |Adjacent.poly x y| ≤ 5516 := by
  unfold Adjacent.poly
  rw [abs_mul]
  have h₁ : |x+y| ≤ 28 := (abs_add_le _ _).trans (by linarith only [hx,hy])
  have h₂ : |x*y-1| ≤ 197 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_one]
    have := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
    linarith only [this]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem lead_crude {x y α : ℝ} (hx : |x| ≤ 14) (hy : |y| ≤ 14) (hα : α ∈ Icc (0:ℝ) 1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ} (hn : Narrow ν V) :
    |leading x y (momentCoef ν 0 x) (momentCoef ν 1 x) (momentCoef ν 2 x) α| ≤ 4e10 := by
  obtain ⟨h₀,h₁,h₂⟩ := size_crude hx hn
  have hp := poly_crude hx hy
  have hq : |y^2-1| ≤ 197 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow,abs_one]
    have := mul_le_mul hy hy (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hα' : |α| ≤ 1 := by rw [abs_of_nonneg hα.1];exact hα.2
  unfold leading
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  have a₁ := mul_le_mul h₁ hq (abs_nonneg _) (by norm_num)
  have a₂ := mul_le_mul h₂ hy (abs_nonneg _) (by norm_num)
  have a₃ := mul_le_mul (mul_le_mul hp hα' (abs_nonneg _) (by norm_num)) h₀ (abs_nonneg _) (by norm_num)
  norm_num at a₁ a₂ a₃ ⊢
  linarith only [a₁,a₂,a₃]

theorem factor_crude {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Narrow ρ 0.011) (k : Narrow ξ 0.011) {z s : ℝ} (t : ℝ) (hz : |z| ≤ 14) (hs : |s| ≤ 14) :
    |leftFactor ρ ξ z s t| ≤ 4.6e14 ∧ |rightFactor ρ ξ z s t| ≤ 4.6e14 := by
  obtain ⟨_,a₁,a₂⟩ := size_crude hz h
  obtain ⟨_,b₁,b₂⟩ := size_crude hs k
  have hc := correction_size h k a₁ a₂ b₁ b₂
  have hn := (normalizer_range h k z s t).1
  have hα := (center_mass z s t).1
  have hl := lead_crude hz hs hα h
  have hr := lead_crude hs hz (α:=1-centerMass z s t) ⟨by linarith only [hα.2],by linarith only [hα.1]⟩ k
  have hN : (0:ℝ) < normalizer ρ ξ z s t := lt_of_lt_of_le (by norm_num) hn
  unfold leftFactor rightFactor principal
  constructor
  · rw [abs_div,abs_of_pos hN,div_le_iff₀ hN]
    refine (abs_add_le _ _).trans ?_
    norm_num at hc hl hn ⊢
    linarith only [hc,hl,hn]
  rw [abs_div,abs_of_pos hN,div_le_iff₀ hN]
  refine (abs_add_le _ _).trans ?_
  norm_num at hc hr hn ⊢
  linarith only [hc,hr,hn]

theorem scale_crude (z s t : ℝ) :
    centerScale z s t ≤ front t*(exp t*E z) ∧ centerScale z s t ≤ front t*E s := by
  have ha : 0 < exp t*E z := mul_pos (Real.exp_pos _) (E_pos _)
  have hb := E_pos s
  have hF := (front_pos t).le
  rw [scale_total]
  have he : W1 (exp t*E z) (E s)+W0 (exp t*E z) (E s) = (exp t*E z)*E s/(exp t*E z+E s) := by
    unfold W1 W0
    field_simp
  rw [he]
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ hF
  · rw [div_le_iff₀ (by positivity)]
    have := mul_pos ha ha
    linarith only [this]
  rw [div_le_iff₀ (by positivity)]
  have := mul_pos hb hb
  linarith only [this]

theorem E_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ |y|) : E y ≤ E x := by
  unfold E
  rw [Real.exp_le_exp,←sq_abs y]
  have := mul_le_mul h h hx (abs_nonneg _)
  linarith only [this]

theorem exp_power (n : ℕ) : exp (-(n:ℝ)) ≤ 0.3678794412^n := by
  have h := Real.exp_neg_one_lt_d9.le
  have h' := pow_le_pow_left₀ (Real.exp_pos (-1)).le h n
  rw [←Real.exp_nat_mul] at h'
  rwa [show -(n:ℝ) = (n:ℝ)*(-1) by ring]

theorem tail_far : E 11.5 ≤ 2.3e-29 ∧ E 10.98 ≤ 9e-27 := by
  have h₁ := exp_power 66
  have h₂ := exp_power 60
  constructor
  · refine (Real.exp_le_exp.mpr ?_).trans (h₁.trans (by norm_num))
    norm_num
  refine (Real.exp_le_exp.mpr ?_).trans (h₂.trans (by norm_num))
  norm_num

/-- Total of the ordinates left out, in units of `front t`. -/
def tailMass (t : ℝ) := 1.6e-11*exp t+7e-9

theorem far_term {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Narrow ρ 0.0102) (k : Narrow ξ 0.0102) {z y : ℝ} (t : ℝ) (hz : |z| ≤ 14) (hy : |y| ≤ 14)
    (hf : 11.5 ≤ |z| ∨ 10.98 ≤ |y|) :
    |centerScale z y t*Adjacent.poly z y| ≤ front t*(tailMass t/1401) ∧
    |centerScale z y t*leftFactor ρ ξ z y t| ≤ front t*(tailMass t/1401) ∧
    |centerScale z y t*rightFactor ρ ξ z y t| ≤ front t*(tailMass t/1401) ∧
    |chordPrice ρ ξ (z+y) t z| ≤ front t*(tailMass t/1401) := by
  have h' : Narrow ρ 0.011 := ⟨h.strip,h.zero,h.variance.trans (by norm_num)⟩
  have k' : Narrow ξ 0.011 := ⟨k.strip,k.zero,k.variance.trans (by norm_num)⟩
  have hw := (center_mass z y t).2
  have hF := front_pos t
  have ht := Real.exp_pos t
  have hs : centerScale z y t ≤ front t*(2.3e-29*exp t+9e-27) := by
    obtain ⟨h₁,h₂⟩ := scale_crude z y t
    obtain ⟨h₃,h₄⟩ := tail_far
    rcases hf with hf|hf
    · refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hF.le)
      have := mul_le_mul_of_nonneg_left ((E_mono (by norm_num) hf).trans h₃) ht.le
      linarith only [this]
    refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hF.le)
    have := (E_mono (by norm_num) hf).trans h₄
    linarith only [this,ht]
  have key : ∀ X, |X| ≤ 4.6e14 → |centerScale z y t*X| ≤ front t*(tailMass t/1401)*0.95 := by
    intro X hX
    rw [abs_mul,abs_of_pos hw]
    refine (mul_le_mul hs hX (abs_nonneg _) (by positivity)).trans ?_
    unfold tailMass
    have h₁ := mul_pos hF ht
    linarith only [h₁,hF]
  have hpos : 0 ≤ front t*(tailMass t/1401) := by unfold tailMass;positivity
  obtain ⟨hl,hr⟩ := factor_crude h' k' t hz hy
  have hp := poly_crude hz hy
  refine ⟨(key _ (hp.trans (by norm_num))).trans (by linarith only [hpos]),(key _ hl).trans
    (by linarith only [hpos]),(key _ hr).trans (by linarith only [hpos]),?_⟩
  rw [price_decomposition h' k',show z+y-z = y by ring]
  refine (key _ ?_).trans (by linarith only [hpos])
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (raw_pos ρ),abs_of_nonneg (raw_pos ξ)]
  have h₁ := mul_le_mul h.variance hl (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul k.variance hr (abs_nonneg _) (by norm_num)
  change rawMoment ρ 2*_ ≤ _ at h₁
  change rawMoment ξ 2*_ ≤ _ at h₂
  norm_num at h₁ h₂ hp ⊢
  linarith only [h₁,h₂,hp]

theorem split_sum {I J : Finset ℤ} (hJ : J ⊆ I) (hc : I.card ≤ 1401) {F T : ℝ} (hF : 0 < F)
    (hT : 0 ≤ T) {f c e : ℤ → ℝ} (h₁ : ∀ n ∈ J, |f n-F*c n| ≤ F*e n)
    (h₂ : ∀ n ∈ I, n ∉ J → |f n| ≤ F*(T/1401)) :
    |∑ n ∈ I, f n-F*∑ n ∈ J, c n| ≤ F*(∑ n ∈ J, e n+T) := by
  have h₃ : |∑ n ∈ J, f n-F*∑ n ∈ J, c n| ≤ F*∑ n ∈ J, e n := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h₁)
  have h₄ : |∑ n ∈ I \ J, f n| ≤ F*T := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n hn => h₂ n
      (Finset.mem_sdiff.mp hn).1 (Finset.mem_sdiff.mp hn).2).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    have h₅ : ((I \ J).card:ℝ) ≤ 1401 := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hc
    have h₆ := mul_le_mul_of_nonneg_right h₅ (show 0 ≤ F*(T/1401) by positivity)
    linarith only [h₆]
  rw [←Finset.sum_sdiff hJ]
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₃
  obtain ⟨b₁,b₂⟩ := abs_le.mp h₄
  exact abs_le.mpr ⟨by linarith only [a₁,b₁],by linarith only [a₂,b₂]⟩

theorem index_card (g : ℝ) : (indexList g).card ≤ 1401 :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem mix_sum (u v w : ℝ) (J : Finset ℤ) (f : ℤ → ℕ → ℝ) :
    mix u v w (fun i => ∑ n ∈ J, f n i) = ∑ n ∈ J, mix u v w (f n) := by
  unfold mix
  simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]

/-- A block `|g-g₀| ≤ r` with the ordinates `J` and their data. -/
structure Block (r g₀ : ℝ) (J : Finset ℤ) (S : ℤ → Site) : Prop where
  fits : ∀ n ∈ J, (S n).Fits r (n/50) (g₀-n/50)
  inside : ∀ n ∈ J, n ∈ Finset.Icc (-700:ℤ) 700 ∧ |g₀-n/50|+r ≤ 14
  outside : ∀ n, n ∉ J → 11.5 ≤ |(n:ℝ)/50| ∨ 10.98+r ≤ |g₀-n/50|

/-- Weights of an ordinate. -/
def one (g₀ t : ℝ) (n : ℤ) := W1 (exp t*E (n/50)) (E (g₀-n/50))
def nul (g₀ t : ℝ) (n : ℤ) := W0 (exp t*E (n/50)) (E (g₀-n/50))

theorem Block.sums {r g₀ : ℝ} {J : Finset ℤ} {S : ℤ → Site} (h : Block r g₀ J S)
    {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (hρ : Narrow ρ 0.0102) (hξ : Narrow ξ 0.0102) {g : ℝ} (hg : |g-g₀| ≤ r) (t : ℝ) :
    |staticSum g t-front t*∑ n ∈ J, (one g₀ t n+nul g₀ t n)*(S n).P| ≤
      front t*(∑ n ∈ J, (one g₀ t n*(S n).s₁+nul g₀ t n*(S n).s₀)+tailMass t) ∧
    |leftSum ρ ξ g t-front t*mix (scaledMoment ρ 3) (scaledMoment ρ 4) (scaledMoment ρ 5)
      (fun i => ∑ n ∈ J, (one g₀ t n*(S n).l₁ i+nul g₀ t n*(S n).l₀ i))| ≤
      front t*(∑ n ∈ J, (one g₀ t n*(S n).p₁+nul g₀ t n*(S n).p₀)+tailMass t) ∧
    |rightSum ρ ξ g t-front t*mix (scaledMoment ξ 3) (scaledMoment ξ 4) (scaledMoment ξ 5)
      (fun i => ∑ n ∈ J, (one g₀ t n*(S n).r₁ i+nul g₀ t n*(S n).r₀ i))| ≤
      front t*(∑ n ∈ J, (one g₀ t n*(S n).q₁+nul g₀ t n*(S n).q₀)+tailMass t) ∧
    chordAbs ρ ξ g t ≤ front t*(∑ n ∈ J, (one g₀ t n*(S n).k₁+nul g₀ t n*(S n).k₀)+tailMass t) := by
  have hF := front_pos t
  have hT : 0 ≤ tailMass t := by unfold tailMass;have := Real.exp_pos t;positivity
  have hd : ∀ n : ℤ, |(g-n/50)-(g₀-n/50)| ≤ r := fun n => by
    rw [show (g-n/50)-(g₀-n/50) = g-g₀ by ring];exact hg
  have hJ : J ⊆ indexList g := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := h.inside n hn
    refine Finset.mem_filter.mpr ⟨h₁,?_⟩
    have h₃ := abs_sub_abs_le_abs_sub (g-n/50) (g₀-n/50)
    linarith only [h₂,h₃,hd n]
  have hin : ∀ n ∈ J, (S n).Holds ρ ξ (n/50) (g-n/50) t (exp t*E (n/50)) (E (g₀-n/50)) :=
    fun n hn => h.fits n hn ρ ξ hρ hξ (g-n/50) t (hd n)
  have hout : ∀ n ∈ indexList g, n ∉ J → _ := fun n hn hn' =>
    far_term hρ hξ (z:=n/50) (y:=g-n/50) t (by
      have h₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have h₂ : (-700:ℝ) ≤ n := by exact_mod_cast h₁.1
      have h₃ : (n:ℝ) ≤ 700 := by exact_mod_cast h₁.2
      exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₃]⟩)
      (Finset.mem_filter.mp hn).2 (by
        refine (h.outside n hn').imp id fun h₁ => ?_
        have h₃ := abs_sub_abs_le_abs_sub (g₀-n/50) (g-n/50)
        have h₄ := hd n
        rw [abs_sub_comm] at h₄
        linarith only [h₁,h₃,h₄])
  refine ⟨?_,?_,?_,?_⟩
  · exact split_sum hJ (index_card g) hF hT (fun n hn => (hin n hn).main)
      (fun n hn hn' => (hout n hn hn').1)
  · rw [mix_sum]
    exact split_sum hJ (index_card g) hF hT (fun n hn => (hin n hn).left)
      (fun n hn hn' => (hout n hn hn').2.1)
  · rw [mix_sum]
    exact split_sum hJ (index_card g) hF hT (fun n hn => (hin n hn).right)
      (fun n hn hn' => (hout n hn hn').2.2.1)
  have h₁ := split_sum (c:=fun _ => 0) (f:=fun n => |chordPrice ρ ξ g t (n/50)|)
    (e:=fun n => one g₀ t n*(S n).k₁+nul g₀ t n*(S n).k₀) hJ (index_card g) hF hT
    (fun n hn => by
      have := (hin n hn).cost
      rw [show (n:ℝ)/50+(g-n/50) = g by ring] at this
      rw [mul_zero,sub_zero,abs_abs]
      exact this)
    (fun n hn hn' => by
      have := (hout n hn hn').2.2.2
      rw [show (n:ℝ)/50+(g-n/50) = g by ring] at this
      rw [abs_abs]
      exact this)
  rw [Finset.sum_const_zero,mul_zero,sub_zero] at h₁
  exact (le_abs_self _).trans h₁
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
