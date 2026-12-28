module
public import WitsBounds.C3Few
public import WitsBounds.SourceWeights
@[expose] public section
/- Kaiqing Zhang, AI-assisted. A pair of unequal weight vectors, 1+y and
   75((1+y)/100+y^2(1+y/3)/2). The second one carries a small share of the
   source, so that its table may be much shorter than the first. -/
namespace ContactsV3.Pair
open Four MeasureTheory Finset ContactsV3.Link
open Set (Icc)
open Four.Source (T cubic common_nn primitive deriv_primitive good good_bound)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def U (y : ℝ) := 1+y
def V (y : ℝ) := (3+3*y+150*y^2+50*y^3)/4
def b0 (D p : ℝ) := T (-(D^2*(2*p-1)^2)/200)*((1-p)*(1-(2*p-1)^2/100))
def b1 (D p : ℝ) := T (-(D^2*(2*p-1)^2)/200)*((1-p)*((2*p-1)^2/75))
def moment0 (D : ℝ) := 1-(D^2/200)/3+(D^2/200)^2/10-(D^2/200)^3/42
def moment2 (D : ℝ) := 1/3-(D^2/200)/5+(D^2/200)^2/14-(D^2/200)^3/54
def m0 (D : ℝ) := moment0 D-moment2 D/100
def m1 (D : ℝ) := moment2 D/75
def Pointwise (D X w v : ℝ) : Prop :=
  w ≤ D*density X*U (X*D/50) ∧ v ≤ D*density X*V (X*D/50)

theorem b0_nn {D p : ℝ} (hd : 0 ≤ D) (hd' : D ≤ 2) (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ b0 D p := by
  have h1 : (2*p-1)^2 ≤ 1 := by nlinarith [hp.1,hp.2]
  exact mul_nonneg (common_nn hd hd' hp) (mul_nonneg (sub_nonneg.mpr hp.2) (by linarith))

theorem b1_nn {D p : ℝ} (hd : 0 ≤ D) (hd' : D ≤ 2) (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ b1 D p :=
  mul_nonneg (common_nn hd hd' hp) (mul_nonneg (sub_nonneg.mpr hp.2) (by positivity))

theorem blend (D X p : ℝ) :
    b0 D p*(D*density X*U (X*D/50)) + b1 D p*(D*density X*V (X*D/50)) +
    b0 D (1-p)*(D*density (-X)*U (-X*D/50)) +
    b1 D (1-p)*(D*density (-X)*V (-X*D/50)) =
    D*density X*(T (-(D^2*(2*p-1)^2)/200)*T (X*D/50*(1-2*p))) := by
  rw [show density (-X) = density X by simp [density_eq,density5]]
  unfold b0 b1
  rw [show (2*(1-p)-1)^2 = (2*p-1)^2 by ring]
  generalize T (-(D^2*(2*p-1)^2)/200) = c
  unfold U V T
  ring

theorem envelope {D X p w v u t : ℝ} (hd : 0 ≤ D) (hd' : D ≤ 2)
    (hp : p ∈ Icc (0:ℝ) 1) (h : Pointwise D X w v) (hr : Pointwise D (-X) u t) :
    b0 D p*w + b1 D p*v + b0 D (1-p)*u + b1 D (1-p)*t ≤ D*density (X+D*(p-1/2)) := by
  have hp' : 1-p ∈ Icc (0:ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  apply le_trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h.1 (b0_nn hd hd' hp))
    (mul_le_mul_of_nonneg_left h.2 (b1_nn hd hd' hp)))
    (mul_le_mul_of_nonneg_left hr.1 (b0_nn hd hd' hp')))
    (mul_le_mul_of_nonneg_left hr.2 (b1_nn hd hd' hp')))
  rw [blend]
  have hdn : 0 ≤ D*density X := by unfold density noise phi0; positivity
  apply le_trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (cubic (X*D/50*(1-2*p))) (common_nn hd hd' hp)).trans
      (mul_le_mul_of_nonneg_right (cubic (-(D^2*(2*p-1)^2)/200))
        (Real.exp_pos _).le)) hdn)
  rw [density_eq, density_eq]
  unfold density5
  rw [← Real.exp_add, show -((X+D*(p-1/2))^2)/50 =
    -(X^2)/50 + (-(D^2*(2*p-1)^2)/200 + X*D/50*(1-2*p)) by ring]
  simp only [Real.exp_add]
  exact le_of_eq (by ring)

theorem integrate (D A B : ℝ) :
    (∫ p in (0:ℝ)..1, b0 D p*A + b1 D p*B + b0 D (1-p)*A + b1 D (1-p)*B) = m0 D*A+m1 D*B := by
  let a := A
  let b := B/75-A/100
  let d := D^2/200
  have hd (p : ℝ) : HasDerivAt (primitive a b d)
      (b0 D p*A + b1 D p*B + b0 D (1-p)*A + b1 D (1-p)*B) p := by
    convert deriv_primitive a b d p using 1
    unfold b0 b1 a b d
    rw [show (2*(1-p)-1)^2 = (2*p-1)^2 by ring,
      show -(D^2/200)*(2*p-1)^2 = -(D^2*(2*p-1)^2)/200 by ring]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hd p) (by
    apply Continuous.intervalIntegrable
    unfold b0 b1 T
    fun_prop)]
  unfold primitive a b d m0 m1 moment0 moment2
  ring

def mix (D v A B C E : ℝ) :=
  b0 D v*A + b1 D v*B + b0 D (1-v)*C + b1 D (1-v)*E

theorem mix_mono {D v A B C E A' B' C' E' : ℝ} (hd : 0 ≤ D) (hu : D ≤ 2)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (h1 : A ≤ A') (h2 : B ≤ B')
    (h3 : C ≤ C') (h4 : E ≤ E') : mix D v A B C E ≤ mix D v A' B' C' E' := by
  have hv' : 1-v ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hv.2],by linarith [hv.1]⟩
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1 (b0_nn hd hu hv))
    (mul_le_mul_of_nonneg_left h2 (b1_nn hd hu hv)))
    (mul_le_mul_of_nonneg_left h3 (b0_nn hd hu hv')))
    (mul_le_mul_of_nonneg_left h4 (b1_nn hd hu hv'))

theorem mix_int (D A B C E : ℝ) :
    (∫ v in (0:ℝ)..1, mix D v A B C E) =
      m0 D * ((A+C)/2) + m1 D * ((B+E)/2) := by
  let F := fun v => mix D v A B C E
  let G := fun v => mix D v (A+C) (B+E) (A+C) (B+E)
  have hF : Continuous F := by unfold F mix b0 b1 T; fun_prop
  have he : G = fun v => F v + F (1-v) := by
    funext v; unfold F G mix; rw [sub_sub_cancel]; ring
  have hm : (∫ v in (0:ℝ)..1, G v) = Pair.m0 D*(A+C)+Pair.m1 D*(B+E) :=
    integrate D _ _
  rw [he,intervalIntegral.integral_add (hF.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_comp_sub_left,
    sub_self,sub_zero] at hm
  change (∫ v in (0:ℝ)..1, F v) = Pair.m0 D*((A+C)/2)+Pair.m1 D*((B+E)/2)
  linarith only [hm]
def Weights (N : ℕ) (D : ℝ) (w q : ℕ → ℝ) :=
  ∀ i ∈ range (2*N+1), Pointwise D (Four.Source.X N D i) (w i) (q i)

theorem at_site {N : ℕ} {D v : ℝ} {w q : ℕ → ℝ} (hw : Weights N D w q)
    (hd : 0 ≤ D) (hu : D ≤ 2) (hv : v ∈ Set.Icc (0:ℝ) 1)
    {i : ℕ} (hi : i ∈ range (2*N+1)) :
    mix D v (w i) (q i) (rev N w i) (rev N q i) ≤ lifted N D v i := by
  have hr := hw (2*N-i) (by rw [mem_range]; omega)
  rw [Four.Source.X_rev D hi] at hr
  exact envelope hd hu hv (hw i hi) hr

theorem at_edge {N : ℕ} {D v : ℝ} {w q : ℕ → ℝ} (hw : Weights N D w q)
    (hd : 0 ≤ D) (hu : D ≤ 2) (hv : v ∈ Set.Icc (0:ℝ) 1)
    {i : ℕ} (hi : i ∈ range (2*N)) :
    mix D v (min (w i) (w (i+1))) (min (q i) (q (i+1)))
      (min (rev N w i) (rev N w (i+1))) (min (rev N q i) (rev N q (i+1))) ≤
      min (lifted N D v i) (lifted N D v (i+1)) := by
  rw [mem_range] at hi
  refine le_min ?_ ?_
  · exact (mix_mono hd hu hv (min_le_left _ _) (min_le_left _ _)
      (min_le_left _ _) (min_le_left _ _)).trans (at_site hw hd hu hv (mem_range.mpr (by omega)))
  · exact (mix_mono hd hu hv (min_le_right _ _) (min_le_right _ _)
      (min_le_right _ _) (min_le_right _ _)).trans (at_site hw hd hu hv (mem_range.mpr (by omega)))

theorem mix_add (D v A B C E a b c e : ℝ) :
    mix D v (A+a) (B+b) (C+c) (E+e) = mix D v A B C E + mix D v a b c e := by
  unfold mix; ring

theorem mix_sum (D v : ℝ) (S : Finset ℕ) (A B C E : ℕ → ℝ) :
    mix D v (∑ i ∈ S, A i) (∑ i ∈ S, B i) (∑ i ∈ S, C i) (∑ i ∈ S, E i) =
      ∑ i ∈ S, mix D v (A i) (B i) (C i) (E i) := by
  simp only [mix,Finset.mul_sum,Finset.sum_add_distrib]

theorem mix_mul (D v A B C E U : ℝ) :
    mix D v (A*U) (B*U) (C*U) (E*U) = mix D v A B C E * U := by
  unfold mix; ring

theorem mix_edge (D v A B C E L U : ℝ) :
    mix D v (A/L*U) (B/L*U) (C/L*U) (E/L*U) = mix D v A B C E / L * U := by
  unfold mix; ring

theorem mix_path {N d : ℕ} {D v : ℝ} {w q : ℕ → ℝ} (hw : Weights N D w q)
    (hD : 0 ≤ D) (hu : D ≤ 2) (hv : v ∈ Set.Icc (0:ℝ) 1)
    {c h δ : ℝ} {R : ℝ → ℝ} {p : ℤ → ℝ} (hr : ∀ y, 0 ≤ R y)
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ j : ℤ, p j ≤ c*h^2*((j:ℝ)+δ)^2)
    (hd : 2 ≤ d) (a : ℕ → ℤ) :
    mix D v (path N d c h δ w p R a) (path N d c h δ q p R a)
      (path N d c h δ (rev N w) p R a) (path N d c h δ (rev N q) p R a) ≤
      path N d c h δ (lifted N D v) p R a := by
  unfold path
  rw [mix_add,mix_sum,mix_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    rw [mix_mul]
    exact mul_le_mul_of_nonneg_right (at_site hw hD hu hv hi)
      (add_nonneg (sub_nonneg.mpr (hcap _)) (hr _))
  · apply Finset.sum_le_sum
    intro i hi
    rw [mix_edge]
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (at_edge hw hD hu hv hi) (by linarith))
      (Finset.sum_nonneg (fun j _ => hp j))
theorem single_phase {N d : ℕ} {D c b h δ : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hh : 0 < h) (hd : 2 ≤ d)
    (hD : 0 < D) (hu : D ≤ 2) (he : D = d*(h/b))
    {R : ℝ → ℝ} (hr : ∀ y, 0 ≤ R y) (hm : Measurable R)
    (hi : Integrable (fun x => density x * offer c b h δ R x 0))
    {p : ℤ → ℝ} (hp : ∀ j, 0 ≤ p j) (hcap : ∀ j : ℤ, p j ≤ c*h^2*((j:ℝ)+δ)^2)
    {w q : ℕ → ℝ} (hw : Weights N D w q)
    {A B C E : ℝ}
    (hA : Test N d c h δ w p R A) (hB : Test N d c h δ q p R B)
    (hC : Test N d c h δ (rev N w) p R C) (hE : Test N d c h δ (rev N q) p R E) :
    m0 D*((A+C)/2)+m1 D*((B+E)/2) ≤ phase c b h δ R := by
  obtain ⟨a,_,ha,_,_,_,hn,hI,hL⟩ := recover hc hb hh hr hm hi hp hcap hd
  rw [← mix_int]
  apply le_trans _ hL
  apply bins N hD hI hn (by unfold mix b0 b1 T; fun_prop)
  intro v hv
  let t := b*(D*(v-1/2))
  let u := fun i => a (slice N D i v)
  have ho := row_order ha N d he v
  apply le_trans (mix_mono hD.le hu hv (hA t u ho) (hB t u ho) (hC t u ho) (hE t u ho))
  exact (mix_path hw hD.le hu hv (fun y => hr (y+t)) hp hcap hd u).trans
    (row_bound N hd hb hD he R a hp v)

theorem phase_link {N d : ℕ} {D c b h δ : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hh : 0 < h) (hd : 2 ≤ d)
    (hD : 0 < D) (hu : D ≤ 2) (he : D = d*(h/b))
    {R : ℝ → ℝ} (hr : ∀ y, 0 ≤ R y) (hm : Measurable R)
    (hi : Integrable (fun x => density x * offer c b h δ R x 0))
    {p : ℤ → ℝ} (hp : ∀ j, 0 ≤ p j) (hcap : ∀ j : ℤ, p j ≤ c*h^2*((j:ℝ)+δ)^2)
    {w q : ℕ → ℝ} (hw : Weights N D w q)
    {δ' : ℝ} {k : ℤ} (hk : δ+δ' = k) {p' : ℤ → ℝ} (hp' : ∀ j, p' (-j-k)=p j)
    {A B C E : ℝ}
    (hA : Test N d c h δ w p R A) (hB : Test N d c h δ q p R B)
    (hC : Test N d c h δ' w p' (fun y => R (-y)) C)
    (hE : Test N d c h δ' q p' (fun y => R (-y)) E) :
    m0 D*((A+C)/2)+m1 D*((B+E)/2) ≤ phase c b h δ R :=
  single_phase hc hb hh hd hD hu he hr hm hi hp hcap hw hA hB
    (reflect_test hk hp' hC) (reflect_test hk hp' hE)
theorem paired_lower {N d : ℕ} {D c b h δ : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hh : 0 < h) (hd : 2 ≤ d)
    (hD : 0 < D) (hu : D ≤ 2) (he : D = d*(h/b))
    {R : ℝ → ℝ} (hr : Regular R)
    {w q : ℕ → ℝ} (hw : Weights N D w q)
    {δ' : ℝ} {k : ℤ} (hk : δ+δ' = k)
    {p p' : ℤ → ℝ} (hp : ∀ j, p' (-j-k)=p j)
    {A B C E : ℝ} (ha : Knot N d c h δ w q p R A B)
    (hb' : Knot N d c h δ' w q p' R C E) :
    lower c b h R δ (m0 D*((A+C)/2)+m1 D*((B+E)/2)) := by
  intro t
  have ht := hr.shift t
  exact phase_link hc hb hh hd hD hu he ht.nn ht.meas (zero_int hc ht b h δ)
    ha.nonneg ha.bound hw hk hp (shift_test ha.first t) (shift_test ha.second t)
    (shift_reflect_test hb'.firstFlip t) (shift_reflect_test hb'.secondFlip t)

theorem rows_one {N d : ℕ} {D c b h : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hh : 0 < h) (hd : 2 ≤ d)
    (hD : 0 < D) (hu : D ≤ 2) (he : D = d*(h/b))
    {R : ℝ → ℝ} (hr : Regular R)
    {w q : ℕ → ℝ} (hw : Weights N D w q)
    {p₀ : ℤ → ℝ} (hf₀ : ∀ j, p₀ (-j)=p₀ j)
    {A₀ B₀ W₀ W₁ : ℝ}
    (h₀ : Knot N d c h 0 w q p₀ R (A₀-W₀*PhaseLift.err h) (B₀-W₁*PhaseLift.err h)) :
    m0 D*(A₀-W₀*PhaseLift.err h) +
      m1 D*(B₀-W₁*PhaseLift.err h)-c*h^2/6 ≤ average c b h R := by
  have l₀ := paired_lower hc hb hh hd hD hu he hr hw (k:=0) (by norm_num)
    (by simpa only [sub_zero] using hf₀) h₀ h₀
  exact le_trans (le_of_eq (by ring)) (one_knot hc hh hr l₀)

theorem rows_two {N d : ℕ} {D c b h : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hh : 0 < h) (hd : 2 ≤ d)
    (hD : 0 < D) (hu : D ≤ 2) (he : D = d*(h/b))
    {R : ℝ → ℝ} (hr : Regular R)
    {w q : ℕ → ℝ} (hw : Weights N D w q)
    {p₀ p₂ : ℤ → ℝ} (hf₀ : ∀ j, p₀ (-j)=p₀ j) (hf₂ : ∀ j, p₂ (-j-1)=p₂ j)
    {A₀ A₂ B₀ B₂ W₀ W₁ : ℝ}
    (h₀ : Knot N d c h 0 w q p₀ R (A₀-W₀*PhaseLift.err h) (B₀-W₁*PhaseLift.err h))
    (h₂ : Knot N d c h (1/2) w q p₂ R (A₂-W₀*PhaseLift.err h) (B₂-W₁*PhaseLift.err h)) :
    m0 D*((A₀+A₂)/2-W₀*PhaseLift.err h) +
      m1 D*((B₀+B₂)/2-W₁*PhaseLift.err h)-c*h^2/24 ≤ average c b h R := by
  have l₀ := paired_lower hc hb hh hd hD hu he hr hw (k:=0) (by norm_num)
    (by simpa only [sub_zero] using hf₀) h₀ h₀
  have l₂ := paired_lower hc hb hh hd hD hu he hr hw (k:=1) (by norm_num) hf₂ h₂ h₂
  exact le_trans (le_of_eq (by ring)) (two_knots hc hh hr l₀ l₂)
theorem three_knots {c : ℝ} (hc : 0 < c) {b h : ℝ} (hh : 0 < h)
    {R : ℝ → ℝ} (hr : Regular R) {A B C : ℝ}
    (ha : lower c b h R 0 A) (hb : lower c b h R (1/3) B) (he : lower c b h R (-1/3) C) :
    (A+B+C)/3-c*h^2/54 ≤ average c b h R := by
  have h1 := segment_len hc (L:=1/3) (by norm_num) hr ha (by simpa only [zero_add] using hb)
  have h2 := segment_len hc (L:=1/3) (by norm_num) hr hb
    (by simpa only [show (1/3:ℝ)+1/3 = -1/3+1 by norm_num] using lower_periodic he)
  have h3 := segment_len hc (L:=1/3) (by norm_num) hr (lower_periodic he)
    (by simpa only [show (-1/3+1:ℝ)+1/3 = 0+1 by norm_num] using lower_periodic ha)
  have m := add_le_add (add_le_add h1 h2) h3
  rw [zero_add,show (1/3:ℝ)+1/3 = -1/3+1 by norm_num,show (-1/3+1:ℝ)+1/3 = 1 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals (phase_int hc hr b h _ _) (phase_int hc hr b h _ _),
    intervalIntegral.integral_add_adjacent_intervals (phase_int hc hr b h _ _) (phase_int hc hr b h _ _)] at m
  rw [average_eq hc hh hr]
  linarith only [m]

theorem rows_three {N d : ℕ} {D c b h : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hh : 0 < h) (hd : 2 ≤ d)
    (hD : 0 < D) (hu : D ≤ 2) (he : D = d*(h/b))
    {R : ℝ → ℝ} (hr : Regular R)
    {w q : ℕ → ℝ} (hw : Weights N D w q)
    {p₀ p₁ p₃ : ℤ → ℝ} (hf₀ : ∀ j, p₀ (-j)=p₀ j) (hf₁ : ∀ j, p₃ (-j)=p₁ j)
    {A₀ A₁ A₃ B₀ B₁ B₃ W₀ W₁ : ℝ}
    (h₀ : Knot N d c h 0 w q p₀ R (A₀-W₀*PhaseLift.err h) (B₀-W₁*PhaseLift.err h))
    (h₁ : Knot N d c h (1/3) w q p₁ R (A₁-W₀*PhaseLift.err h) (B₁-W₁*PhaseLift.err h))
    (h₃ : Knot N d c h (-1/3) w q p₃ R (A₃-W₀*PhaseLift.err h) (B₃-W₁*PhaseLift.err h)) :
    m0 D*((A₀+A₁+A₃)/3-W₀*PhaseLift.err h) +
      m1 D*((B₀+B₁+B₃)/3-W₁*PhaseLift.err h)-c*h^2/54 ≤ average c b h R := by
  have hf₃ (j : ℤ) : p₁ (-j) = p₃ j := by simpa using (hf₁ (-j)).symm
  have l₀ := paired_lower hc hb hh hd hD hu he hr hw (k:=0) (by norm_num)
    (by simpa only [sub_zero] using hf₀) h₀ h₀
  have l₁ := paired_lower hc hb hh hd hD hu he hr hw (k:=0) (by norm_num)
    (by simpa only [sub_zero] using hf₁) h₁ h₃
  have l₃ := paired_lower hc hb hh hd hD hu he hr hw (k:=0) (by norm_num)
    (by simpa only [sub_zero] using hf₃) h₃ h₁
  exact le_trans (le_of_eq (by ring)) (three_knots hc hh hr l₀ l₁ l₃)

/- Integer sufficient conditions for the two weights. -/
def up (n d : ℕ) := d+n
def vp (n d : ℕ) := 3*d^3+3*n*d^2+150*n^2*d+50*n^3
def vm (n d : ℕ) := 3*d^3+150*n^2*d
def vn (n d : ℕ) := 3*n*d^2+50*n^3

def site (a b N i w v : ℕ) : Prop :=
  let j := (i-N)+(N-i)
  let c := eval5 (j*a) b
  let n := j*a^2
  let d := 50*b^2
  if N ≤ i then
    good a b c d (up n d) 0 w ∧ good a b c (4*d^3) (vp n d) 0 v
  else
    good a b c d d n w ∧ good a b c (4*d^3) (vm n d) (vn n d) v
instance (a b N i w v : ℕ) : Decidable (site a b N i w v) := by
  unfold site; dsimp only; infer_instance

theorem positive_formula (n d : ℕ) (hd : 0 < d) :
    U ((n:ℝ)/d) = ((up n d:ℝ)-(0:ℕ))/d ∧ V ((n:ℝ)/d) = ((vp n d:ℝ)-(0:ℕ))/(4*d^3:ℕ) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  unfold U V up vp
  push_cast
  constructor <;> field_simp <;> ring

theorem negative_formula (n d : ℕ) (hd : 0 < d) :
    U (-((n:ℝ)/d)) = ((d:ℝ)-n)/d ∧ V (-((n:ℝ)/d)) = ((vm n d:ℝ)-vn n d)/(4*d^3:ℕ) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  unfold U V vm vn
  push_cast
  constructor <;> field_simp <;> ring

theorem site_sound {a b N i w v : ℕ} {D : ℝ} (hb : 0 < b) (hd : D = (a:ℝ)/b)
    (ok : site a b N i w v) :
    Pointwise D (((i:ℝ)-N)*D) ((w:ℝ)/2^72) ((v:ℝ)/2^72) := by
  let j := (i-N)+(N-i)
  let n := j*a^2
  let d := 50*b^2
  have hd' : 0 < d := by unfold d; positivity
  have hr : 0 < 4*d^3 := by positivity
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hc := eval5_le (j*a) b hb
  have aux : (((j*a:ℕ):ℝ)/b) = (j:ℝ)*D := by rw [hd]; push_cast; ring
  rw [aux, ← density_eq] at hc
  have hz : (j:ℝ)*D*D/50 = (n:ℝ)/d := by
    unfold n d
    rw [hd]
    push_cast
    field_simp <;> ring
  unfold site at ok
  dsimp only at ok
  by_cases hi : N ≤ i
  · rw [if_pos hi] at ok
    have hx : (i:ℝ)-N = j := by
      unfold j
      rw [Nat.sub_eq_zero_of_le hi, add_zero, Nat.cast_sub hi]
    rw [hx]
    obtain ⟨h1,h2⟩ := positive_formula n d hd'
    rw [← hz] at h1 h2
    exact ⟨good_bound hb hd' hd hc h1 ok.1, good_bound hb hr hd hc h2 ok.2⟩
  · rw [if_neg hi] at ok
    have hn := le_of_not_ge hi
    have hx : (i:ℝ)-N = -(j:ℝ) := by
      unfold j
      rw [Nat.sub_eq_zero_of_le hn, zero_add, Nat.cast_sub hn]; ring
    rw [hx, neg_mul]
    have hc' : (eval5 (j*a) b:ℝ)/scale ≤ density (-(j*D)) := by
      simpa [density_eq, density5] using hc
    obtain ⟨h1,h2⟩ := negative_formula n d hd'
    rw [← hz, ← neg_div, ← neg_mul] at h1 h2
    exact ⟨good_bound hb hd' hd hc' h1 ok.1, good_bound hb hr hd hc' h2 ok.2⟩

def pairTest (a b N i w v : ℕ) : Prop := site a b N i w v ∧ 0 < w ∧ 0 < v
instance (a b N i w v : ℕ) : Decidable (pairTest a b N i w v) := by
  unfold pairTest; infer_instance

def verify (a b N : ℕ) (w v : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => verify a b N w v k && decide (pairTest a b N k (w k) (v k))

theorem covers {a b N : ℕ} {w v : ℕ → ℕ} {D : ℝ} (hb : 0 < b) (hd : D = (a:ℝ)/b)
    {m : ℕ} (ok : verify a b N w v m = true) (i : ℕ) (hi : i ∈ range m) :
    Pointwise D (((i:ℝ)-N)*D) ((w i:ℝ)/2^72) ((v i:ℝ)/2^72) ∧
      0 < (w i:ℝ)/2^72 ∧ 0 < (v i:ℝ)/2^72 := by
  rw [mem_range] at hi
  induction m with
  | zero => omega
  | succ m ih =>
    rw [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases he : i = m
    · subst i
      obtain ⟨h,h1,h2⟩ := ok.2
      exact ⟨site_sound hb hd h, by positivity, by positivity⟩
    · exact ih ok.1 (by omega)

end
end ContactsV3.Pair
#print axioms ContactsV3.Pair.rows_one
#print axioms ContactsV3.Pair.rows_two
#print axioms ContactsV3.Pair.rows_three
#print axioms ContactsV3.Pair.covers
