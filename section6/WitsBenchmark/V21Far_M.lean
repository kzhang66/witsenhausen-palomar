/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W19Seg_T

@[expose] public section

/-! ### V21Far -/
section
/-! What the test of omitted terms gives for one row (the reasoning of `rowTail_good`, with the size of the speeds as a hypothesis). -/
namespace W21
open W19 Finset
set_option autoImplicit false
variable {P : Panel} {M : Marks P.S.L} {D : Data}
variable {y J T : ℝ} {Y Jq Tq hw V : Q} {g : Seg} {s : ℕ}

/-- Column term and end term of the speeds. -/
noncomputable def colV (D : Data) (y J T : ℝ) (i : ℕ) : ℝ := D.colT y T (D.mean y) i*(J/D.den y T)
noncomputable def jumpV (P : Panel) (D : Data) (y J T : ℝ) (c : ℕ) (e : Bool) : ℝ := (bif e then -1 else 1)*(D.sideT y T (D.mean y) (cutAt P c) e*(J/D.den y T))
theorem speed_val (P : Panel) (D : Data) (y J T : ℝ) (i c : ℕ) :
    jumpV P D y J T c false+jumpV P D y J T c true+∑ j ∈ range D.C, colV D y J T j*(D.q j c-D.q i c) = D.speed y J (cutAt P c) c i := by
  rw [D.speed_eq y T J]
  simp only [jumpV,colV,cond_true,cond_false]
  ring

structure Sizes (P : Panel) (D : Data) (y J h : ℝ) : Prop where
  y : |y| ≤ 60
  J : |J| ≤ 2
  h : |h| ≤ 126

theorem row_far (hP : PanelOK P M D) (hG : SegOK P D g) (hy : Mem P.S M 56 y Y)
    (hJ : Mem P.S M 56 J Jq) (hT : Mem P.S M 56 T Tq)
    (hh : Mem P.S M 56 (D.mean y-(y-D.U g.win)) hw) (hV : Mem P.S M 56 (J/D.den y T) V)
    (F : FarOK P D g Y Jq Tq hw ((V.mag/ONE+1)*4) s) :
    Sizes P D y J (D.mean y) ∧ (∀ i < D.C, i ∉ g.near → |colV D y J T i| *3*2^56 ≤ 1) ∧
      (∀ c < P.U, ∀ e, (c,e) ∉ g.src → |jumpV P D y J T c e| *2^56 ≤ 1) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  set h := D.mean y with hh'
  set v := J/D.den y T with hv'
  set n : ℕ := 50000*((V.mag/ONE+1)*4) with hn
  -- sizes
  have by_ : |y| ≤ 60 := by
    have h₁ := hy.abs
    have h₂ : ((Y.mag:ℕ):ℝ) ≤ ((60*ONE:ℕ):ℝ) := by exact_mod_cast F.y
    have h₃ : |y| *2^56 ≤ 60*2^56 := h₁.trans (h₂.trans (by norm_num [ONE]))
    exact le_of_mul_le_mul_right h₃ hp
  have bJ : |J| ≤ 2 := by
    have h₁ := hJ.abs
    have h₂ : ((Jq.mag:ℕ):ℝ) ≤ ((2*ONE:ℕ):ℝ) := by exact_mod_cast F.j
    have h₃ : |J| *2^56 ≤ 2*2^56 := h₁.trans (h₂.trans (by norm_num [ONE]))
    exact le_of_mul_le_mul_right h₃ hp
  have bw : |h-(y-D.U g.win)| ≤ 20 := by
    have h₁ := hh.abs
    have h₂ : ((hw.mag:ℕ):ℝ) ≤ ((20*ONE:ℕ):ℝ) := by exact_mod_cast F.w
    have h₃ : |h-(y-D.U g.win)| *2^56 ≤ 20*2^56 := h₁.trans (h₂.trans (by norm_num [ONE]))
    exact le_of_mul_le_mul_right h₃ hp
  have bh : |h| ≤ 126 := by
    have h₁ := hP.centre g.win hG.win
    have h₂ : h = (h-(y-D.U g.win)) + y + -D.U g.win := by ring
    rw [h₂]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    linarith
  have bn : ∀ i < D.C, ∀ k, |y-D.u i k| ≤ 112 := fun i hi k =>
    (abs_sub _ _).trans (by linarith [hP.node i hi k])
  have be : ∀ c < P.U, ∀ e, |y-D.v (cutAt P c) e| ≤ 112 := fun c hc e =>
    (abs_sub _ _).trans (by linarith [hP.endb c hc e])
  have bv : 4*|v| ≤ (((V.mag/ONE+1)*4:ℕ):ℝ) := by
    have h₁ := hV.abs
    have h₂ := (Nat.lt_div_mul_add (a:=V.mag) (b:=ONE) (by unfold ONE; positivity)).le
    have h₃ : (V.mag:ℝ) ≤ ((V.mag/ONE:ℕ):ℝ)*2^56+2^56 := by
      have : (V.mag:ℝ) ≤ ((V.mag/ONE:ℕ):ℝ)*((ONE:ℕ):ℝ)+((ONE:ℕ):ℝ) := by exact_mod_cast h₂
      rw [ONE_real] at this
      exact this
    have h₄ : |v| *2^56 ≤ (((V.mag/ONE:ℕ):ℝ)+1)*2^56 := h₁.trans (h₃.trans (le_of_eq (by ring)))
    have h₅ := le_of_mul_le_mul_right h₄ hp
    push_cast
    linarith
  have hn₀ : 0 < n := by rw [hn]; positivity
  have hnr : 200000*|v| ≤ (n:ℝ) := by
    rw [hn,Nat.cast_mul]
    push_cast at bv ⊢
    linarith
  have hn₁ : (200000:ℝ) ≤ n := by
    have : 200000 ≤ n := by
      rw [hn]
      have : 0 ≤ V.mag/ONE := Nat.zero_le _
      omega
    exact_mod_cast this
  set f₀ : ℕ → ℝ := fun i => colV D y J T i with hf₀
  set jr : ℕ → Bool → ℝ := fun c e => jumpV P D y J T c e with hjr
  have od : ∀ i < D.C, i ∉ g.near → |f₀ i| *3*2^56 ≤ 1 := by
    intro i hi hni
    have h₁ : |f₀ i| *3 = |∑ k, Real.exp (-T) * D.ν y i k *
        (((h-(y-D.u i k))*(y-D.u i k)+1)*(v*3))| := by
      have h₂ : ∑ k, Real.exp (-T) * D.ν y i k * (((h-(y-D.u i k))*(y-D.u i k)+1)*(v*3)) =
          f₀ i*3 := by
        simp only [hf₀,colV]
        rw [D.colT_sum y T h i,sum_mul,sum_mul]
        exact sum_congr rfl fun k _ => by ring
      rw [h₂,abs_mul (f₀ i) 3]
      norm_num
    rw [h₁]
    refine omit_cell hP hy hT hi hn₀ (F.source.cell i hi hni) (F:=27000*(|v| *3)) (fun k => ?_)
      (by positivity) (by linarith [abs_nonneg v])
    rw [abs_mul,abs_mul v 3]
    norm_num
    exact mul_le_mul_of_nonneg_right (poly_tilt bh (bn i hi k)) (by positivity)
  have oj : ∀ c < P.U, ∀ e, (c,e) ∉ g.src → |jr c e| *2^56 ≤ 1 := by
    intro c hc e hni
    have h₁ : jr c e = Real.exp (-((y-D.v (cutAt P c) e)^2/2)+D.L (cutAt P c) e-T) *
        ((bif e then -1 else 1)*0.2*(h-(y-D.v (cutAt P c) e))*v) := by
      simp only [hjr,jumpV,Data.sideT]
      ring
    rw [h₁]
    refine omit_end hP hy hT hc e hn₀ (F.source.edge c hc e hni) (F:=1*0.2*238*|v|) ?_
      (by linarith [abs_nonneg v])
    rw [abs_mul,abs_mul,abs_mul]
    have h₂ : |(bif e then (-1:ℝ) else 1)| = 1 := by cases e <;> simp
    rw [h₂,abs_of_pos (by norm_num : (0:ℝ) < 0.2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (poly_diff bh (be c hc e))
      (by norm_num)) (abs_nonneg _)
  exact ⟨⟨by_,bJ,bh⟩,od,oj⟩

theorem row_concl (hP : PanelOK P M D) (hy : Mem P.S M 56 y Y) (H : Sizes P D y J (D.mean y))
    {v : ℕ} (F : FarOK P D g Y Jq Tq hw v s) (hs₂ : 2 ≤ s) (speedB : ∀ i < D.C, ∀ c < P.U, |D.speed y J (cutAt P c) c i| ≤ s) :
    (∀ i < D.C, i ∉ g.site → ∀ β : ℝ, |β| *2^56 ≤ (cellAt P i).bz → ∀ c < P.U,
      |Real.exp (-(β^2/2))*siteV D y i β*D.speed y J (cutAt P c) c i| * 2^56 ≤ 1) ∧
    (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ g.obs → ∀ c' < P.U,
      |priceV D y (cutAt P c) e*D.speed y J (cutAt P c') c' (endAt (cutAt P c) e)| * 2^56 ≤ 1) ∧
    (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ g.obs → |gradV D y J (cutAt P c) e| * 2^56 ≤ 64) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  obtain ⟨by_,bJ,bh⟩ := H
  set h := D.mean y with hh'
  have be : ∀ c < P.U, ∀ e, |y-D.v (cutAt P c) e| ≤ 112 := fun c hc e =>
    (abs_sub _ _).trans (by linarith [hP.endb c hc e])
  have hs₀ : 0 < 50000*s := by omega
  have hs₂r : (2:ℝ) ≤ s := by exact_mod_cast hs₂
  have hu := unit_small
  refine ⟨?_,?_,?_⟩
  · intro i hi hni β hβ c hc
    have hβ' : |β| ≤ ((cellAt P i).bz:ℝ)/2^56 := by rwa [le_div_iff₀ hp]
    have h₁ := gapN_sq hy (hP.cell i hi).U (b:=((cellAt P i).bz:ℝ)/2^56)
      (by rw [div_mul_cancel₀ _ hp.ne']) hβ'
    have h₂ := far_obs hs₀ h₁ (F.site i hi hni)
    have b₁ : |β| ≤ 6 := by
      have h₃ : (((cellAt P i).bz:ℕ):ℝ) ≤ ((6*ONE:ℕ):ℝ) := by exact_mod_cast hP.reach i hi
      have h₄ : |β| *2^56 ≤ 6*2^56 := hβ.trans (h₃.trans (by norm_num [ONE]))
      exact le_of_mul_le_mul_right h₄ hp
    have b₂ : |y-D.U i-β| ≤ 112 := by
      have h₃ : y-D.U i-β = y + -D.U i + -β := by ring
      rw [h₃]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg,abs_neg]
      linarith [hP.centre i hi]
    have h₃ : Real.exp (-(β^2/2))*siteV D y i β*D.speed y J (cutAt P c) c i =
        Real.exp (-((y-D.U i-β)^2/2))*(unitR*((h-(y-D.U i-β))*(y-D.U i-β)+1)*
          D.speed y J (cutAt P c) c i) := by
      unfold siteV siteK
      have h₄ : Real.exp (-((y-D.U i-β)^2/2)) =
          Real.exp (-(β^2/2))*Real.exp (-((y-D.U i)^2/2))*Real.exp ((y-D.U i)*β) := by
        rw [←Real.exp_add,←Real.exp_add]
        congr 1
        ring
      rw [h₄]
      ring
    rw [h₃,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h₅ : |unitR*((h-(y-D.U i-β))*(y-D.U i-β)+1)*D.speed y J (cutAt P c) c i| ≤ (50000*s:ℕ) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu.1]
      have := mul_le_mul (mul_le_mul hu.2 (poly_tilt bh b₂) (abs_nonneg _) (by norm_num))
        (speedB i hi c hc) (abs_nonneg _) (by norm_num)
      refine this.trans ?_
      push_cast
      linarith
    calc
      _ ≤ Real.exp (-((y-D.U i-β)^2/2))*(50000*s:ℕ)*2^56 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (Real.exp_pos _).le) hp.le
      _ = _ := by ring
      _ ≤ 1 := h₂
  · intro c hc e hni c' hc'
    have h₁ := gapN_sq hy (hP.endv c hc e) (b:=0) (bN:=0) (by simp) (β:=0) (by simp)
    rw [sub_zero] at h₁
    have h₂ := far_obs hs₀ h₁ (F.obs c hc e hni)
    have h₃ := hP.cut c hc
    have h₄ : endAt (cutAt P c) e < D.C := by
      unfold endAt
      cases e <;> simp <;> omega
    have h₅ : priceV D y (cutAt P c) e*D.speed y J (cutAt P c') c' (endAt (cutAt P c) e) =
        Real.exp (-((y-D.v (cutAt P c) e)^2/2))*(unitR*(h-(y-D.v (cutAt P c) e))*
          D.speed y J (cutAt P c') c' (endAt (cutAt P c) e)) := by
      unfold priceV
      ring
    rw [h₅,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h₆ : |unitR*(h-(y-D.v (cutAt P c) e))*
        D.speed y J (cutAt P c') c' (endAt (cutAt P c) e)| ≤ (50000*s:ℕ) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu.1]
      have := mul_le_mul (mul_le_mul hu.2 (poly_diff bh (be c hc e)) (abs_nonneg _) (by norm_num))
        (speedB _ h₄ c' hc') (abs_nonneg _) (by norm_num)
      refine this.trans ?_
      push_cast
      linarith
    calc
      _ ≤ Real.exp (-((y-D.v (cutAt P c) e)^2/2))*(50000*s:ℕ)*2^56 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ (Real.exp_pos _).le) hp.le
      _ = _ := by ring
      _ ≤ 1 := h₂
  · intro c hc e hni
    have h₁ := gapN_sq hy (hP.endv c hc e) (b:=0) (bN:=0) (by simp) (β:=0) (by simp)
    rw [sub_zero] at h₁
    have h₂ := far_obs hs₀ h₁ (F.obs c hc e hni)
    set d := y-D.v (cutAt P c) e with hd'
    have bd := be c hc e
    have h₅ : gradV D y J (cutAt P c) e =
        Real.exp (-(d^2/2))*(unitR*(h-d)*((h-d)*d/2+1)*J) := by
      unfold gradV priceV
      ring
    have h₆ : |unitR*(h-d)*((h-d)*d/2+1)*J| ≤ 6400000 := by
      have a₁ : |(h-d)*d/2+1| ≤ 13400 := by
        calc
          _ ≤ |(h-d)*d/2| + |(1:ℝ)| := abs_add_le _ _
          _ ≤ 238*112/2+1 := by
            rw [abs_div,abs_mul,abs_one,abs_of_pos (by norm_num : (0:ℝ) < 2)]
            exact add_le_add (div_le_div_of_nonneg_right
              (mul_le_mul (poly_diff bh bd) bd (abs_nonneg _) (by norm_num)) (by norm_num)) le_rfl
          _ ≤ _ := by norm_num
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hu.1]
      refine (mul_le_mul (mul_le_mul (mul_le_mul hu.2 (poly_diff bh bd) (abs_nonneg _) (by norm_num))
        a₁ (abs_nonneg _) (by norm_num)) bJ (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [h₅,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h₇ : Real.exp (-(d^2/2))*2^56*100000 ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h₂
      push_cast
      linarith
    have h₈ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ Real.exp (-(d^2/2))*2^56)
    calc
      _ = Real.exp (-(d^2/2))*2^56*|unitR*(h-d)*((h-d)*d/2+1)*J| := by ring
      _ ≤ _ := h₈
      _ ≤ 64 := by linarith

end W21
end

/-! ### V22Far -/
section
/-! What the test of omitted terms gives for one row (the reasoning of `rowTail_good`, with the size of the speeds as a hypothesis). -/
namespace W22
open W19 Finset
set_option autoImplicit false
variable {P : Panel} {M : Marks P.S.L} {D : Data}
variable {y J T : ℝ} {Y Jq Tq hw V : Q} {g : Seg} {s : ℕ}

/-- Column term and end term of the speeds. -/
noncomputable def colV (D : Data) (y J T : ℝ) (i : ℕ) : ℝ := D.colT y T (D.mean y) i*(J/D.den y T)
noncomputable def jumpV (P : Panel) (D : Data) (y J T : ℝ) (c : ℕ) (e : Bool) : ℝ := (bif e then -1 else 1)*(D.sideT y T (D.mean y) (cutAt P c) e*(J/D.den y T))
theorem speed_val (P : Panel) (D : Data) (y J T : ℝ) (i c : ℕ) :
    jumpV P D y J T c false+jumpV P D y J T c true+∑ j ∈ range D.C, colV D y J T j*(D.q j c-D.q i c) = D.speed y J (cutAt P c) c i := by
  rw [D.speed_eq y T J]
  simp only [jumpV,colV,cond_true,cond_false]
  ring

structure Sizes (P : Panel) (D : Data) (y J h : ℝ) : Prop where
  y : |y| ≤ 60
  J : |J| ≤ 2
  h : |h| ≤ 126

theorem row_far (hP : PanelOK P M D) (hG : SegOK P D g) (hy : Mem P.S M 56 y Y)
    (hJ : Mem P.S M 56 J Jq) (hT : Mem P.S M 56 T Tq)
    (hh : Mem P.S M 56 (D.mean y-(y-D.U g.win)) hw) (hV : Mem P.S M 56 (J/D.den y T) V)
    (F : FarOK P D g Y Jq Tq hw ((V.mag/ONE+1)*4) s) :
    Sizes P D y J (D.mean y) ∧ (∀ i < D.C, i ∉ g.near → |colV D y J T i| *3*2^56 ≤ 1) ∧
      (∀ c < P.U, ∀ e, (c,e) ∉ g.src → |jumpV P D y J T c e| *2^56 ≤ 1) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  set h := D.mean y with hh'
  set v := J/D.den y T with hv'
  set n : ℕ := 50000*((V.mag/ONE+1)*4) with hn
  -- sizes
  have by_ : |y| ≤ 60 := by
    have h₁ := hy.abs
    have h₂ : ((Y.mag:ℕ):ℝ) ≤ ((60*ONE:ℕ):ℝ) := by exact_mod_cast F.y
    have h₃ : |y| *2^56 ≤ 60*2^56 := h₁.trans (h₂.trans (by norm_num [ONE]))
    exact le_of_mul_le_mul_right h₃ hp
  have bJ : |J| ≤ 2 := by
    have h₁ := hJ.abs
    have h₂ : ((Jq.mag:ℕ):ℝ) ≤ ((2*ONE:ℕ):ℝ) := by exact_mod_cast F.j
    have h₃ : |J| *2^56 ≤ 2*2^56 := h₁.trans (h₂.trans (by norm_num [ONE]))
    exact le_of_mul_le_mul_right h₃ hp
  have bw : |h-(y-D.U g.win)| ≤ 20 := by
    have h₁ := hh.abs
    have h₂ : ((hw.mag:ℕ):ℝ) ≤ ((20*ONE:ℕ):ℝ) := by exact_mod_cast F.w
    have h₃ : |h-(y-D.U g.win)| *2^56 ≤ 20*2^56 := h₁.trans (h₂.trans (by norm_num [ONE]))
    exact le_of_mul_le_mul_right h₃ hp
  have bh : |h| ≤ 126 := by
    have h₁ := hP.centre g.win hG.win
    have h₂ : h = (h-(y-D.U g.win)) + y + -D.U g.win := by ring
    rw [h₂]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    linarith
  have bn : ∀ i < D.C, ∀ k, |y-D.u i k| ≤ 112 := fun i hi k =>
    (abs_sub _ _).trans (by linarith [hP.node i hi k])
  have be : ∀ c < P.U, ∀ e, |y-D.v (cutAt P c) e| ≤ 112 := fun c hc e =>
    (abs_sub _ _).trans (by linarith [hP.endb c hc e])
  have bv : 4*|v| ≤ (((V.mag/ONE+1)*4:ℕ):ℝ) := by
    have h₁ := hV.abs
    have h₂ := (Nat.lt_div_mul_add (a:=V.mag) (b:=ONE) (by unfold ONE; positivity)).le
    have h₃ : (V.mag:ℝ) ≤ ((V.mag/ONE:ℕ):ℝ)*2^56+2^56 := by
      have : (V.mag:ℝ) ≤ ((V.mag/ONE:ℕ):ℝ)*((ONE:ℕ):ℝ)+((ONE:ℕ):ℝ) := by exact_mod_cast h₂
      rw [ONE_real] at this
      exact this
    have h₄ : |v| *2^56 ≤ (((V.mag/ONE:ℕ):ℝ)+1)*2^56 := h₁.trans (h₃.trans (le_of_eq (by ring)))
    have h₅ := le_of_mul_le_mul_right h₄ hp
    push_cast
    linarith
  have hn₀ : 0 < n := by rw [hn]; positivity
  have hnr : 200000*|v| ≤ (n:ℝ) := by
    rw [hn,Nat.cast_mul]
    push_cast at bv ⊢
    linarith
  have hn₁ : (200000:ℝ) ≤ n := by
    have : 200000 ≤ n := by
      rw [hn]
      have : 0 ≤ V.mag/ONE := Nat.zero_le _
      omega
    exact_mod_cast this
  set f₀ : ℕ → ℝ := fun i => colV D y J T i with hf₀
  set jr : ℕ → Bool → ℝ := fun c e => jumpV P D y J T c e with hjr
  have od : ∀ i < D.C, i ∉ g.near → |f₀ i| *3*2^56 ≤ 1 := by
    intro i hi hni
    have h₁ : |f₀ i| *3 = |∑ k, Real.exp (-T) * D.ν y i k *
        (((h-(y-D.u i k))*(y-D.u i k)+1)*(v*3))| := by
      have h₂ : ∑ k, Real.exp (-T) * D.ν y i k * (((h-(y-D.u i k))*(y-D.u i k)+1)*(v*3)) =
          f₀ i*3 := by
        simp only [hf₀,colV]
        rw [D.colT_sum y T h i,sum_mul,sum_mul]
        exact sum_congr rfl fun k _ => by ring
      rw [h₂,abs_mul (f₀ i) 3]
      norm_num
    rw [h₁]
    refine omit_cell hP hy hT hi hn₀ (F.source.cell i hi hni) (F:=27000*(|v| *3)) (fun k => ?_)
      (by positivity) (by linarith [abs_nonneg v])
    rw [abs_mul,abs_mul v 3]
    norm_num
    exact mul_le_mul_of_nonneg_right (poly_tilt bh (bn i hi k)) (by positivity)
  have oj : ∀ c < P.U, ∀ e, (c,e) ∉ g.src → |jr c e| *2^56 ≤ 1 := by
    intro c hc e hni
    have h₁ : jr c e = Real.exp (-((y-D.v (cutAt P c) e)^2/2)+D.L (cutAt P c) e-T) *
        ((bif e then -1 else 1)*0.2*(h-(y-D.v (cutAt P c) e))*v) := by
      simp only [hjr,jumpV,Data.sideT]
      ring
    rw [h₁]
    refine omit_end hP hy hT hc e hn₀ (F.source.edge c hc e hni) (F:=1*0.2*238*|v|) ?_
      (by linarith [abs_nonneg v])
    rw [abs_mul,abs_mul,abs_mul]
    have h₂ : |(bif e then (-1:ℝ) else 1)| = 1 := by cases e <;> simp
    rw [h₂,abs_of_pos (by norm_num : (0:ℝ) < 0.2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (poly_diff bh (be c hc e))
      (by norm_num)) (abs_nonneg _)
  exact ⟨⟨by_,bJ,bh⟩,od,oj⟩

theorem row_concl (hP : PanelOK P M D) (hy : Mem P.S M 56 y Y) (H : Sizes P D y J (D.mean y))
    {v : ℕ} (F : FarOK P D g Y Jq Tq hw v s) (hs₂ : 2 ≤ s) (speedB : ∀ i < D.C, ∀ c < P.U, |D.speed y J (cutAt P c) c i| ≤ s) :
    (∀ i < D.C, i ∉ g.site → ∀ β : ℝ, |β| *2^56 ≤ (cellAt P i).bz → ∀ c < P.U,
      |Real.exp (-(β^2/2))*siteV D y i β*D.speed y J (cutAt P c) c i| * 2^56 ≤ 1) ∧
    (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ g.obs → ∀ c' < P.U,
      |priceV D y (cutAt P c) e*D.speed y J (cutAt P c') c' (endAt (cutAt P c) e)| * 2^56 ≤ 1) ∧
    (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ g.obs → |gradV D y J (cutAt P c) e| * 2^56 ≤ 64) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  obtain ⟨by_,bJ,bh⟩ := H
  set h := D.mean y with hh'
  have be : ∀ c < P.U, ∀ e, |y-D.v (cutAt P c) e| ≤ 112 := fun c hc e =>
    (abs_sub _ _).trans (by linarith [hP.endb c hc e])
  have hs₀ : 0 < 50000*s := by omega
  have hs₂r : (2:ℝ) ≤ s := by exact_mod_cast hs₂
  have hu := unit_small
  refine ⟨?_,?_,?_⟩
  · intro i hi hni β hβ c hc
    have hβ' : |β| ≤ ((cellAt P i).bz:ℝ)/2^56 := by rwa [le_div_iff₀ hp]
    have h₁ := gapN_sq hy (hP.cell i hi).U (b:=((cellAt P i).bz:ℝ)/2^56)
      (by rw [div_mul_cancel₀ _ hp.ne']) hβ'
    have h₂ := far_obs hs₀ h₁ (F.site i hi hni)
    have b₁ : |β| ≤ 6 := by
      have h₃ : (((cellAt P i).bz:ℕ):ℝ) ≤ ((6*ONE:ℕ):ℝ) := by exact_mod_cast hP.reach i hi
      have h₄ : |β| *2^56 ≤ 6*2^56 := hβ.trans (h₃.trans (by norm_num [ONE]))
      exact le_of_mul_le_mul_right h₄ hp
    have b₂ : |y-D.U i-β| ≤ 112 := by
      have h₃ : y-D.U i-β = y + -D.U i + -β := by ring
      rw [h₃]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg,abs_neg]
      linarith [hP.centre i hi]
    have h₃ : Real.exp (-(β^2/2))*siteV D y i β*D.speed y J (cutAt P c) c i =
        Real.exp (-((y-D.U i-β)^2/2))*(unitR*((h-(y-D.U i-β))*(y-D.U i-β)+1)*
          D.speed y J (cutAt P c) c i) := by
      unfold siteV siteK
      have h₄ : Real.exp (-((y-D.U i-β)^2/2)) =
          Real.exp (-(β^2/2))*Real.exp (-((y-D.U i)^2/2))*Real.exp ((y-D.U i)*β) := by
        rw [←Real.exp_add,←Real.exp_add]
        congr 1
        ring
      rw [h₄]
      ring
    rw [h₃,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h₅ : |unitR*((h-(y-D.U i-β))*(y-D.U i-β)+1)*D.speed y J (cutAt P c) c i| ≤ (50000*s:ℕ) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu.1]
      have := mul_le_mul (mul_le_mul hu.2 (poly_tilt bh b₂) (abs_nonneg _) (by norm_num))
        (speedB i hi c hc) (abs_nonneg _) (by norm_num)
      refine this.trans ?_
      push_cast
      linarith
    calc
      _ ≤ Real.exp (-((y-D.U i-β)^2/2))*(50000*s:ℕ)*2^56 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (Real.exp_pos _).le) hp.le
      _ = _ := by ring
      _ ≤ 1 := h₂
  · intro c hc e hni c' hc'
    have h₁ := gapN_sq hy (hP.endv c hc e) (b:=0) (bN:=0) (by simp) (β:=0) (by simp)
    rw [sub_zero] at h₁
    have h₂ := far_obs hs₀ h₁ (F.obs c hc e hni)
    have h₃ := hP.cut c hc
    have h₄ : endAt (cutAt P c) e < D.C := by
      unfold endAt
      cases e <;> simp <;> omega
    have h₅ : priceV D y (cutAt P c) e*D.speed y J (cutAt P c') c' (endAt (cutAt P c) e) =
        Real.exp (-((y-D.v (cutAt P c) e)^2/2))*(unitR*(h-(y-D.v (cutAt P c) e))*
          D.speed y J (cutAt P c') c' (endAt (cutAt P c) e)) := by
      unfold priceV
      ring
    rw [h₅,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h₆ : |unitR*(h-(y-D.v (cutAt P c) e))*
        D.speed y J (cutAt P c') c' (endAt (cutAt P c) e)| ≤ (50000*s:ℕ) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu.1]
      have := mul_le_mul (mul_le_mul hu.2 (poly_diff bh (be c hc e)) (abs_nonneg _) (by norm_num))
        (speedB _ h₄ c' hc') (abs_nonneg _) (by norm_num)
      refine this.trans ?_
      push_cast
      linarith
    calc
      _ ≤ Real.exp (-((y-D.v (cutAt P c) e)^2/2))*(50000*s:ℕ)*2^56 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ (Real.exp_pos _).le) hp.le
      _ = _ := by ring
      _ ≤ 1 := h₂
  · intro c hc e hni
    have h₁ := gapN_sq hy (hP.endv c hc e) (b:=0) (bN:=0) (by simp) (β:=0) (by simp)
    rw [sub_zero] at h₁
    have h₂ := far_obs hs₀ h₁ (F.obs c hc e hni)
    set d := y-D.v (cutAt P c) e with hd'
    have bd := be c hc e
    have h₅ : gradV D y J (cutAt P c) e =
        Real.exp (-(d^2/2))*(unitR*(h-d)*((h-d)*d/2+1)*J) := by
      unfold gradV priceV
      ring
    have h₆ : |unitR*(h-d)*((h-d)*d/2+1)*J| ≤ 6400000 := by
      have a₁ : |(h-d)*d/2+1| ≤ 13400 := by
        calc
          _ ≤ |(h-d)*d/2| + |(1:ℝ)| := abs_add_le _ _
          _ ≤ 238*112/2+1 := by
            rw [abs_div,abs_mul,abs_one,abs_of_pos (by norm_num : (0:ℝ) < 2)]
            exact add_le_add (div_le_div_of_nonneg_right
              (mul_le_mul (poly_diff bh bd) bd (abs_nonneg _) (by norm_num)) (by norm_num)) le_rfl
          _ ≤ _ := by norm_num
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hu.1]
      refine (mul_le_mul (mul_le_mul (mul_le_mul hu.2 (poly_diff bh bd) (abs_nonneg _) (by norm_num))
        a₁ (abs_nonneg _) (by norm_num)) bJ (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [h₅,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h₇ : Real.exp (-(d^2/2))*2^56*100000 ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h₂
      push_cast
      linarith
    have h₈ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ Real.exp (-(d^2/2))*2^56)
    calc
      _ = Real.exp (-(d^2/2))*2^56*|unitR*(h-d)*((h-d)*d/2+1)*J| := by ring
      _ ≤ _ := h₈
      _ ≤ 64 := by linarith

end W22
end

/-! ### W19Shift -/
section
/-! The shifted observation point and its Jacobian. -/
namespace W19
open Finset
set_option autoImplicit false

noncomputable def lg (x : ℝ) : ℝ := 1/(1+Real.exp (-x))

theorem lg_pos (x : ℝ) : 0 ≤ lg x := by unfold lg; positivity
theorem lg_le (x : ℝ) : lg x ≤ 1 := by
  unfold lg
  rw [div_le_one (by positivity)]
  linarith [Real.exp_pos (-x)]
theorem lg_neg (x : ℝ) : lg (-x) = 1-lg x := by
  unfold lg
  rw [neg_neg]
  have h : Real.exp x*Real.exp (-x) = 1 := by rw [←Real.exp_add]; simp
  have h₁ : 1+Real.exp x ≠ 0 := by positivity
  have h₂ : 1+Real.exp (-x) ≠ 0 := by positivity
  field_simp
  linarith

theorem lg_step {x y : ℝ} (h : y ≤ x) : lg x-lg y ≤ x-y ∧ 0 ≤ lg x-lg y := by
  have hx := Real.exp_pos (-x)
  have hy := Real.exp_pos (-y)
  have he : lg x-lg y = (Real.exp (-y)-Real.exp (-x))/((1+Real.exp (-x))*(1+Real.exp (-y))) := by
    unfold lg
    field_simp; ring
  have h₁ : Real.exp (-x) = Real.exp (-y)*Real.exp (-(x-y)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  have h₂ : 1-(x-y) ≤ Real.exp (-(x-y)) := by
    have := Real.add_one_le_exp (-(x-y))
    linarith
  have h₃ : Real.exp (-y)-Real.exp (-x) ≤ Real.exp (-y)*(x-y) := by
    rw [h₁]
    nlinarith
  have h₄ : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
  rw [he]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have h₅ : 0 ≤ x-y := by linarith
    have h₆ : Real.exp (-y) ≤ (1+Real.exp (-x))*(1+Real.exp (-y)) := by nlinarith
    calc
      _ ≤ _ := h₃
      _ ≤ (1+Real.exp (-x))*(1+Real.exp (-y))*(x-y) := mul_le_mul_of_nonneg_right h₆ h₅
      _ = _ := by ring
  · exact div_nonneg (by linarith) (by positivity)

theorem lg_lip (x y : ℝ) : |lg x-lg y| ≤ |x-y| := by
  rcases le_total y x with h | h
  · obtain ⟨h₁,h₂⟩ := lg_step h
    rw [abs_of_nonneg h₂,abs_of_nonneg (by linarith)]
    exact h₁
  · obtain ⟨h₁,h₂⟩ := lg_step h
    rw [abs_sub_comm (lg x),abs_sub_comm x,abs_of_nonneg h₂,abs_of_nonneg (by linarith)]
    exact h₁

/-- The quotient used by `sig`, for an enclosure of `exp (-u)`. -/
theorem quot_ok {I : Iv} {u : ℝ} (hI : I.has 60 (Real.exp (-u))) :
    |lg (-u)*2^56 - ((I.hi*2^56/(2^60+I.hi):ℕ):ℝ)| ≤ ((I.hi-I.lo) >>> 4 : ℕ) + 2 ∧
      I.hi*2^56/(2^60+I.hi) ≤ 2^56 := by
  obtain ⟨h₁,h₂⟩ := hI
  set E := Real.exp (-u) with hE
  have hE₀ : 0 < E := Real.exp_pos _
  have hlg : lg (-u) = E/(1+E) := by
    unfold lg
    rw [neg_neg]
    have h : Real.exp u*E = 1 := by rw [hE,←Real.exp_add]; simp
    have h₃ : 1+Real.exp u ≠ 0 := by positivity
    have h₄ : 1+E ≠ 0 := by positivity
    field_simp
    linarith
  have hp : 0 < 2^60+I.hi := by positivity
  have hpr : (0:ℝ) < 2^60+I.hi := by positivity
  have hle : I.lo ≤ I.hi := by exact_mod_cast h₁.trans h₂
  set q := I.hi*2^56/(2^60+I.hi) with hq
  -- floor
  have f₁ : (q:ℝ)*(2^60+I.hi) ≤ I.hi*2^56 := by
    have := Nat.div_mul_le_self (I.hi*2^56) (2^60+I.hi)
    exact_mod_cast this
  have f₂ : (I.hi:ℝ)*2^56 ≤ (q:ℝ)*(2^60+I.hi)+(2^60+I.hi) := by
    have := (Nat.lt_div_mul_add (a:=I.hi*2^56) (b:=2^60+I.hi) hp).le
    exact_mod_cast this
  have g₁ : (q:ℝ) ≤ I.hi*2^56/(2^60+I.hi) := by rwa [le_div_iff₀ hpr]
  have g₂ : (I.hi:ℝ)*2^56/(2^60+I.hi) ≤ q+1 := by
    rw [div_le_iff₀ hpr]
    linarith
  -- monotone part
  have hx : E/(1+E)*2^56 = (E*2^60)*2^56/(2^60+E*2^60) := by
    have : (2:ℝ)^60+E*2^60 = 2^60*(1+E) := by ring
    rw [this]
    field_simp
  set z := E*2^60 with hz
  have hz₀ : 0 < z := by positivity
  have hd : (I.hi:ℝ)*2^56/(2^60+I.hi) - z*2^56/(2^60+z) =
      (I.hi-z)*2^116/((2^60+I.hi)*(2^60+z)) := by
    field_simp
    ring
  have hd₀ : 0 ≤ (I.hi:ℝ)-z := by linarith
  have d₁ : 0 ≤ (I.hi:ℝ)*2^56/(2^60+I.hi) - z*2^56/(2^60+z) := by
    rw [hd]
    positivity
  have d₂ : (I.hi:ℝ)*2^56/(2^60+I.hi) - z*2^56/(2^60+z) ≤ (I.hi-z)/2^4 := by
    rw [hd,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₃ : (2:ℝ)^120 ≤ (2^60+I.hi)*(2^60+z) := by
      have h₀ : (0:ℝ) ≤ I.hi := Nat.cast_nonneg _
      nlinarith
    calc
      ((I.hi:ℝ)-z)*2^116*2^4 = (I.hi-z)*2^120 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ hd₀
  have d₃ : ((I.hi:ℝ)-z)/2^4 ≤ ((I.hi-I.lo) >>> 4 : ℕ) + 1 := by
    refine le_trans ?_ (shift_nat (I.hi-I.lo) 4)
    rw [Nat.cast_sub hle]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  constructor
  · rw [hlg,hx,abs_le]
    constructor <;> linarith
  · rw [hq]
    refine Nat.div_le_of_le_mul ?_
    calc
      I.hi*2^56 ≤ (2^60+I.hi)*2^56 := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      _ = _ := rfl

theorem sig_ok {t : ℤ} {x : ℝ} (h : |x*2^56-t| ≤ 2) :
    |lg x*2^56-((sig t).1:ℝ)| ≤ ((sig t).2:ℝ) ∧ 0 ≤ (sig t).1 ∧ (sig t).1 ≤ 2^56 := by
  have hp : (0:ℝ) < 2^56 := by positivity
  set u : ℝ := (t.natAbs:ℝ)/2^56 with hu
  set I : Iv := bif Nat.ble 4035225266123964416 t.natAbs then ⟨0,16⟩ else expI (-(t.natAbs:ℤ)) with hI
  have hI₀ : I.has 60 (Real.exp (-u)) := by
    cases hb : Nat.ble 4035225266123964416 t.natAbs
    · have h₁ : t.natAbs < 4035225266123964416 := by
        refine Nat.lt_of_not_le fun hh => ?_
        rw [Nat.ble_eq_true_of_le hh] at hb
        exact Bool.noConfusion hb
      have h₂ : |((-(t.natAbs:ℤ):ℤ):ℝ)| ≤ 2^62 := by
        rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
        have : (t.natAbs:ℝ) ≤ 4035225266123964416 := by exact_mod_cast h₁.le
        exact this.trans (by norm_num)
      have h₃ := expI_ok h₂
      rw [hI,hb,cond_false]
      have h₄ : ((-(t.natAbs:ℤ):ℤ):ℝ)/2^56 = -u := by
        rw [hu,Int.cast_neg,Int.cast_natCast]
        ring
      rwa [h₄] at h₃
    · have h₁ : 4035225266123964416 ≤ t.natAbs := Nat.le_of_ble_eq_true hb
      rw [hI,hb,cond_true]
      refine ⟨by simpa using mul_nonneg (Real.exp_pos (-u)).le (by positivity : (0:ℝ) ≤ 2^60),?_⟩
      have h₂ : -u ≤ -56 := by
        rw [hu,neg_le_neg_iff,le_div_iff₀ hp]
        have : (4035225266123964416:ℝ) ≤ t.natAbs := by exact_mod_cast h₁
        exact le_trans (by norm_num) this
      have h₃ := exp_small h₂
      have h₄ : Real.exp (-u)*2^60 = Real.exp (-u)*2^56*16 := by ring
      rw [h₄]
      push_cast
      linarith
  obtain ⟨hq,hq'⟩ := quot_ok hI₀
  set q := I.hi*2^56/(2^60+I.hi) with hqq
  set n := (I.hi-I.lo) >>> 4 with hn
  have hs : sig t = (bif decide (t < 0) then (q:ℤ) else 2^56-q,n+4) := rfl
  have hl := lg_lip x ((t:ℝ)/2^56)
  have hl' : |lg x*2^56-lg ((t:ℝ)/2^56)*2^56| ≤ 2 := by
    rw [←sub_mul,abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_right hl hp.le).trans ?_
    have : |x-(t:ℝ)/2^56| *2^56 = |x*2^56-t| := by
      rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp]
      congr 1
      field_simp
    rwa [this]
  have hc : ((n+4:ℕ):ℝ) = (n:ℝ)+4 := by push_cast; ring
  rw [hs]
  dsimp only
  by_cases ht : t < 0
  · have hd : decide (t < 0) = true := decide_eq_true ht
    rw [hd,cond_true]
    have h₁ : (t:ℝ)/2^56 = -u := by
      rw [hu,natAbs_real,abs_of_neg (by exact_mod_cast ht)]
      ring
    rw [h₁] at hl'
    refine ⟨?_,by positivity,by exact_mod_cast hq'⟩
    have h₂ : lg x*2^56-((q:ℤ):ℝ) = (lg x*2^56-lg (-u)*2^56)+(lg (-u)*2^56-(q:ℝ)) := by
      push_cast
      ring
    rw [h₂,hc]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have hd : decide (t < 0) = false := decide_eq_false ht
    rw [hd,cond_false]
    have h₁ : (t:ℝ)/2^56 = u := by
      rw [hu,natAbs_real,abs_of_nonneg (by exact_mod_cast not_lt.mp ht)]
    rw [h₁] at hl'
    have h₃ : (q:ℤ) ≤ 2^56 := by exact_mod_cast hq'
    refine ⟨?_,by linarith,by have : (0:ℤ) ≤ q := Int.natCast_nonneg q; linarith⟩
    have h₄ : lg u*2^56 = 2^56-lg (-u)*2^56 := by rw [lg_neg]; ring
    have h₂ : lg x*2^56-((2^56-(q:ℤ):ℤ):ℝ) =
        (lg x*2^56-lg u*2^56)+-(lg (-u)*2^56-(q:ℝ)) := by
      rw [h₄]
      push_cast
      ring
    rw [h₂,hc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith

variable {S : Shape} {M : Marks S.L}

/-- Product with a real number known at scale `2^56` up to `n` units. -/
theorem Mem.coefn {x c : ℝ} {A : Q} (h : Mem S M 56 x A) {k : ℤ} {n : ℕ} (hc : |c*2^56-k| ≤ (n:ℝ)) :
    Mem S M (56+56) (x*c) ((A.times k).pad (n*A.mag)) := by
  have h₁ : Mem S M (56+56) (k*x/2^56) (A.times k) := by
    obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h.times k).ex
    refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
    have he : (k:ℝ)*x/2^56*2^(56+56) = k*x*2^56 := by ring
    rwa [he]
  refine h₁.weaken ?_
  have he : x*c*2^(56+56) - (k:ℝ)*x/2^56*2^(56+56) = (c*2^56-k)*(x*2^56) := by ring
  rw [he,abs_mul]
  push_cast
  exact mul_le_mul hc h.mag (abs_nonneg _) (Nat.cast_nonneg _)

/-- Real increments of the shift and their packs. -/
def HasS (S : Shape) (M : Marks S.L) : (ℕ → ℝ) → List (ℤ × Q) → Prop
  | _,[] => True
  | δ,s::l => Mem S M 56 (δ 0) s.2 ∧ HasS S M (fun n => δ (n+1)) l
/-- `∑ δ i * f (2 x - cut i)`. -/
noncomputable def stepSum (f : ℝ → ℝ) (x : ℝ) : (ℕ → ℝ) → List (ℤ × Q) → ℝ
  | _,[] => 0
  | δ,s::l => δ 0*f (2*x-(s.1:ℝ)/2^56)+stepSum f x (fun n => δ (n+1)) l

noncomputable def bell (x : ℝ) : ℝ := 2*lg x*(1-lg x)

theorem bell_ok {t : ℤ} {x : ℝ} (h : |x*2^56-t| ≤ 2) :
    |bell x*2^56-(Int.cast ((2*(sig t).1*(ONE-(sig t).1)) >>> 56) : ℝ)| ≤ ((2*(sig t).2+2:ℕ):ℝ) := by
  obtain ⟨h₁,h₂,h₃⟩ := sig_ok h
  set g := (sig t).1
  set n := (sig t).2
  have hp : (0:ℝ) < 2^56 := by positivity
  have hg₀ : (0:ℝ) ≤ g := by exact_mod_cast h₂
  have hg₁ : (g:ℝ) ≤ 2^56 := by exact_mod_cast h₃
  set r : ℝ := (g:ℝ)/2^56 with hr
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r ≤ 1 := by rwa [hr,div_le_one hp]
  have h₄ : ((2*g*((ONE:ℕ)-g):ℤ):ℝ)/2^56 = 2*r*(1-r)*2^56 := by
    rw [ONE_int,hr]
    push_cast
    ring
  have h₆ : |2*r*(1-r)*2^56-(Int.cast ((2*g*((ONE:ℕ)-g)) >>> 56) : ℝ)| ≤ 1 := by
    have h := floor_err (2*g*((ONE:ℕ)-g)) 56
    rw [h₄] at h
    rw [Int.shiftRight_eq_div_pow]
    refine le_of_eq_of_le ?_ h
    norm_num
  generalize hz : (2*g*((ONE:ℕ)-g)) >>> 56 = z at h₆ ⊢
  push_cast at h₆ ⊢
  have h₇ : bell x-2*r*(1-r) = 2*(lg x-r)*(1-lg x-r) := by unfold bell; ring
  have h₈ : |1-lg x-r| ≤ 1 := by
    have := lg_pos x
    have := lg_le x
    rw [abs_le]
    constructor <;> linarith
  have h₉ : |lg x-r| *2^56 ≤ n := by
    have : |lg x-r| *2^56 = |lg x*2^56-g| := by
      rw [show lg x*2^56-g = (lg x-r)*2^56 by rw [hr]; field_simp,abs_mul,abs_of_pos hp]
    rw [this]
    exact h₁
  have h₀ : |bell x*2^56-2*r*(1-r)*2^56| ≤ 2*(n:ℝ) := by
    rw [←sub_mul,h₇,abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      2*|lg x-r| * |1-lg x-r| *2^56 = 2*(|lg x-r| *2^56)*|1-lg x-r| := by ring
      _ ≤ 2*(|lg x-r| *2^56)*1 := mul_le_mul_of_nonneg_left h₈ (by positivity)
      _ ≤ _ := by linarith
  have he : bell x*2^56-(z:ℝ) = (bell x*2^56-2*r*(1-r)*2^56)+(2*r*(1-r)*2^56-(z:ℝ)) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem fold_shift {x : ℝ} {x' : ℤ} (hx : |x*2^56-x'| ≤ 1) (l : List (ℤ × Q)) {δ : ℕ → ℝ}
    (h : HasS S M δ l) {a b : ℝ} {A B : Q} (hA : Mem S M (56+56) a A) (hB : Mem S M (56+56) b B) :
    let r := l.foldl (fun (A : Q × Q) (s : ℤ × Q) =>
      let g := sig (2*x'-s.1)
      let m := s.2.mag
      let d := (2*g.1*(ONE-g.1)) >>> 56
      ((A.1.add (s.2.times g.1)).pad (g.2*m),(A.2.add (s.2.times d)).pad ((2*g.2+2)*m))) (A,B)
    Mem S M (56+56) (a+stepSum lg x δ l) r.1 ∧ Mem S M (56+56) (b+stepSum bell x δ l) r.2 := by
  induction l generalizing δ a b A B with
  | nil => simpa [stepSum] using ⟨hA,hB⟩
  | cons s l ih =>
    have ht : |(2*x-(s.1:ℝ)/2^56)*2^56-((2*x'-s.1:ℤ):ℝ)| ≤ 2 := by
      have : (2*x-(s.1:ℝ)/2^56)*2^56-((2*x'-s.1:ℤ):ℝ) = 2*(x*2^56-x') := by
        push_cast
        field_simp
        ring
      rw [this,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    have h₁ := hA.add (h.1.coefn (sig_ok ht).1)
    have h₂ := hB.add (h.1.coefn (bell_ok ht))
    rw [←add_pad] at h₁ h₂
    have h₃ := ih h.2 h₁ h₂
    simp only [List.foldl_cons,stepSum]
    rw [←add_assoc,←add_assoc]
    exact h₃

theorem Mem.up56 {x : ℝ} {A : Q} (h : Mem S M 56 x A) : Mem S M (56+56) x (A.times ONE) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h.times ONE).ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  have he : (((ONE:ℕ):ℤ):ℝ)*x*2^56 = x*2^(56+56) := by unfold ONE; push_cast; ring
  rwa [he] at h₅

/-- The real shifted observation and its Jacobian at mesh point `j`. -/
noncomputable def shiftY (P : Panel) (e₀ : ℝ) (δ : ℕ → ℝ) (j : ℤ) : ℝ :=
  (j:ℝ)/P.H+(e₀+stepSum lg ((j:ℝ)/P.H) δ P.steps)
noncomputable def shiftJ (P : Panel) (δ : ℕ → ℝ) (j : ℤ) : ℝ :=
  1+stepSum bell ((j:ℝ)/P.H) δ P.steps

theorem rows_ok {P : Panel} {M : Marks P.S.L} (hS : P.S.Fits) (hH : 0 < P.H) {e₀ : ℝ} {δ : ℕ → ℝ}
    (h₀ : Mem P.S M 56 e₀ P.base) (h : HasS P.S M δ P.steps) :
    Rows P M (shiftY P e₀ δ) (shiftJ P δ) := by
  have h56 : 56 ≤ P.S.F.k := by have := hS.wide; omega
  have hx : ∀ j : ℤ, |(j:ℝ)/P.H*2^56-((j*ONE/P.H:ℤ):ℝ)| ≤ 1 := fun j => by
    have h₁ := floor_div (j*ONE) hH
    have h₂ : ((j*ONE:ℤ):ℝ)/(P.H:ℝ) = (j:ℝ)/P.H*2^56 := by
      unfold ONE
      push_cast
      ring
    rwa [h₂] at h₁
  have h1 : Mem P.S M (56+56) 1 ⟨ONE*ONE,0,0,0,0,0⟩ := Mem.const P.S M _ (by
    unfold ONE
    push_cast
    norm_num)
  have key := fun j : ℤ => fold_shift (S:=P.S) (M:=M) (hx j) P.steps h h₀.up56 h1
  constructor
  · intro j
    have h₁ := Mem.down hS h56 (key j).1
    have h₂ : Mem P.S M 56 ((j:ℝ)/P.H) ⟨j*ONE/P.H,0,0,0,0,1⟩ :=
      Mem.const P.S M 56 (by simpa using hx j)
    have h₃ := h₁.add h₂
    rw [add_comm] at h₃
    exact h₃
  · intro j
    exact Mem.down hS h56 (key j).2

end W19
end
