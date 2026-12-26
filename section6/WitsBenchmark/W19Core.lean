/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19Row

@[expose] public section

/-! Omitted terms, the conditional mean and the column speeds of one row. -/
namespace W19
open Finset
set_option autoImplicit false
variable {P : Panel} {M : Marks P.S.L} {D : Data}
variable {y J T h : ℝ} {Y Jq Tq hw V : Q} {win : ℕ}

/-- The logarithmic test, read as a real bound. -/
theorem far_exp (hT : Mem P.S M 56 T Tq) {n : ℕ} (hn : 0 < n) {lx : ℤ} {ρ : ℕ} {z : ℝ}
    (hρ : ((ρ*ρ:ℕ):ℝ) ≤ z^2*2^112)
    (h : ((lnTwo n+2*(Tq.dev:ℤ)-2*Tq.a)*ONE+2*lx*ONE : ℤ) ≤ (ρ*ρ:ℕ)) :
    Real.exp (-(z^2/2)-T+(lx:ℝ)/2^56) * 2^56 * n ≤ 1 := by
  refine tiny hn ?_
  have h₁ : (((lnTwo n+2*(Tq.dev:ℤ)-2*Tq.a)*ONE+2*lx*ONE : ℤ):ℝ) ≤ ((ρ*ρ:ℕ):ℝ) := by exact_mod_cast h
  have h₂ := h₁.trans hρ
  have h₃ := (abs_le.mp hT.dev).1
  have hp : (0:ℝ) < 2^56 := by positivity
  have h₄ : (((lnTwo n+2*(Tq.dev:ℤ)-2*Tq.a)*ONE+2*lx*ONE : ℤ):ℝ) =
      ((lnTwo n:ℝ)+2*(Tq.dev:ℝ)-2*(Tq.a:ℝ)+2*lx)*2^56 := by
    unfold ONE
    push_cast
    ring
  rw [h₄] at h₂
  have h₅ : z^2*2^112 = (z^2*2^56)*2^56 := by ring
  rw [h₅] at h₂
  have h₆ := le_of_mul_le_mul_right h₂ hp
  have h₇ : -(2*(-(z^2/2)-T+(lx:ℝ)/2^56)*2^56) = z^2*2^56+2*(T*2^56)-2*lx := by
    field_simp
    ring
  rw [h₇]
  linarith

theorem omit_cell (hP : PanelOK P M D) (hy : Mem P.S M 56 y Y) (hT : Mem P.S M 56 T Tq) {i : ℕ}
    (hi : i < D.C) {n : ℕ} (hn : 0 < n)
    (h : ((lnTwo n+2*(Tq.dev:ℤ)-2*Tq.a)*ONE+2*(cellAt P i).lx*ONE : ℤ) ≤
      (gapN Y (cellAt P i).U (cellAt P i).b*gapN Y (cellAt P i).U (cellAt P i).b:ℕ))
    {f : Fin 48 → ℝ} {F : ℝ} (hf : ∀ k, |f k| ≤ F) (hF₀ : 0 ≤ F) (hF : 2*F ≤ n) :
    |∑ k, Real.exp (-T) * D.ν y i k * f k| * 2^56 ≤ 1 := by
  have hC := hP.cell i hi
  have hp : (0:ℝ) < 2^56 := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set l : ℝ := ((cellAt P i).lx:ℝ)/2^56 with hl
  have h₁ : ∀ k, Real.exp (-T) * D.ν y i k ≤ D.W i k * (Real.exp (-l)/(2^56*n)) := by
    intro k
    have hb : |D.β i k| ≤ ((cellAt P i).b:ℝ)/2^56 := by rw [le_div_iff₀ hp]; exact hC.b k
    have h₂ := gapN_sq hy hC.U (b:=((cellAt P i).b:ℝ)/2^56) (by rw [div_mul_cancel₀ _ hp.ne']) hb
    have h₃ := far_exp hT hn h₂ h
    rw [←D.off_eq y i k] at h₃
    have h₄ : Real.exp (-T) * D.ν y i k =
        D.W i k * (Real.exp (-l) * Real.exp (-((y-D.u i k)^2/2)-T+l)) := by
      unfold Data.ν
      have : Real.exp (-T) * Real.exp (-((y-D.u i k)^2/2)) =
          Real.exp (-l) * Real.exp (-((y-D.u i k)^2/2)-T+l) := by
        rw [←Real.exp_add,←Real.exp_add]
        congr 1
        ring
      rw [←this]
      ring
    rw [h₄]
    refine mul_le_mul_of_nonneg_left ?_ (hP.pos i hi k)
    rw [div_eq_mul_inv (Real.exp (-l))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [←one_div,le_div_iff₀ (by positivity)]
    calc
      _ = Real.exp (-((y-D.u i k)^2/2)-T+l)*2^56*n := by ring
      _ ≤ 1 := h₃
  have h₀ : ∀ k, 0 ≤ Real.exp (-T) * D.ν y i k := fun k =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (hP.pos i hi k) (Real.exp_pos _).le)
  have h₅ : |∑ k, Real.exp (-T) * D.ν y i k * f k| ≤
      ∑ k, D.W i k * (Real.exp (-l)/(2^56*n)) * F := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul,abs_of_nonneg (h₀ k)]
    exact mul_le_mul (h₁ k) (hf k) (abs_nonneg _) ((h₀ k).trans (h₁ k))
  have h₆ : ∑ k, D.W i k * (Real.exp (-l)/(2^56*n)) * F =
      (∑ k, D.W i k) * ((Real.exp (-l)/(2^56*n)) * F) := by
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  rw [h₆] at h₅
  have h₇ : (∑ k, D.W i k) * ((Real.exp (-l)/(2^56*n)) * F) ≤
      2*Real.exp l * ((Real.exp (-l)/(2^56*n)) * F) :=
    mul_le_mul_of_nonneg_right (hP.top i hi) (by positivity)
  have h₈ : 2*Real.exp l * ((Real.exp (-l)/(2^56*n)) * F) = (2*F/n)/2^56 := by
    have : Real.exp l * Real.exp (-l) = 1 := by rw [←Real.exp_add]; simp
    calc
      _ = 2*(Real.exp l * Real.exp (-l))*F/(2^56*n) := by ring
      _ = _ := by rw [this,mul_one,div_div,mul_comm (n:ℝ)]
  rw [h₈] at h₇
  have h₉ := h₅.trans h₇
  rw [le_div_iff₀ hp] at h₉
  exact h₉.trans ((div_le_one hn').mpr hF)

theorem omit_end (hP : PanelOK P M D) (hy : Mem P.S M 56 y Y) (hT : Mem P.S M 56 T Tq) {c : ℕ}
    (hc : c < P.U) (e : Bool) {n : ℕ} (hn : 0 < n)
    (h : ((lnTwo n+2*(Tq.dev:ℤ)-2*Tq.a)*ONE+2*(knotAt P (cutAt P c) e).lx*ONE : ℤ) ≤
      (gapN Y (knotAt P (cutAt P c) e).u 0*gapN Y (knotAt P (cutAt P c) e).u 0:ℕ))
    {f F : ℝ} (hf : |f| ≤ F) (hF : F ≤ n) :
    |Real.exp (-((y-D.v (cutAt P c) e)^2/2)+D.L (cutAt P c) e-T) * f| * 2^56 ≤ 1 := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ := gapN_sq hy (hP.endv c hc e) (b:=0) (bN:=0) (by simp) (β:=0) (by simp)
  rw [sub_zero] at h₂
  have h₃ := far_exp hT hn h₂ h
  have h₄ : D.L (cutAt P c) e ≤ ((knotAt P (cutAt P c) e).lx:ℝ)/2^56 := by
    rw [le_div_iff₀ hp]
    exact hP.endt c hc e
  have h₅ : Real.exp (-((y-D.v (cutAt P c) e)^2/2)+D.L (cutAt P c) e-T) ≤
      Real.exp (-((y-D.v (cutAt P c) e)^2/2)-T+((knotAt P (cutAt P c) e).lx:ℝ)/2^56) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  have h₆ := mul_le_mul h₅ (hf.trans hF) (abs_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h₆ hp.le
    _ = _ := by ring
    _ ≤ 1 := h₃

/-! ### Mean -/
/-- What the tests of a row give: every omitted source term is below one unit. -/
structure FarSrc (P : Panel) (D : Data) (g : Seg) (Y T : Q) (n : ℕ) : Prop where
  cell : ∀ i < D.C, i ∉ g.near → ((lnTwo n+2*(T.dev:ℤ)-2*T.a)*ONE+2*(cellAt P i).lx*ONE : ℤ) ≤
    (gapN Y (cellAt P i).U (cellAt P i).b*gapN Y (cellAt P i).U (cellAt P i).b:ℕ)
  edge : ∀ c < P.U, ∀ e, (c,e) ∉ g.src →
    ((lnTwo n+2*(T.dev:ℤ)-2*T.a)*ONE+2*(knotAt P (cutAt P c) e).lx*ONE : ℤ) ≤
      (gapN Y (knotAt P (cutAt P c) e).u 0*gapN Y (knotAt P (cutAt P c) e).u 0:ℕ)

theorem den_ok (hP : PanelOK P M D) {g : Seg} (hg : g.near.Nodup) (hg' : ∀ i ∈ g.near, i < D.C)
    (hy : Mem P.S M 56 y Y) (hT : Mem P.S M 56 T Tq) {n : ℕ} (hn : 2 ≤ n) (hf : FarSrc P D g Y Tq n) :
    Mem P.S M 56 (D.den y T)
      ((g.near.map (srcAt P Tq Y)).foldl (fun (A : Q) (s : Src) => A.add (denQ P s)) ⟨0,0,0,0,0,16⟩) := by
  rw [List.foldl_map]
  refine kept_mem hg hg' (q:=fun i => denQ P (srcAt P Tq Y i)) (fun i hi => ?_) (fun i hi hn' => ?_)
    (hP.small.trans (by norm_num))
  · have hs := srcAt_ok hP hy hT (hg' i hi)
    exact hs.G.times' hP.fits hP.s56 hs.p0
  · rw [D.den_term y T i]
    exact omit_cell hP hy hT hi (by omega) (hf.cell i hi hn') (F:=1) (fun k => by simp) zero_le_one
      (by exact_mod_cast hn)

theorem num_ok (hP : PanelOK P M D) {g : Seg} (hg : g.near.Nodup) (hg' : ∀ i ∈ g.near, i < D.C)
    (hwin : win < D.C) (hy : Mem P.S M 56 y Y) (hT : Mem P.S M 56 T Tq) {n : ℕ} (hn : 200 ≤ n)
    (hf : FarSrc P D g Y Tq n) :
    Mem P.S M 56 (D.num y T win)
      ((g.near.map (srcAt P Tq Y)).foldl (fun (A : Q) (s : Src) => A.add (numQ P win s))
        ⟨0,0,0,0,0,16⟩) := by
  rw [List.foldl_map]
  refine kept_mem hg hg' (q:=fun i => numQ P win (srcAt P Tq Y i)) (fun i hi => ?_)
    (fun i hi hn' => ?_) (hP.small.trans (by norm_num))
  · exact numQ_ok hP hwin (hg' i hi) (srcAt_ok hP hy hT (hg' i hi))
  · rw [D.num_term y T win i]
    refine omit_cell hP hy hT hi (by omega) (hf.cell i hi hn') (F:=92) (fun k => ?_) (by norm_num) ?_
    · have h₁ := hP.centre win hwin
      have h₂ := hP.node i hi k
      calc
        _ ≤ |D.U win| + |D.u i k| := abs_sub _ _
        _ ≤ 92 := by linarith
    · have : (200:ℝ) ≤ n := by exact_mod_cast hn
      linarith

/-! ### Column speeds -/
theorem Mem.up {S : Shape} {M : Marks S.L} {x : ℝ} {A : Q} (h : Mem S M 56 x A) :
    Mem S M (56+60) x (A.times (2^60)) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h.times (2^60)).ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  have he : (((2:ℤ)^60:ℤ):ℝ)*x*2^56 = x*2^(56+60) := by push_cast; ring
  rwa [he] at h₅

theorem Mem.coefs {S : Shape} {M : Marks S.L} {x c : ℝ} {A : Q} (h : Mem S M 56 x A) {k : ℤ}
    (hc : |c*2^60-k| ≤ 1) : Mem S M (56+60) (x*c) ((A.times k).pad A.mag) := by
  have h₁ : Mem S M (56+60) (k*x/2^60) (A.times k) := by
    obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h.times k).ex
    refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
    have he : (k:ℝ)*x/2^60*2^(56+60) = k*x*2^56 := by ring
    rwa [he]
  refine h₁.weaken ?_
  have he : x*c*2^(56+60) - (k:ℝ)*x/2^60*2^(56+60) = (c*2^60-k)*(x*2^56) := by ring
  rw [he,abs_mul]
  calc
    _ ≤ 1*(A.mag:ℝ) := mul_le_mul hc h.mag (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem add_pad (A B : Q) (n : ℕ) : (A.add B).pad n = A.add (B.pad n) := by
  simp [Q.add,Q.pad,Nat.add_assoc]

/-- Sum over the kept ends of one column. -/
theorem pair_sum (l : List (ℕ × Bool)) (hl : l.Nodup) (c : ℕ) (f : Bool → ℝ) :
    (l.map fun x => if x.1 = c then f x.2 else 0).sum =
      (if (c,false) ∈ l then f false else 0) + (if (c,true) ∈ l then f true else 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := List.nodup_cons.mp hl
    rw [List.map_cons,List.sum_cons,ih h₁.2]
    obtain ⟨a,e⟩ := x
    by_cases ha : a = c
    · subst ha
      cases e
      · have : (a,false) ∉ l := h₁.1
        simp [this]
      · have : (a,true) ∉ l := h₁.1
        simp [this]
        ring
    · have h₂ : ∀ e', ((c,e') = (a,e)) = False := fun e' => by
        simp only [Prod.mk.injEq,eq_iff_iff,iff_false,not_and]
        exact fun h => absurd h.symm ha
      simp [ha,h₂]

theorem jump_fold {S : Shape} {M : Marks S.L} (l : List (ℕ × Bool)) (c : ℕ) (f : Bool → ℝ)
    (q : ℕ × Bool → Q) (h : ∀ x ∈ l, x.1 = c → Mem S M 56 (f x.2) (q x)) {a : ℝ} {A : Q}
    (hA : Mem S M (56+60) a A) :
    Mem S M (56+60) (a+(l.map fun x => if x.1 = c then f x.2 else 0).sum)
      (l.foldl (fun (A : Q) x => bif Nat.beq x.1 c then A.add ((q x).times (2^60)) else A) A) := by
  induction l generalizing a A with
  | nil => simpa using hA
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,←add_assoc,List.foldl_cons]
    refine ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) ?_
    by_cases hx : x.1 = c
    · have hb : Nat.beq x.1 c = true := by rw [hx]; exact Nat.beq_refl c
      rw [if_pos hx,hb,cond_true]
      exact hA.add (h x List.mem_cons_self hx).up
    · have hb : Nat.beq x.1 c = false := by
        cases hh : Nat.beq x.1 c
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) hx
      rw [if_neg hx,hb,cond_false,add_zero]
      exact hA

/-- The computed speeds enclose the real ones. -/
theorem speeds_ok (hP : PanelOK P M D) {g : Seg} (hg : g.near.Nodup) (hg' : ∀ i ∈ g.near, i < D.C)
    (hs : g.src.Nodup) {i₀ : ℕ} (hi₀ : i₀ < D.C) (f₀ : ℕ → ℝ) (dq : ℕ → Q) (jr : ℕ → Bool → ℝ)
    (jq : ℕ × Bool → Q) (hd : ∀ i ∈ g.near, Mem P.S M 56 (f₀ i) (dq i))
    (hj : ∀ x ∈ g.src, x.1 < P.U → Mem P.S M 56 (jr x.1 x.2) (jq x))
    (od : ∀ i < D.C, i ∉ g.near → |f₀ i| *3*2^56 ≤ 1)
    (oj : ∀ c < P.U, ∀ e, (c,e) ∉ g.src → |jr c e| *2^56 ≤ 1) :
    Fam P.U (speeds P (g.near.map fun i => (i,dq i)) (g.src.map fun x => (x.1,jq x)) i₀)
      (fun c q => Mem P.S M 56 (jr c false + jr c true +
        ∑ j ∈ range D.C, f₀ j*(D.q j c-D.q i₀ c)) q) := by
  unfold speeds
  refine (Fam.range P.U).map _ fun c c' hc hcc => ?_
  subst hcc
  have h60 : 60 ≤ P.S.F.k := by have := hP.fits.wide; omega
  simp only [List.foldl_map]
  -- kept part
  have h₁ := jump_fold g.src c' (jr c') jq
    (fun x hx hxc => by have := hj x hx (hxc ▸ hc); rwa [hxc] at this) (zeroQ_ok P.S M (56+60))
  rw [zero_add,pair_sum g.src hs c' (jr c')] at h₁
  have h₂ := fold_add g.near (fun j => f₀ j*(D.q j c'-D.q i₀ c'))
    (fun j => ((dq j).times (((P.diff.getD i₀ []).getD j []).getD c' 0)).pad (dq j).mag)
    (fun j hj' => (hd j hj').coefs (hP.diff i₀ hi₀ j (hg' j hj') c' hc)) h₁
  simp only [←add_pad] at h₂
  have h₃ := Mem.down hP.fits h60 h₂
  refine h₃.weaken ?_
  rw [keep_sum hg hg' (fun j => f₀ j*(D.q j c'-D.q i₀ c'))]
  set kept := (g.near.map fun j => f₀ j*(D.q j c'-D.q i₀ c')).sum
  have h₄ := omitted (C:=D.C) (l:=g.near) (f:=fun j => f₀ j*(D.q j c'-D.q i₀ c')) (c:=1/2^56)
    (by positivity) (fun j hj' hn => by
      rw [le_div_iff₀ (by positivity),abs_mul]
      refine le_trans ?_ (od j hj' hn)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP.size i₀ hi₀ j hj' c' hc)
        (abs_nonneg _)) (by positivity))
  set rest := ∑ j ∈ range D.C, if j ∈ g.near then 0 else f₀ j*(D.q j c'-D.q i₀ c')
  have h₅ : ∀ e, |jr c' e - (if (c',e) ∈ g.src then jr c' e else 0)| * 2^56 ≤ 1 := by
    intro e
    by_cases he : (c',e) ∈ g.src
    · simp [he]
    · rw [if_neg he,sub_zero]
      exact oj c' hc e he
  have h₆ : (jr c' false + jr c' true + (kept+rest))*2^56 -
      ((if (c',false) ∈ g.src then jr c' false else 0) + (if (c',true) ∈ g.src then jr c' true else 0) +
        kept)*2^56 =
      ((jr c' false - (if (c',false) ∈ g.src then jr c' false else 0)) +
        (jr c' true - (if (c',true) ∈ g.src then jr c' true else 0)) + rest)*2^56 := by ring
  rw [h₆,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56)]
  have h₇ := abs_add_three (jr c' false - (if (c',false) ∈ g.src then jr c' false else 0))
    (jr c' true - (if (c',true) ∈ g.src then jr c' true else 0)) rest
  have h₈ : |rest| *2^56 ≤ 14 := by
    have h₉ := mul_le_mul_of_nonneg_right h₄ (by positivity : (0:ℝ) ≤ 2^56)
    have h₀ : (D.C:ℝ) ≤ 14 := by exact_mod_cast hP.small
    refine h₉.trans (le_trans (le_of_eq ?_) h₀)
    field_simp
  have a₁ := h₅ false
  have a₂ := h₅ true
  have := mul_le_mul_of_nonneg_right h₇ (by positivity : (0:ℝ) ≤ 2^56)
  push_cast
  linarith

end W19
