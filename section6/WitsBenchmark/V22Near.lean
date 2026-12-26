/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V22Mom
public import WitsBenchmark.W19Seg_T

@[expose] public section

/-! Sources, denominator, conditional mean and displacement speeds of a block. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h S : Sh} {σ x y : ι → ℝ}

section arith
variable {M : Marks L₀} {A : W} {R Q' : T} {a : ι → ℝ}
theorem Raw.add (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hA : Raw h M σ a A) (hR : In h M σ x R) : Raw h M σ (fun i => a i+x i) (linT h false h.u 0 A R) :=
  (linT_ok hσ false (coef_ok (κ:=1) (by rw [one_mul,u_real hf])) hA hR).congr fun i => by simp [sg]
theorem Raw.sub (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hA : Raw h M σ a A) (hR : In h M σ x R) : Raw h M σ (fun i => a i-x i) (linT h true h.u 0 A R) :=
  (linT_ok hσ true (coef_ok (κ:=1) (by rw [one_mul,u_real hf])) hA hR).congr fun i => by simp [sg]; ring
theorem Raw.nat (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (neg : Bool) (n : ℕ) (hA : Raw h M σ a A) (hR : In h M σ x R) :
    Raw h M σ (fun i => a i+sg neg*(n*x i)) (linT h neg (Nat.mul n h.u) 0 A R) :=
  linT_ok hσ neg (coef_ok (κ:=n) (by rw [←u_real hf]; exact (Nat.cast_mul n h.u).symm)) hA hR
theorem Raw.shr (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (neg : Bool) {m : ℕ} (hm : m ≤ 48) (hA : Raw h M σ a A) (hR : In h M σ x R) :
    Raw h M σ (fun i => a i+sg neg*(1/2^m*x i)) (linT h neg (Nat.shiftRight h.u m) 0 A R) :=
  linT_ok hσ neg (coef_ok (half_coef hf (by rw [hf.s]; exact hm))) hA hR
theorem Raw.one (hf : h.Fits L₀) (hA : Raw h M σ a A) : Raw h M σ (fun i => a i+1) (conT h false h.u 0 A) :=
  (conT_ok hf false (coef_ok (κ:=1) (by rw [one_mul,u_real hf])) hA).congr fun i => by simp [sg]
theorem Raw.mul1 (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hA : Raw h M σ a A) (hR : In h M σ x R) (hQ : In h M σ y Q') : Raw h M σ (fun i => a i+x i*y i) (mulT h false 1 A R Q') :=
  (mulT_ok hf hσ false 1 hA hR hQ).congr fun i => by simp [sg]
theorem Raw.mulm (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hA : Raw h M σ a A) (hR : In h M σ x R) (hQ : In h M σ y Q') : Raw h M σ (fun i => a i-x i*y i) (mulT h true 1 A R Q') :=
  (mulT_ok hf hσ true 1 hA hR hQ).congr fun i => by simp [sg]; ring
theorem Raw.close (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hA : Raw h M σ a A) (hxy : ∀ i, a i = y i) : In h M σ y (close h 0 A) :=
  close_ok hf hσ hA fun i => by rw [hxy i]; simp

theorem mulT_bad1 (neg : Bool) (c : ℕ) (A : W) (R : T) : mulT h neg c A T.bad R = W.bad := by cases A <;> rfl
theorem mulT_bad2 (neg : Bool) (c : ℕ) (A : W) (R : T) : mulT h neg c A R T.bad = W.bad := by cases A <;> cases R <;> rfl
theorem mulT_bad0 (neg : Bool) (c : ℕ) (P R : T) : mulT h neg c W.bad P R = W.bad := rfl
theorem close_bad (e : ℕ) : close h e W.bad = T.bad := rfl
theorem mul_good {P R : T} (hg : good (mul h P R) = true) : good P = true ∧ good R = true := by
  cases P with
  | bad => exact absurd hg (by unfold mul; rw [mulT_bad1,close_bad]; simp [good,Tc])
  | mk X u w z r => cases R with
    | bad => exact absurd hg (by unfold mul; rw [mulT_bad2,close_bad]; simp [good,Tc])
    | mk X' u' w' z' r' => exact ⟨rfl,rfl⟩
theorem good_ne {P : T} (hg : good P = true) : P ≠ T.bad := fun hh => by subst hh; simp [good,Tc] at hg
end arith

variable {P : Panel} {M : Marks P.S.L} {D : Data}
/-- The converted panel. -/
structure PanTOK (h : Sh) (M : Marks P.S.L) (σ : ι → ℝ) (P : Panel) (D : Data) (N : PanT) : Prop where
  cell : ∀ i < D.C, CellTOK h M σ (cellN N i) (D.U i) (D.τ i) (D.ω i) (D.β i)
  bz : ∀ i < D.C, (cellN N i).bz = (cellAt P i).bz
  L : ∀ c < P.U, ∀ e, In h M σ (fun _ => D.L (cutAt P c) e) (knotN N (cutAt P c) e).L
  v : ∀ c < P.U, ∀ e, In h M σ (fun _ => D.v (cutAt P c) e) (knotN N (cutAt P c) e).u

theorem hasT_of {f : Fm} (hf : h.Fits P.S.L) (hnb : h.nb ≠ 0) (hS : P.S.Fits) (hF : FmFits h f P.S) : ∀ (l : List Q) (x : ℕ → ℝ), HasL P.S M 56 x l →
    HasT h M σ (fun m _ => x m) (l.map (ofQ h f P.S)) := by
  intro l
  induction l with
  | nil => intro x _; exact HasT.nil _
  | cons A l ih => intro x hx; exact HasT.cons (ofQ_ok hf hnb hS hF hx.1) (ih _ hx.2)

theorem panT_ok {f : Fm} (hf : h.Fits P.S.L) (hnb : h.nb ≠ 0) (hF : FmFits h f P.S) (hP : PanelOK P M D) : PanTOK h M σ P D (panT h f P) := by
  have conv : ∀ {x : ℝ} {A : Q}, Mem P.S M 56 x A → In h M σ (fun _ => x) (ofQ h f P.S A) := fun hA => ofQ_ok hf hnb hP.fits hF hA
  have hc : ∀ i < D.C, cellN (panT h f P) i = cellT h f P.S (cellAt P i) := by
    intro i hi
    unfold cellN panT cellAt
    rw [getL_eq,mapL_eq,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (by rw [hP.len]; exact hi)]
    rfl
  have hk : ∀ f' e, knotN (panT h f P) f' e = ⟨T.bad,T.bad⟩ ∨ knotN (panT h f P) f' e = knotT h f P.S (knotAt P f' e) := by
    intro f' e
    unfold knotN panT knotAt
    cases e
    · show getL _ (mapL _ P.hi) f' = _ ∨ getL _ (mapL _ P.hi) f' = knotT h f P.S (P.hi.getD f' _)
      rw [getL_eq,mapL_eq,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
      cases P.hi[f']? <;> simp
    · show getL _ (mapL _ P.lo) (f'+1) = _ ∨ getL _ (mapL _ P.lo) (f'+1) = knotT h f P.S (P.lo.getD (f'+1) _)
      rw [getL_eq,mapL_eq,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
      cases P.lo[f'+1]? <;> simp
  constructor
  · intro i hi
    rw [hc i hi]
    have hC := hP.cell i hi
    refine ⟨conv hC.U,conv hC.tau,?_,hC.pos,hC.b,hC.w0⟩
    show HasT h M σ _ (mapL _ _)
    rw [mapL_eq]
    exact hasT_of hf hnb hP.fits hF _ _ hC.mu
  · intro i hi; rw [hc i hi]; rfl
  · intro c hc e
    rcases hk (cutAt P c) e with h₁ | h₁ <;> rw [h₁]
    · trivial
    · exact conv (hP.endL c hc e)
  · intro c hc e
    rcases hk (cutAt P c) e with h₁ | h₁ <;> rw [h₁]
    · trivial
    · exact conv (hP.endv c hc e)

section src
variable {N : PanT} {g : Blk} {y T₀ : ι → ℝ} {Y T2 : T}
theorem diffT_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {A B : T} {a b : ι → ℝ} (hA : In h M σ a A) (hB : In h M σ b B) : In h M σ (fun i => a i-b i) (diffT h A B) :=
  (((raw0 σ).add hf hσ hA).sub hf hσ hB).close hf hσ fun i => by ring
theorem quart_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {A : T} {a : ι → ℝ} (hA : In h M σ a A) : In h M σ (fun i => a i/4) (quart h A) :=
  ((raw0 σ).shr hf hσ false (m:=2) (by norm_num) hA).close hf hσ fun i => by simp only [sg,cond_false]; ring

structure NearOK (h : Sh) (M : Marks P.S.L) (σ : ι → ℝ) (D : Data) (y : ι → ℝ) (i : ℕ) (x : NearT) : Prop where
  ix : x.i = i
  C : CellTOK h M σ x.C (D.U i) (D.τ i) (D.ω i) (D.β i)
  R : In h M σ (fun k => y k-D.U i) x.R
  p0 : In h M σ (fun k => D.P (y k) i 0) x.p0
  p1 : In h M σ (fun k => 4*D.P (y k) i 1) x.p1
  p2 : In h M σ (fun k => 16*D.P (y k) i 2) x.p2

theorem near1_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hN : PanTOK h M σ P D N) (hLM : 1 ≤ g.LM) (hY : In h M σ y Y) {i : ℕ} (hi : i < D.C) :
    NearOK h M σ D y i (near1 h N g Y i) := by
  have hC := hN.cell i hi
  have hR := diffT_ok hf hσ hY hC.U
  have hm := moments_ok hf hσ hLM hC hR
  unfold near1
  cases hh : moments h g (cellN N i) (diffT h Y (cellN N i).U) with
  | mk p0 p1 p2 =>
    rw [hh] at hm
    beta_reduce
    rw [hh]
    exact ⟨rfl,hC,hR,hm.p0,hm.p1,hm.p2⟩

theorem gauss_ok2 (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hgm : g.gm < h.s) {l r t : ι → ℝ} {L R : T}
    (hT : In h M σ (fun k => 2*t k) T2) (hL : In h M σ l L) (hR : In h M σ r R) :
    In h M σ (fun k => Real.exp (-(r k^2/2)+l k-t k)) (gauss h S g T2 L R) := by
  have h₁ := ((((raw0 σ).nat hf hσ false 2 hL).mulm hf hσ hR hR).sub hf hσ hT).close (y:=fun k => 2*l k-r k*r k-2*t k) hf hσ fun k => by simp [sg]
  refine (gexp2_ok hf hS hs hσ hgm (fl:=4611686018427387904) (fh:=4611686018427387904) (F:=1) (by norm_num) le_rfl (by norm_num) (by norm_num) h₁).congr fun k => ?_
  rw [one_mul]; congr 1; ring

theorem gauss_G (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hgm : g.gm < h.s) {i : ℕ} {x : NearT}
    (hT : In h M σ (fun k => 2*T₀ k) T2) (hx : NearOK h M σ D y i x) : In h M σ (fun k => D.G (y k) (T₀ k) i) (gauss h S g T2 x.C.tau x.R) :=
  gauss_ok2 hf hS hs hσ hgm hT hx.C.tau hx.R

theorem tiltW_ex (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) : ∀ (l : List NearT) (ws : List (ℕ × ℕ)) (A : W), (∀ x ∈ l, ∃ i, NearOK h M σ D y i x) →
    (∃ a, Raw h M σ a A) → ∃ a, Raw h M σ a (tiltW h l ws A) := by
  intro l
  induction l with
  | nil => intro ws A _ hA; exact hA
  | cons x l ih =>
    intro ws A hx hA
    refine ih ws.tail _ (fun z hz => hx z (List.mem_cons_of_mem _ hz)) ?_
    obtain ⟨a,ha⟩ := hA
    obtain ⟨i,hi⟩ := hx x List.mem_cons_self
    have co : ∀ c : ℕ, |(c:ℝ)/2^h.s*2^h.s-c| ≤ ((0:ℕ):ℝ) := fun c => coef_ok (div_mul_cancel₀ _ (by positivity))
    show ∃ a, Raw h M σ a (cd (Nat.beq (ws.headD (0,0)).1 0) A _)
    cases hb : Nat.beq (ws.headD (0,0)).1 0
    · exact ⟨_,linT_ok hσ false (co _) (mulT_ok hf hσ true 1 (linT_ok hσ false (co _) ha hi.C.tau) hi.R
        (close_ok hf hσ (linT_ok hσ false (co _) (raw0 σ) hi.R) (e:=0) fun i => le_of_eq (by rw [sub_self]; simp))) hi.p0⟩
    · exact ⟨a,ha⟩
theorem tilt_ex (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (l : List NearT) (hl : ∀ x ∈ l, ∃ i, NearOK h M σ D y i x) :
    ∃ t : ι → ℝ, In h M σ (fun k => 2*t k) (tiltT h g l) := by
  obtain ⟨a,ha⟩ := tiltW_ex hf hσ l g.ws _ hl ⟨_,raw0 σ⟩
  obtain ⟨z,hz⟩ := straight_ok hf (close_ok hf hσ (conT_ok hf true (coef_ok (κ:=2) (c:=Nat.mul 2 h.u) (by rw [←u_real hf]; exact (Nat.cast_mul 2 h.u).symm)) ha) (e:=0) fun i => le_of_eq (by rw [sub_self]; simp))
  exact ⟨fun k => z k/2,hz.congr fun k => by ring⟩

/-! ### Folds over the kept sources -/
theorem denW_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (q : ℕ → NearT × T) : ∀ (l : List ℕ) (A : W) (a : ι → ℝ), (∀ i ∈ l, NearOK h M σ D y i (q i).1 ∧ In h M σ (fun k => D.G (y k) (T₀ k) i) (q i).2) →
    Raw h M σ a A → Raw h M σ (fun k => a k+(l.map fun i => D.G (y k) (T₀ k) i*D.P (y k) i 0).sum) (denW h (l.map q) A) := by
  intro l
  induction l with
  | nil => intro A a _ hA; exact hA.congr fun k => by simp
  | cons i l ih =>
    intro A a hl hA
    have hi := hl i List.mem_cons_self
    refine (ih _ _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (hA.mul1 hf hσ hi.2 hi.1.p0) : Raw h M σ _ (denW h ((i::l).map q) A)).congr fun k => ?_
    rw [List.map_cons,List.sum_cons]; ring
theorem numW_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {Uw : T} (hU : In h M σ (fun _ => D.U g.win) Uw) (q : ℕ → NearT × T) : ∀ (l : List ℕ) (A : W) (a : ι → ℝ),
    (∀ i ∈ l, NearOK h M σ D y i (q i).1 ∧ In h M σ (fun k => D.G (y k) (T₀ k) i) (q i).2) →
    Raw h M σ a A → Raw h M σ (fun k => a k+(l.map fun i => D.G (y k) (T₀ k) i*((D.U g.win-D.U i)*D.P (y k) i 0-D.P (y k) i 1)).sum) (numW h g Uw (l.map q) A) := by
  intro l
  induction l with
  | nil => intro A a _ hA; exact hA.congr fun k => by simp
  | cons i l ih =>
    intro A a hl hA
    have hi := hl i List.mem_cons_self
    have h₁ := (raw0 σ).shr hf hσ true (m:=2) (by norm_num) hi.1.p1
    have h₂ : In h M σ (fun k => (D.U g.win-D.U i)*D.P (y k) i 0-D.P (y k) i 1)
        (close h 0 (cd (Nat.beq (q i).1.i g.win) (linT h true (Nat.shiftRight h.u 2) 0 (raw 0) (q i).1.p1)
          (mulT h false 1 (linT h true (Nat.shiftRight h.u 2) 0 (raw 0) (q i).1.p1) (diffT h Uw (q i).1.C.U) (q i).1.p0))) := by
      cases hb : Nat.beq (q i).1.i g.win
      · exact (h₁.mul1 hf hσ (diffT_ok hf hσ hU hi.1.C.U) hi.1.p0).close hf hσ fun k => by simp only [sg,cond_true]; ring
      · have := Nat.eq_of_beq_eq_true hb
        rw [hi.1.ix] at this
        exact h₁.close hf hσ fun k => by rw [this]; simp only [sg,cond_true]; ring
    refine (ih _ _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (hA.mul1 hf hσ hi.2 h₂) : Raw h M σ _ (numW h g Uw ((i::l).map q) A)).congr fun k => ?_
    rw [List.map_cons,List.sum_cons]; ring

theorem raw_u (hf : h.Fits P.S.L) (σ : ι → ℝ) {x : ι → ℝ} {c : ℕ} (hc : c ≤ 2^8) (hx : ∀ k, |x k| *2^56 ≤ c) : Raw h M σ x (raw h.u) := by
  refine raw_ok σ fun k => ?_
  rw [u_real hf,hf.s]
  have h₁ : (c:ℝ) ≤ 2^8 := by exact_mod_cast hc
  have h₂ := (hx k).trans h₁
  have : |x k| *2^(2*48) = |x k| *2^56*2^40 := by ring
  rw [this]
  linarith

theorem keep (hP : PanelOK P M D) {l : List ℕ} (hl : l.Nodup) (hs : ∀ i ∈ l, i < D.C) (f : ℕ → ι → ℝ) (ho : ∀ k, ∀ i < D.C, i ∉ l → |f i k| *2^56 ≤ 1) :
    ∃ r : ι → ℝ, (∀ k, |r k| *2^56 ≤ ((14:ℕ):ℝ)) ∧ ∀ k, r k+(l.map fun i => f i k).sum = ∑ i ∈ range D.C, f i k := by
  refine ⟨fun k => ∑ i ∈ range D.C, if i ∈ l then 0 else f i k,fun k => ?_,fun k => ?_⟩
  · have h₁ := omitted (C:=D.C) (l:=l) (f:=fun i => f i k) (c:=1/2^56) (by positivity) fun i hi hn => by
      rw [le_div_iff₀ (by positivity)]; exact ho k i hi hn
    calc
      _ ≤ (D.C:ℝ)*(1/2^56)*2^56 := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = (D.C:ℝ) := by field_simp
      _ ≤ _ := by exact_mod_cast hP.small
  · rw [keep_sum hl hs (fun i => f i k)]; ring

/-- `G P`-products over the kept sources give denominator, inverse and conditional mean. -/
theorem den_ok2 (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hP : PanelOK P M D) (hn : g.near.Nodup) (hn' : ∀ i ∈ g.near, i < D.C) (q : ℕ → NearT × T)
    (hq : ∀ i ∈ g.near, NearOK h M σ D y i (q i).1 ∧ In h M σ (fun k => D.G (y k) (T₀ k) i) (q i).2)
    (ho : ∀ k, ∀ i < D.C, i ∉ g.near → |D.G (y k) (T₀ k) i*D.P (y k) i 0| *2^56 ≤ 1) :
    In h M σ (fun k => D.den (y k) (T₀ k)) (close h 0 (denW h (g.near.map q) (raw h.u))) := by
  obtain ⟨r,h₁,h₂⟩ := keep hP hn hn' (fun i k => D.G (y k) (T₀ k) i*D.P (y k) i 0) ho
  exact (denW_ok hf hσ q g.near _ _ hq (raw_u hf σ (by norm_num) h₁)).close hf hσ h₂
theorem num_ok2 (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hP : PanelOK P M D) (hn : g.near.Nodup) (hn' : ∀ i ∈ g.near, i < D.C) (q : ℕ → NearT × T)
    {Uw : T} (hU : In h M σ (fun _ => D.U g.win) Uw)
    (hq : ∀ i ∈ g.near, NearOK h M σ D y i (q i).1 ∧ In h M σ (fun k => D.G (y k) (T₀ k) i) (q i).2)
    (ho : ∀ k, ∀ i < D.C, i ∉ g.near → |D.G (y k) (T₀ k) i*((D.U g.win-D.U i)*D.P (y k) i 0-D.P (y k) i 1)| *2^56 ≤ 1) :
    In h M σ (fun k => D.num (y k) (T₀ k) g.win) (close h 0 (numW h g Uw (g.near.map q) (raw h.u))) := by
  obtain ⟨r,h₁,h₂⟩ := keep hP hn hn' (fun i k => D.G (y k) (T₀ k) i*((D.U g.win-D.U i)*D.P (y k) i 0-D.P (y k) i 1)) ho
  exact (numW_ok hf hσ hU q g.near _ _ hq (raw_u hf σ (by norm_num) h₁)).close hf hσ h₂

/-! ### Columns, ends and speeds -/
variable {H v : ι → ℝ} {Uw hw V : T}
theorem off_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hU : In h M σ (fun _ => D.U g.win) Uw) (hh : In h M σ (fun k => H k-(y k-D.U g.win)) hw)
    {u : ℝ} {A : T} (hA : In h M σ (fun _ => u) A) : In h M σ (fun k => H k-(y k-u)) (off h Uw hw A) :=
  ((((raw0 σ).add hf hσ hh).add hf hσ hA).sub hf hσ hU).close hf hσ fun i => by ring

theorem colE_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {i : ℕ} {x : NearT} {G e : T} (hx : NearOK h M σ D y i x) (hG : In h M σ (fun k => D.G (y k) (T₀ k) i) G)
    (he : In h M σ (fun k => H k-(y k-D.U i)) e) (hV : In h M σ v V) :
    In h M σ (fun k => D.colT (y k) (T₀ k) (H k) i*v k) (colE h V x.R x.p0 x.p1 x.p2 G e) := by
  have h₁ := (((raw0 σ).mul1 hf hσ hx.R hx.p0).shr hf hσ true (m:=2) (by norm_num) hx.p1).close (y:=fun k => (y k-D.U i)*D.P (y k) i 0-D.P (y k) i 1) hf hσ
    fun k => by simp only [sg,cond_true]; ring
  have h₂ := ((((((raw0 σ).add hf hσ hx.p0).mul1 hf hσ he h₁).mul1 hf hσ (quart_ok hf hσ hx.R) hx.p1).shr hf hσ true (m:=4) (by norm_num) hx.p2)).close
    (y:=fun k => D.P (y k) i 0+(H k-(y k-D.U i))*((y k-D.U i)*D.P (y k) i 0-D.P (y k) i 1)+((y k-D.U i)*D.P (y k) i 1-D.P (y k) i 2)) hf hσ
    fun k => by simp only [sg,cond_true]; ring
  exact (mul_ok hf hσ (mul_ok hf hσ hG h₂) hV).congr fun k => rfl

/-- `±0.2` times the packed end term. -/
theorem jump1_ok (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hgm : g.gm < h.s) (hN : PanTOK h M σ P D N)
    (hT : In h M σ (fun k => 2*T₀ k) T2) (hY : In h M σ y Y) (hU : In h M σ (fun _ => D.U g.win) Uw) (hh : In h M σ (fun k => H k-(y k-D.U g.win)) hw) (hV : In h M σ v V)
    {c : ℕ} (hc : c < P.U) (e : Bool) :
    In h M σ (fun k => 5*(D.sideT (y k) (T₀ k) (H k) (cutAt P c) e*v k)) (jump1 h S g Y T2 Uw hw V (knotN N (cutAt P c) e)) := by
  have hu := hN.v c hc e
  refine (cutT_ok hf hσ (mul_ok hf hσ (mul_ok hf hσ (gauss_ok2 hf hS hs hσ hgm hT (hN.L c hc e) (diffT_ok hf hσ hY hu)) (off_ok hf hσ hU hh hu)) hV)).congr fun k => ?_
  unfold Data.sideT; ring

theorem spD_ok (hσ : ∀ i, |σ i| ≤ 1) (hf : h.Fits P.S.L) (hP : PanelOK P M D) {i₀ c : ℕ} (hi₀ : i₀ < D.C) (hc : c < P.U) (f₀ : ℕ → ι → ℝ) (q : ℕ → T) :
    ∀ (l : List ℕ) (A : W) (a : ι → ℝ), (∀ i ∈ l, i < D.C ∧ In h M σ (f₀ i) (q i)) → Raw h M σ a A →
      Raw h M σ (fun k => a k+(l.map fun i => f₀ i k*(D.q i c-D.q i₀ c)).sum) (spD h c (P.diff.getD i₀ []) (l.map fun i => (i,q i)) A) := by
  intro l
  induction l with
  | nil => intro A a _ hA; exact hA.congr fun k => by simp
  | cons i l ih =>
    intro A a hl hA
    obtain ⟨hi,hq⟩ := hl i List.mem_cons_self
    have hd := hP.diff i₀ hi₀ i hi c hc
    have key : ∀ (d : ℝ) (m : ℕ), |d*2^60-m| ≤ 1 → |d*2^h.s-((Nat.shiftRight m (Nat.sub 60 h.s):ℕ):ℝ)| ≤ ((2:ℕ):ℝ) := by
      intro d m hm
      have h₁ := shift_nat m (60-h.s)
      have h₂ := Nat.div_mul_le_self m (2^(60-h.s))
      have h₃ : ((Nat.shiftRight m (Nat.sub 60 h.s):ℕ):ℝ)*2^(60-h.s) ≤ m := by
        show (((m >>> (60-h.s)):ℕ):ℝ)*_ ≤ _
        rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast h₂
      have hp : (0:ℝ) < 2^(60-h.s) := by positivity
      rw [hf.s] at h₁ h₃ ⊢
      norm_num at h₁ h₃ hm ⊢
      rw [abs_le] at hm ⊢
      constructor <;> [linarith; linarith]
    have h₁ : Raw h M σ (fun k => a k+f₀ i k*(D.q i c-D.q i₀ c)) (Int.rec (motive := fun _ => W)
        (fun k => linT h false (Nat.shiftRight k (Nat.sub 60 h.s)) 2 A (q i)) (fun k => linT h true (Nat.shiftRight (Nat.succ k) (Nat.sub 60 h.s)) 2 A (q i))
        (getL 0 (getL [] (P.diff.getD i₀ []) i) c)) := by
      rw [getL_eq,getL_eq]
      cases hk : ((P.diff.getD i₀ []).getD i []).getD c 0 with
      | ofNat m =>
        rw [hk] at hd
        exact (linT_ok hσ false (key _ m (by simpa using hd)) hA hq).congr fun k => by simp [sg]; ring
      | negSucc m =>
        rw [hk] at hd
        refine (linT_ok hσ true (key (-(D.q i c-D.q i₀ c)) (m+1) ?_) hA hq).congr fun k => by simp only [sg,cond_true]; ring
        rw [Int.cast_negSucc] at hd
        rw [←abs_neg]; refine le_trans (le_of_eq ?_) hd
        congr 1; push_cast; ring
    refine (ih _ _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h₁ : Raw h M σ _ (spD h c (P.diff.getD i₀ []) ((i::l).map fun i => (i,q i)) A)).congr fun k => ?_
    rw [List.map_cons,List.sum_cons]; ring

theorem spJ_ok (hσ : ∀ i, |σ i| ≤ 1) (hf : h.Fits P.S.L) {c : ℕ} (jr : Bool → ι → ℝ) (q : ℕ × Bool → T) :
    ∀ (l : List (ℕ × Bool)) (A : W) (a : ι → ℝ), (∀ x ∈ l, x.1 = c → In h M σ (fun k => 5*(sg x.2*jr x.2 k)) (q x)) → Raw h M σ a A →
      Raw h M σ (fun k => a k+(l.map fun x => if x.1 = c then jr x.2 k else 0).sum) (spJ h c (l.map fun x => (x,q x)) A) := by
  intro l
  induction l with
  | nil => intro A a _ hA; exact hA.congr fun k => by simp
  | cons x l ih =>
    intro A a hl hA
    have h₁ : Raw h M σ (fun k => a k+if x.1 = c then jr x.2 k else 0) (cd (Nat.beq x.1 c) (linT h x.2 (Nat.shiftRight 922337203685477581 (Nat.sub 62 h.s)) 2 A (q x)) A) := by
      cases hb : Nat.beq x.1 c
      · have : x.1 ≠ c := fun hh => by rw [hh] at hb; simp at hb
        exact hA.congr fun k => by rw [if_neg this,add_zero]
      · have hx := Nat.eq_of_beq_eq_true hb
        refine (linT_ok hσ x.2 (κ:=1/5) ?_ hA (hl x List.mem_cons_self hx)).congr fun k => ?_
        · rw [hf.s]
          have : Nat.shiftRight 922337203685477581 (Nat.sub 62 48) = 56294995342131 := by decide +kernel
          rw [this,abs_le]; constructor <;> norm_num
        · rw [if_pos hx]
          have : sg x.2*sg x.2 = 1 := by cases x.2 <;> simp [sg]
          linear_combination (jr x.2 k)*this
    refine (ih _ _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h₁ : Raw h M σ _ (spJ h c ((x::l).map fun x => (x,q x)) A)).congr fun k => ?_
    rw [List.map_cons,List.sum_cons]; ring

theorem speeds_ok2 (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hP : PanelOK P M D) (hn : g.near.Nodup) (hn' : ∀ i ∈ g.near, i < D.C) (hsr : g.src.Nodup)
    {i₀ : ℕ} (hi₀ : i₀ < D.C) (f₀ : ℕ → ι → ℝ) (jr : ℕ → Bool → ι → ℝ) (dq : ℕ → T) (jq : ℕ × Bool → T)
    (hd : ∀ i ∈ g.near, In h M σ (f₀ i) (dq i)) (hj : ∀ x ∈ g.src, x.1 < P.U → In h M σ (fun k => 5*(sg x.2*jr x.1 x.2 k)) (jq x))
    (od : ∀ k, ∀ i < D.C, i ∉ g.near → |f₀ i k| *3*2^56 ≤ 1) (oj : ∀ k, ∀ c < P.U, ∀ e, (c,e) ∉ g.src → |jr c e k| *2^56 ≤ 1) :
    Fam P.U (speeds h P (g.near.map fun i => (i,dq i)) (g.src.map fun x => (x,jq x)) i₀)
      (fun c q => In h M σ (fun k => jr c false k+jr c true k+∑ j ∈ range D.C, f₀ j k*(D.q j c-D.q i₀ c)) q) := by
  unfold speeds
  rw [mapL_eq]
  refine (Fam.range P.U).map _ fun c c' hc hcc => ?_
  subst hcc
  obtain ⟨r,h₁,h₂⟩ := keep hP hn hn' (fun i k => f₀ i k*(D.q i c'-D.q i₀ c')) fun k i hi hni => by
    rw [abs_mul]
    refine le_trans ?_ (od k i hi hni)
    have := mul_le_mul_of_nonneg_left (hP.size i₀ hi₀ i hi c' hc) (abs_nonneg (f₀ i k))
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set oe : Bool → ι → ℝ := fun e k => if (c',e) ∈ g.src then 0 else jr c' e k with hoe
  have h₃ : ∀ k e, |oe e k| *2^56 ≤ 1 := fun k e => by
    simp only [hoe]
    split_ifs with hh
    · simp
    · exact oj k c' hc e hh
  have h₄ : Raw h M σ (fun k => r k+(oe false k+oe true k)) (raw (Nat.shiftLeft 16 h.s)) := by
    refine raw_ok σ fun k => ?_
    have e : ((Nat.shiftLeft 16 h.s:ℕ):ℝ) = 16*2^48 := by
      show ((16 <<< h.s:ℕ):ℝ) = _
      rw [hf.s,Nat.shiftLeft_eq]; norm_num
    rw [e,hf.s]
    have a₁ := h₃ k false
    have a₂ := h₃ k true
    have a₃ := h₁ k
    have a₄ := (abs_add_le (r k) (oe false k+oe true k)).trans (add_le_add le_rfl (abs_add_le _ _))
    have a₅ : |r k+(oe false k+oe true k)| *2^56 ≤ 16 := by
      have := mul_le_mul_of_nonneg_right a₄ (by positivity : (0:ℝ) ≤ 2^56)
      push_cast at a₃
      linarith
    have : |r k+(oe false k+oe true k)| *2^(2*48) = |r k+(oe false k+oe true k)| *2^56*2^40 := by ring
    beta_reduce
    rw [this]
    nlinarith
  have h₅ := spD_ok hσ hf hP hi₀ hc f₀ dq g.near _ _ (fun i hi => ⟨hn' i hi,hd i hi⟩) h₄
  have h₆ := spJ_ok hσ hf (c:=c') (jr c') jq g.src _ _ (fun x hx hxc => (hj x hx (hxc ▸ hc)).congr fun k => by rw [hxc]) h₅
  rw [getL_eq]
  refine h₆.close hf hσ fun k => ?_
  rw [pair_sum g.src hsr c' (fun e => jr c' e k),←h₂ k]
  simp only [hoe]
  split_ifs <;> ring
end src
end W22
