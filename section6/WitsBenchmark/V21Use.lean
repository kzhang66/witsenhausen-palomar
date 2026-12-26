/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V21Seg
public import WitsBenchmark.E19SiteTest

@[expose] public section

/-! **From the tests of the segments to the whole mesh.** The theorems of the first release about the accumulated totals
(`siteVal_ok`, `priceVal_ok`, `gradVal_ok`, `site_real`, `cut_okT`), with `SegsFar` in place of `SegsFar`: the rows enter
only through the bounds of what is left out (`FarRow`), the pack of a single row does not occur. The proofs are those of
`FinSite`, `FinEnds`, `E19SiteTest`, `E19SiteCut`, unchanged. -/
namespace W21
open W19 W19.Cube Finset
set_option autoImplicit false

def SegsFar (P : Panel) (M : Marks P.S.L) (D : Data) (Y J : ℤ → ℝ) : List Seg → List Total → Prop
  | [],[] => True
  | g::l,A::T => (TotalOK P M D Y J g 56 56 g.n A ∧ ∀ k < g.n, FarRow P D g.site g.obs (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ)))) ∧
      SegsFar P M D Y J l T
  | [],_::_ => False
  | _::_,[] => False
/-- All segments of a window by packed blocks. -/
def SegsGood (P : Panel) : List Seg → List Total → Prop
  | [],[] => True
  | g::l,A::T => SegGood P g A ∧ SegsGood P l T
  | [],_::_ => False
  | _::_,[] => False
theorem SegsGood.ok {P : Panel} {M : Marks P.S.L} {D : Data} {e₀ : ℝ} {δ : ℕ → ℝ} (hP : PanelOK P M D) (hH : 0 < P.H)
    (h₀ : Mem P.S M 56 e₀ P.base) (hδ : HasS P.S M δ P.steps) :
    ∀ {l : List Seg} {T : List Total}, SegsGood P l T → SegsFar P M D (shiftY P e₀ δ) (shiftJ P δ) l T
  | [],[],_ => trivial
  | _::_,_::_,h => ⟨h.1 M D e₀ δ hP hH h₀ hδ,SegsGood.ok hP hH h₀ hδ h.2⟩
  | [],_::_,h => absurd h id
  | _::_,[],h => absurd h id

variable {P : Panel} {M : Marks P.S.L} {D : Data} {Y J : ℤ → ℝ}
theorem siteAcc_ok (hP : PanelOK P M D) {i c : ℕ} (hi : i < D.C) (hc : c < P.U) {β : ℝ}
    (hβ : |β| *2^56 ≤ (cellAt P i).bz) : ∀ (l : List Seg) (T : List Total), SegsFar P M D Y J l T →
    ∃ x : ℕ → ℝ, ∃ err far : ℝ, HasL P.S M 56 x (siteAcc P.MT i c l T).1 ∧
      (siteAcc P.MT i c l T).1.length = P.MT+1 ∧
      |err| *2^56 ≤ (siteAcc P.MT i c l T).2.1 ∧ |far| *2^56 ≤ (siteAcc P.MT i c l T).2.2 ∧
      (l.map fun g => ∑ k ∈ range g.n, siteTerm P D Y J i c β (g.j0+(k:ℤ))).sum =
        Real.exp (-(β^2/2))*(∑ m ∈ range (P.MT+1), x m*(4*β)^m+err)+far
  | [],[],_ => by
    obtain ⟨h₁,h₂⟩ := zeros_ok (S:=P.S) (M:=M) (e:=56) (P.MT+1)
    exact ⟨fun _ => 0,0,0,h₁,h₂,by simp [siteAcc],by simp [siteAcc],by simp⟩
  | g::l,A::T,hS => by
    obtain ⟨⟨hT,hR⟩,hS'⟩ := hS
    obtain ⟨x',err',far',h₁,h₂,h₃,h₄,h₅⟩ := siteAcc_ok hP hi hc hβ l T hS'
    have hp : (0:ℝ) < 2^56 := by positivity
    cases hcon : g.site.contains i
    · -- the cell is not observed in this segment: every row is below one unit
      have e : siteAcc P.MT i c (g::l) (A::T) = ((siteAcc P.MT i c l T).1,(siteAcc P.MT i c l T).2.1,
          g.n+(siteAcc P.MT i c l T).2.2) := by simp only [siteAcc,hcon,cond_false]
      have hni : i ∉ g.site := fun h => by
        rw [List.contains_iff_mem.mpr h] at hcon
        exact Bool.false_ne_true hcon.symm
      have hfar : ∀ k < g.n, |siteTerm P D Y J i c β (g.j0+(k:ℤ))| *2^56 ≤ 1 := fun k hk =>
        (hR k hk).1 i hi hni β hβ c hc
      have h₆ : |∑ k ∈ range g.n, siteTerm P D Y J i c β (g.j0+(k:ℤ))| *2^56 ≤ g.n := by
        calc _ ≤ (∑ k ∈ range g.n, |siteTerm P D Y J i c β (g.j0+(k:ℤ))|)*2^56 :=
              mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le
          _ = ∑ k ∈ range g.n, |siteTerm P D Y J i c β (g.j0+(k:ℤ))| *2^56 := sum_mul _ _ _
          _ ≤ ∑ k ∈ range g.n, (1:ℝ) := sum_le_sum fun k hk => hfar k (mem_range.mp hk)
          _ = g.n := by simp
      refine ⟨x',err',(∑ k ∈ range g.n, siteTerm P D Y J i c β (g.j0+(k:ℤ)))+far',?_,?_,?_,?_,?_⟩
      · rw [e]; exact h₁
      · rw [e]; exact h₂
      · rw [e]; exact h₃
      · rw [e]
        have h₇ := mul_le_mul_of_nonneg_right
          (abs_add_le (∑ k ∈ range g.n, siteTerm P D Y J i c β (g.j0+(k:ℤ))) far') hp.le
        push_cast
        linarith
      · rw [List.map_cons,List.sum_cons,h₅]
        ring
    · -- the cell is observed: the totals of the segment
      have e : siteAcc P.MT i c (g::l) (A::T) = (List.zipWith Q.add (siteEntry A g i c).1
          (siteAcc P.MT i c l T).1,(siteEntry A g i c).2+(siteAcc P.MT i c l T).2.1,
          (siteAcc P.MT i c l T).2.2) := by simp only [siteAcc,hcon,cond_true]
      have hmem : i ∈ g.site := List.contains_iff_mem.mp hcon
      have ha := List.idxOf_lt_length_of_mem hmem
      have hga := idxOf_get hmem
      have hs₂ := ((hT.site.getD ha []) i hga).getD hc []
      obtain ⟨hx,hlen⟩ := Fam.hasL hs₂
      have hr₂ := ((hT.rem.getD ha []) i hga).getD hc 0 |β| β (abs_nonneg β) hβ le_rfl
      have he₁ : |∑ k ∈ range g.n, (siteV D (Y (g.j0+(k:ℤ))) i β -
          ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m)*sP P D Y J (g.j0+(k:ℤ)) c i| *2^56 ≤
          ((siteEntry A g i c).2:ℝ) := by
        refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le)
          (le_trans (le_of_eq ?_) hr₂)
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [abs_mul]
        rfl
      refine ⟨fun m => (∑ k ∈ range g.n, sC D Y (g.j0+(k:ℤ)) i m*sP P D Y J (g.j0+(k:ℤ)) c i)+x' m,
        (∑ k ∈ range g.n, (siteV D (Y (g.j0+(k:ℤ))) i β -
          ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m)*sP P D Y J (g.j0+(k:ℤ)) c i)+err',
        far',?_,?_,?_,?_,?_⟩
      · rw [e]; exact hx.zip h₁
      · rw [e]; exact HasL.length_zip hlen h₂
      · rw [e]
        have h₇ := mul_le_mul_of_nonneg_right (abs_add_le (∑ k ∈ range g.n, (siteV D (Y (g.j0+(k:ℤ))) i β -
          ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m)*sP P D Y J (g.j0+(k:ℤ)) c i) err') hp.le
        push_cast
        linarith
      · rw [e]; exact h₄
      · rw [List.map_cons,List.sum_cons,h₅]
        have key : ∀ k : ℕ, siteV D (Y (g.j0+(k:ℤ))) i β*sP P D Y J (g.j0+(k:ℤ)) c i =
            (∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*sP P D Y J (g.j0+(k:ℤ)) c i*(4*β)^m) +
            (siteV D (Y (g.j0+(k:ℤ))) i β - ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m)*
              sP P D Y J (g.j0+(k:ℤ)) c i := by
          intro k
          rw [sub_mul,sum_mul]
          have hs : ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*sP P D Y J (g.j0+(k:ℤ)) c i*(4*β)^m =
              ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m*sP P D Y J (g.j0+(k:ℤ)) c i :=
            sum_congr rfl fun m _ => by ring
          rw [hs]
          ring
        have hk : ∑ k ∈ range g.n, siteTerm P D Y J i c β (g.j0+(k:ℤ)) =
            Real.exp (-(β^2/2))*(∑ m ∈ range (P.MT+1),
              (∑ k ∈ range g.n, sC D Y (g.j0+(k:ℤ)) i m*sP P D Y J (g.j0+(k:ℤ)) c i)*(4*β)^m +
              ∑ k ∈ range g.n, (siteV D (Y (g.j0+(k:ℤ))) i β -
                ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m)*sP P D Y J (g.j0+(k:ℤ)) c i) := by
          unfold siteTerm
          simp only [mul_assoc (Real.exp (-(β^2/2)))]
          rw [←mul_sum]
          congr 1
          rw [sum_congr rfl fun k _ => key k,sum_add_distrib,sum_comm]
          congr 1
          refine sum_congr rfl fun m _ => ?_
          rw [sum_mul]
        rw [hk]
        have hs : ∑ m ∈ range (P.MT+1), ((∑ k ∈ range g.n, sC D Y (g.j0+(k:ℤ)) i m*
            sP P D Y J (g.j0+(k:ℤ)) c i)+x' m)*(4*β)^m =
            ∑ m ∈ range (P.MT+1), (∑ k ∈ range g.n, sC D Y (g.j0+(k:ℤ)) i m*
              sP P D Y J (g.j0+(k:ℤ)) c i)*(4*β)^m + ∑ m ∈ range (P.MT+1), x' m*(4*β)^m := by
          rw [←sum_add_distrib]
          exact sum_congr rfl fun m _ => by ring
        rw [hs]
        ring
  | [],_::_,hS => absurd hS id
  | _::_,[],hS => absurd hS id

theorem siteVal_ok (hP : PanelOK P M D) {l : List Seg} {T : List Total} (hS : SegsFar P M D Y J l T)
    (H : ℕ) (hch : chainOK (-(57*H)) l (57*H+1) = true) {i c : ℕ} (hi : i < D.C) (hc : c < P.U)
    {β : ℝ} {B : Q} (hB : Mem P.S M 56 β B) (hβ : |β| *2^56 ≤ (cellAt P i).bz) :
    Mem P.S M 56 (∑ j ∈ Finset.Icc (-(57*H):ℤ) (57*H), siteTerm P D Y J i c β j)
      (siteVal P.S B (siteAcc P.MT i c l T)) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  rw [mesh_segs H _ l hch]
  obtain ⟨x,err,far,h₁,h₂,h₃,h₄,h₅⟩ := siteAcc_ok hP hi hc hβ l T hS
  rw [h₅]
  have h4 : Mem P.S M 56 (4*β) (B.times 4) := by
    have := hB.times 4
    push_cast at this
    exact this
  have hh := horner_ok hP.fits hP.s56 h4 _ h₁
  rw [h₂] at hh
  have ho := hh.weaken (y:=∑ m ∈ range (P.MT+1), x m*(4*β)^m+err)
    (n:=(siteAcc P.MT i c l T).2.1) (by
      rw [show (∑ m ∈ range (P.MT+1), x m*(4*β)^m+err)*2^56 -
        (∑ m ∈ range (P.MT+1), x m*(4*β)^m)*2^56 = err*2^56 by ring,abs_mul,abs_of_pos hp]
      exact h₃)
  have hE := (hB.sq hP.fits hP.s56).gexp hP.fits hP.s56
  have hm := ho.times' hP.fits hP.s56 hE
  refine hm.weaken ?_
  rw [show (Real.exp (-(β^2/2))*(∑ m ∈ range (P.MT+1), x m*(4*β)^m+err)+far)*2^56 -
    ((∑ m ∈ range (P.MT+1), x m*(4*β)^m+err)*Real.exp (-(β^2/2)))*2^56 = far*2^56 by ring,
    abs_mul,abs_of_pos hp]
  exact h₄

theorem priceAcc_ok (hP : PanelOK P M D) {c₀ c : ℕ} (hc₀ : c₀ < P.U) (hc : c < P.U) (e : Bool) :
    ∀ (l : List Seg) (T : List Total), SegsFar P M D Y J l T →
    ∃ x far : ℝ, Mem P.S M 56 x (priceAcc (cutAt P c₀) e c l T).1 ∧
      |far| * 2^56 ≤ (priceAcc (cutAt P c₀) e c l T).2 ∧
      (l.map fun g => ∑ k ∈ range g.n, priceTerm P D Y J (cutAt P c₀) e c (g.j0+(k:ℤ))).sum = x+far
  | [],[],_ => ⟨0,0,by simpa [priceAcc] using zeroQ_ok P.S M 56,by simp [priceAcc],by simp⟩
  | g::l,A::T,hS => by
    obtain ⟨⟨hT,hR⟩,hS'⟩ := hS
    obtain ⟨x',far',h₁,h₂,h₃⟩ := priceAcc_ok hP hc₀ hc e l T hS'
    cases hcon : g.obs.contains (cutAt P c₀,e)
    · have ee : priceAcc (cutAt P c₀) e c (g::l) (A::T) = ((priceAcc (cutAt P c₀) e c l T).1,
          g.n+(priceAcc (cutAt P c₀) e c l T).2) := by simp only [priceAcc,hcon,cond_false]
      have hfar : ∀ k < g.n, |priceTerm P D Y J (cutAt P c₀) e c (g.j0+(k:ℤ))| * 2^56 ≤ 1 :=
        fun k hk => (hR k hk).2.1 c₀ hc₀ e (not_mem_of hcon) c hc
      refine ⟨x',(∑ k ∈ range g.n, priceTerm P D Y J (cutAt P c₀) e c (g.j0+(k:ℤ)))+far',?_,?_,?_⟩
      · rw [ee]; exact h₁
      · rw [ee]; exact far_add (sum_unit hfar) h₂
      · rw [List.map_cons,List.sum_cons,h₃]; ring
    · have ee : priceAcc (cutAt P c₀) e c (g::l) (A::T) =
          (((endEntry A g (cutAt P c₀) e).1.getD c zeroQ).add (priceAcc (cutAt P c₀) e c l T).1,
          (priceAcc (cutAt P c₀) e c l T).2) := by simp only [priceAcc,hcon,cond_true]
      have hmem : (cutAt P c₀,e) ∈ g.obs := List.contains_iff_mem.mp hcon
      have ha := List.idxOf_lt_length_of_mem hmem
      have hga := idxOf_get' hmem
      have h₄ := (((hT.ends.getD ha ([],zeroQ)) _ hga).1).getD hc zeroQ
      refine ⟨(∑ k ∈ range g.n, priceTerm P D Y J (cutAt P c₀) e c (g.j0+(k:ℤ)))+x',far',?_,?_,?_⟩
      · rw [ee]; exact h₄.add h₁
      · rw [ee]; exact h₂
      · rw [List.map_cons,List.sum_cons,h₃]
        ring
  | [],_::_,hS => absurd hS id
  | _::_,[],hS => absurd hS id

theorem gradAcc_ok {c₀ : ℕ} (hc₀ : c₀ < P.U) (e : Bool) :
    ∀ (l : List Seg) (T : List Total), SegsFar P M D Y J l T →
    ∃ x far : ℝ, Mem P.S M 56 x (gradAcc (cutAt P c₀) e l T).1 ∧
      |far| * 2^56 ≤ (gradAcc (cutAt P c₀) e l T).2 ∧
      (l.map fun g => ∑ k ∈ range g.n, gradV D (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ))) (cutAt P c₀) e).sum =
        x+far
  | [],[],_ => ⟨0,0,by simpa [gradAcc] using zeroQ_ok P.S M 56,by simp [gradAcc],by simp⟩
  | g::l,A::T,hS => by
    obtain ⟨⟨hT,hR⟩,hS'⟩ := hS
    obtain ⟨x',far',h₁,h₂,h₃⟩ := gradAcc_ok hc₀ e l T hS'
    cases hcon : g.obs.contains (cutAt P c₀,e)
    · have ee : gradAcc (cutAt P c₀) e (g::l) (A::T) = ((gradAcc (cutAt P c₀) e l T).1,
          64*g.n+(gradAcc (cutAt P c₀) e l T).2) := by simp only [gradAcc,hcon,cond_false]
      have hfar : ∀ k < g.n, |gradV D (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ))) (cutAt P c₀) e| * 2^56 ≤
          ((64:ℕ):ℝ) := fun k hk => by
        have := (hR k hk).2.2 c₀ hc₀ e (not_mem_of hcon)
        push_cast
        exact this
      refine ⟨x',(∑ k ∈ range g.n, gradV D (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ))) (cutAt P c₀) e)+far',
        ?_,?_,?_⟩
      · rw [ee]; exact h₁
      · rw [ee]; exact far_add (sum_units hfar) h₂
      · rw [List.map_cons,List.sum_cons,h₃]; ring
    · have ee : gradAcc (cutAt P c₀) e (g::l) (A::T) =
          ((endEntry A g (cutAt P c₀) e).2.add (gradAcc (cutAt P c₀) e l T).1,
          (gradAcc (cutAt P c₀) e l T).2) := by simp only [gradAcc,hcon,cond_true]
      have hmem : (cutAt P c₀,e) ∈ g.obs := List.contains_iff_mem.mp hcon
      have ha := List.idxOf_lt_length_of_mem hmem
      have hga := idxOf_get' hmem
      have h₄ := ((hT.ends.getD ha ([],zeroQ)) _ hga).2
      refine ⟨(∑ k ∈ range g.n, gradV D (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ))) (cutAt P c₀) e)+x',far',
        ?_,?_,?_⟩
      · rw [ee]; exact h₄.add h₁
      · rw [ee]; exact h₂
      · rw [List.map_cons,List.sum_cons,h₃]
        ring
  | [],_::_,hS => absurd hS id
  | _::_,[],hS => absurd hS id

theorem priceVal_ok (hP : PanelOK P M D) {l : List Seg} {T : List Total} (hS : SegsFar P M D Y J l T)
    (H : ℕ) (hch : chainOK (-(57*H)) l (57*H+1) = true) {c₀ c : ℕ} (hc₀ : c₀ < P.U) (hc : c < P.U)
    (e : Bool) : Mem P.S M 56 (∑ j ∈ Finset.Icc (-(57*H):ℤ) (57*H), priceTerm P D Y J (cutAt P c₀) e c j)
      ((priceAcc (cutAt P c₀) e c l T).1.pad (priceAcc (cutAt P c₀) e c l T).2) := by
  rw [mesh_segs H _ l hch]
  obtain ⟨x,far,h₁,h₂,h₃⟩ := priceAcc_ok hP hc₀ hc e l T hS
  rw [h₃]
  exact h₁.far h₂

theorem gradVal_ok {l : List Seg} {T : List Total} (hS : SegsFar P M D Y J l T)
    (H : ℕ) (hch : chainOK (-(57*H)) l (57*H+1) = true) {c₀ : ℕ} (hc₀ : c₀ < P.U) (e : Bool) :
    Mem P.S M 56 (∑ j ∈ Finset.Icc (-(57*H):ℤ) (57*H), gradV D (Y j) (J j) (cutAt P c₀) e)
      ((gradAcc (cutAt P c₀) e l T).1.pad (gradAcc (cutAt P c₀) e l T).2) := by
  rw [mesh_segs H (fun j => gradV D (Y j) (J j) (cutAt P c₀) e) l hch]
  obtain ⟨x,far,h₁,h₂,h₃⟩ := gradAcc_ok hc₀ e l T hS
  rw [h₃]
  exact h₁.far h₂

theorem site_real (hP : PanelOK P M D) {segs : List Seg} {Ts : List Total} (hS : SegsFar P M D Y J segs Ts)
    (hch : chainOK (-(57*P.H)) segs (57*P.H+1) = true) (hH : 0 < P.H) {n i c : ℕ} (hi : i < D.C)
    (hc : c < P.U) (hn : c < n) {β : ℝ} {B : Q} (hB : Mem P.S M 56 β B)
    (hβ : |β| * 2^56 ≤ (cellAt P i).bz) {LI : ℕ → ℤ} {lam : ℕ → ℕ} (hl : 0 < lam c)
    {acc : ℕ → List Q × ℕ × ℕ} (ha : siteAcc P.MT i c segs Ts = acc c) {z : Rec.Site}
    (h : siteTest P n LI lam acc B z = true) :
    |(0.04*((LI c:ℝ)/Dk)-Real.exp (-(β^2/2))*(∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H),
        siteV D (Y j) i β*D.speed (Y j) (J j) (cutAt P c) c i)/P.H)/((lam c:ℝ)/Dk)-
          (Rec.atD z.u c:ℝ)/2^36|+6e-7 ≤ (Rec.atD z.ρ c:ℝ)/2^36 := by
  unfold siteTest at h
  rw [Q.force_eq,Q.force_eq,List.all_eq_true] at h
  have hb := h c (List.mem_range.mpr hn)
  rw [colOK_eq,←ha] at hb
  have hV := (siteVal_ok hP hS P.H hch hi hc hB hβ).dev
  have e : Real.exp (-(β^2/2))*(∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H),
      siteV D (Y j) i β*D.speed (Y j) (J j) (cutAt P c) c i) =
      ∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H), siteTerm P D Y J i c β j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold siteTerm sP
    ring
  rw [e]
  exact bulk_entry Dk_pos' hV hH hl hb

theorem cut_okT (hP : PanelOK P M D) {l : List Seg} {T : List Total} (hS : SegsFar P M D Y J l T)
    (hch : chainOK (-(57*P.H)) l (57*P.H+1) = true) (hH : 0 < P.H) {i j : ℕ} {x : ℝ} {X : Q}
    (hX : Mem P.S M 56 x X) {L₀ L₁ : ℤ} {lam wlo whi : ℕ} {RL : ℤ} {d₀ d₁ w : ℝ}
    (hd₀ : |d₀| ≤ 0.06) (hd₁ : |d₁| ≤ 0.06) (hw₁ : (wlo:ℝ)/2^36 ≤ w) (hw₂ : w ≤ (whi:ℝ)/2^36)
    (hc : cutCellOKT P l T i j X L₀ L₁ lam wlo whi RL = true) :
    let f := cutAt P i
    let h := hitN P i j
    let G := cutP P D Y J f false j x ((L₀:ℝ)/Dk) h-cutP P D Y J f true j x ((L₁:ℝ)/Dk) h+
      h*(cutS P D Y J f false x*d₀-cutS P D Y J f true x*d₁)
    if i = j then (RL:ℝ)/2^36 ≤ w*(G/((lam:ℝ)/Dk)) -
        |w| *(2*6e-7+|(h:ℝ)/((lam:ℝ)/Dk)| *(6e-7*|d₀|+6e-7*|d₁|))
      else |w*(G/((lam:ℝ)/Dk))| +
        |w| *(2*6e-7+|(h:ℝ)/((lam:ℝ)/Dk)| *(6e-7*|d₀|+6e-7*|d₁|)) ≤ (RL:ℝ)/2^36 := by
  intro f h G
  unfold cutCellOKT at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hc₁,hc₂⟩ := hc
  obtain ⟨hi,hj,hl⟩ := of_decide_eq_true hc₁
  have hS' := hP.fits
  have hR : ∀ s, Mem P.S M 56 (0.04*(D.v f s+x)) (riseQ P f s X) := fun s => by
    have := ((hP.endv i hi s).add hX).near56 hS' k004_ok
    rw [mul_comm] at this
    exact this
  have hp : ∀ s (L : ℤ), Mem P.S M 56 (cutP P D Y J f s j x ((L:ℝ)/Dk) h) (cpQ P l T f s j X L h) :=
    fun s L => ((hR s).near56 hS' (kA_ok L h)).sub
      ((priceVal_ok hP hS P.H hch hi hj s).near56 hS' (kInv_ok hH))
  have hs : ∀ s, Mem P.S M 56 (cutS P D Y J f s x) (P.S.tidy (csQ P l T f s X)) :=
    fun s => Mem.tidy hS' <| (hR s).add ((gradVal_ok hS P.H hch hi s).near56 hS' (kInv_ok hH))
  have hJ := (Mem.tidy hS' ((hp false L₀).sub (hp true L₁))).dev
  have hm : ∀ s, |cutS P D Y J f s x| * 2^56 ≤ ((P.S.tidy (csQ P l T f s X)).mag:ℝ) := fun s => by
    have := (hs s).mag
    rwa [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56)] at this
  have hc := cut_entry Dk_pos' hJ (hm false) (hm true) hd₀ hd₁ hw₁ hw₂ hl (i == j) hc₂
  by_cases hij : i = j
  · rw [if_pos hij]
    have : (i == j) = true := beq_iff_eq.mpr hij
    rw [this,if_pos rfl] at hc
    exact hc
  · rw [if_neg hij]
    have : (i == j) = false := beq_eq_false_iff_ne.mpr hij
    rw [this] at hc
    exact hc

end W21
