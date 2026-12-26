/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import WitsBenchmark.W19Data

@[expose] public section

/-! Soundness of `rowEval`. -/
namespace W19
open Finset
set_option autoImplicit false

structure PanelOK (P : Panel) (M : Marks P.S.L) (D : Data) : Prop where
  fits : P.S.Fits
  s56 : P.S.s = 56
  len : P.cells.length = D.C
  small : D.C ≤ 14
  mt : 1 ≤ P.MT
  cell : ∀ i < D.C, CellOK P.S M P.MS (cellAt P i) (D.U i) (D.τ i) (D.ω i) (D.β i)
  pos : ∀ i < D.C, ∀ k, 0 ≤ D.W i k
  top : ∀ i < D.C, ∑ k, D.W i k ≤ 2*Real.exp (((cellAt P i).lx:ℝ)/2^56)
  node : ∀ i < D.C, ∀ k, |D.u i k| ≤ 46
  centre : ∀ i < D.C, |D.U i| ≤ 46
  reach : ∀ i < D.C, (cellAt P i).bz ≤ 6*ONE
  cut : ∀ c < P.U, cutAt P c + 1 < D.C
  endL : ∀ c < P.U, ∀ e, Mem P.S M 56 (D.L (cutAt P c) e) (knotAt P (cutAt P c) e).L
  endv : ∀ c < P.U, ∀ e, Mem P.S M 56 (D.v (cutAt P c) e) (knotAt P (cutAt P c) e).u
  endb : ∀ c < P.U, ∀ e, |D.v (cutAt P c) e| ≤ 46
  endt : ∀ c < P.U, ∀ e, D.L (cutAt P c) e * 2^56 ≤ (knotAt P (cutAt P c) e).lx
  diff : ∀ i < D.C, ∀ j < D.C, ∀ c < P.U,
    |(D.q j c-D.q i c)*2^60 - ((((P.diff.getD i []).getD j []).getD c 0:ℤ):ℝ)| ≤ 1
  size : ∀ i < D.C, ∀ j < D.C, ∀ c < P.U, |D.q j c-D.q i c| ≤ 3

variable {P : Panel} {M : Marks P.S.L} {D : Data}

theorem Mem.abs {S : Shape} {M : Marks S.L} {e : ℕ} {x : ℝ} {A : Q} (h : Mem S M e x A) :
    |x| *2^e ≤ A.mag := by
  have := h.mag
  rwa [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^e)] at this

theorem Mem.near56 {S : Shape} {M : Marks S.L} (hS : S.Fits) {x c : ℝ} {A : Q} (h : Mem S M 56 x A)
    {k : ℤ} (hc : |c*2^62-k| ≤ 1) : Mem S M 56 (x*c) (S.near k 62 A) :=
  h.near hS (by have := hS.wide; omega) hc

theorem centred_ok (hP : PanelOK P M D) {y u : ℝ} {Y A : Q} (hy : Mem P.S M 56 y Y)
    (hu : Mem P.S M 56 u A) : Mem P.S M 56 (y-u) (centred P.S Y A) := (hy.sub hu).tidy hP.fits

theorem tiltT_ok (hP : PanelOK P M D) {R t p : ℝ} {Rw tau p0 : Q} (hR : Mem P.S M 56 R Rw)
    (ht : Mem P.S M 56 t tau) (hp : Mem P.S M 56 p p0) : ∃ T, Mem P.S M 56 T (tiltT P.S Rw tau p0) := by
  obtain ⟨z,hz⟩ := (Mem.vary hp).straight
  have h56 : 56 ≤ P.S.F.k := by have := hP.fits.wide; omega
  obtain ⟨T,hT⟩ := (((hR.sq hP.fits hP.s56).add ht).add
    (hz.scale hP.fits h56 (ONE*ONE/p0.a))).straight
  exact ⟨T,hT.tidy hP.fits⟩

theorem gauss_ok (hP : PanelOK P M D) {R t T : ℝ} {Rq tau Tq : Q} (hR : Mem P.S M 56 R Rq)
    (ht : Mem P.S M 56 t tau) (hT : Mem P.S M 56 T Tq) :
    Mem P.S M 56 (Real.exp (-(R^2/2)+t-T)) (gauss P.S Rq tau Tq) :=
  (((hR.sq hP.fits hP.s56).add ht).sub hT).gexp hP.fits hP.s56

/-- What the entry of a source cell says. -/
structure SrcOK (P : Panel) (M : Marks P.S.L) (D : Data) (y T : ℝ) (i : ℕ) (s : Src) : Prop where
  ix : s.i = i
  R : Mem P.S M 56 (y-D.U i) s.R
  G : Mem P.S M 56 (D.G y T i) s.G
  p0 : Mem P.S M 56 (D.P y i 0) s.p0
  p1 : Mem P.S M 56 (D.P y i 1) s.p1
  p2 : Mem P.S M 56 (D.P y i 2) s.p2

theorem srcAt_ok (hP : PanelOK P M D) {y T : ℝ} {Y Tq : Q} (hy : Mem P.S M 56 y Y)
    (hT : Mem P.S M 56 T Tq) {i : ℕ} (hi : i < D.C) : SrcOK P M D y T i (srcAt P Tq Y i) := by
  have hC := hP.cell i hi
  have hR := centred_ok hP hy hC.U
  have hm := moments_ok hP.fits hP.s56 hC hR
  exact ⟨rfl,hR,gauss_ok hP hR hC.tau hT,hm.1,hm.2.1,hm.2.2⟩

section one
variable {y J T h : ℝ} {Y Jq Tq hw V : Q} {win : ℕ}

theorem offQ_ok (hP : PanelOK P M D) (hwin : win < D.C) (hh : Mem P.S M 56 (h-(y-D.U win)) hw)
    {u : ℝ} {A : Q} (hu : Mem P.S M 56 u A) : Mem P.S M 56 (h-(y-u)) (offQ P win hw A) := by
  have h₁ := (hh.add (hu.sub (hP.cell win hwin).U)).tidy hP.fits
  have h₂ : h-(y-D.U win)+(u-D.U win) = h-(y-u) := by ring
  rwa [h₂] at h₁

theorem numQ_ok (hP : PanelOK P M D) (hwin : win < D.C) {i : ℕ} (hi : i < D.C) {s : Src}
    (hs : SrcOK P M D y T i s) :
    Mem P.S M 56 (D.G y T i * ((D.U win-D.U i)*D.P y i 0 - D.P y i 1)) (numQ P win s) := by
  unfold numQ
  refine hs.G.times' hP.fits hP.s56 ?_
  cases hb : Nat.beq s.i win
  · have h₁ := (((hP.cell win hwin).U.sub (hP.cell i hi).U).times' hP.fits hP.s56 hs.p0).sub hs.p1
    simp only [cond_false]
    rw [hs.ix]
    exact h₁
  · have he : i = win := by rw [←hs.ix]; exact Nat.eq_of_beq_eq_true hb
    simp only [cond_true]
    have h₁ : (D.U win-D.U i)*D.P y i 0 - D.P y i 1 = -D.P y i 1 := by rw [he]; ring
    rw [h₁]
    exact hs.p1.neg

theorem colQ_ok (hP : PanelOK P M D) (hwin : win < D.C) (hh : Mem P.S M 56 (h-(y-D.U win)) hw)
    {v : ℝ} (hV : Mem P.S M 56 v V) {i : ℕ} (hi : i < D.C) {s : Src} (hs : SrcOK P M D y T i s) :
    Mem P.S M 56 (D.colT y T h i * v) (colQ P win hw V s) := by
  have he := offQ_ok hP hwin hh (hP.cell i hi).U
  rw [←hs.ix] at he
  have hf := hP.fits
  have h5 := hP.s56
  have h₁ := (hs.G.times' hf h5 ((hs.p0.add (he.times' hf h5 ((hs.R.times' hf h5 hs.p0).sub hs.p1))).add
    ((hs.R.times' hf h5 hs.p1).sub hs.p2))).times' hf h5 hV
  unfold colQ
  rw [hs.ix] at h₁ ⊢
  exact h₁

theorem fifth_ok (e : Bool) : |(bif e then (-0.2:ℝ) else 0.2)*2^62 - ((bif e then -fifthQ else fifthQ:ℤ):ℝ)| ≤ 1 := by
  cases e <;> norm_num [fifthQ,abs_le]

theorem jumpQ_ok (hP : PanelOK P M D) (hwin : win < D.C) (hy : Mem P.S M 56 y Y)
    (hT : Mem P.S M 56 T Tq) (hh : Mem P.S M 56 (h-(y-D.U win)) hw)
    {v : ℝ} (hV : Mem P.S M 56 v V) {c : ℕ} (hc : c < P.U) (e : Bool) :
    Mem P.S M 56 ((bif e then -1 else 1) * (D.sideT y T h (cutAt P c) e * v))
      (jumpQ P win Tq Y hw V (cutAt P c) e) := by
  have hf := hP.fits
  have h5 := hP.s56
  have hu := hP.endv c hc e
  have h₁ := (((gauss_ok hP (centred_ok hP hy hu) (hP.endL c hc e) hT).times' hf h5
    (offQ_ok hP hwin hh hu)).times' hf h5 hV).near56 hf (fifth_ok e)
  have h₂ : Real.exp (-((y-D.v (cutAt P c) e)^2/2)+D.L (cutAt P c) e-T)*(h-(y-D.v (cutAt P c) e))*v*
      (bif e then (-0.2:ℝ) else 0.2) = (bif e then -1 else 1) * (D.sideT y T h (cutAt P c) e * v) := by
    unfold Data.sideT
    cases e <;> simp only [cond_true,cond_false] <;> ring
  rwa [h₂] at h₁

/-- The normal constant. -/
noncomputable def unitR : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem siteQ_ok (hP : PanelOK P M D) (hwin : win < D.C) (hN : |unitR*2^62-unitN| ≤ 1)
    (hy : Mem P.S M 56 y Y) (hh : Mem P.S M 56 (h-(y-D.U win)) hw) {i : ℕ} (hi : i < D.C) :
    let K := Real.exp (-((y-D.U i)^2/2))*unitR
    Fam (P.MT+1) (siteQ P win Y hw i).1
      (fun m q => Mem P.S M 56 (siteC K (y-D.U i) (h-(y-D.U i)) m) q) ∧
    ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ (cellAt P i).bz → |β| ≤ b →
      |K*((((h-(y-D.U i))+β)*((y-D.U i)-β)+1)*Real.exp ((y-D.U i)*β)) -
        ∑ m ∈ range (P.MT+1), siteC K (y-D.U i) (h-(y-D.U i)) m*(4*β)^m| * 2^56 ≤
          (siteQ P win Y hw i).2 := by
  intro K
  have hf := hP.fits
  have h5 := hP.s56
  have hu := (hP.cell i hi).U
  have hR := centred_ok hP hy hu
  have he := offQ_ok hP hwin hh hu
  have hG : Mem P.S M 56 K (P.S.near unitN 62 (P.S.gexp (P.S.sq (centred P.S Y (cellAt P i).U)))) :=
    ((hR.sq hf h5).gexp hf h5).near56 hf hN
  have h₀ : Mem P.S M 56 ((h-(y-D.U i))*(y-D.U i)+1)
      ((P.S.mul (offQ P win hw (cellAt P i).U) (centred P.S Y (cellAt P i).U)).add unitQ) :=
    (he.times' hf h5 hR).add (unitQ_ok _ _)
  have h₁ := hR.sub he
  have hK : 0 ≤ K := by
    have : 0 ≤ unitR := by unfold unitR; positivity
    positivity
  constructor
  · have h₂ := series_ok hf h5 (K:=K) (R:=y-D.U i) (e:=h-(y-D.U i)) (hR.quarter hf) h₀ (h₁.quarter hf)
      (P.MT+1) 0 (w2:=zeroQ) (w1:=zeroQ) (by simpa [w2R] using zeroQ_ok P.S M 56)
      (by simpa [w1R] using zeroQ_ok P.S M 56) (by simpa [wR] using hG)
    simpa [siteQ] using h₂
  · intro b β hb₀ hb hβ
    exact siteTail_ok hf hP.mt hK hR h₀ h₁ hG hb₀ hb hβ

theorem priceQ_ok (hP : PanelOK P M D) (hwin : win < D.C) (hN : |unitR*2^62-unitN| ≤ 1)
    (hy : Mem P.S M 56 y Y) (hh : Mem P.S M 56 (h-(y-D.U win)) hw) {c : ℕ} (hc : c < P.U) (e : Bool) :
    Mem P.S M 56 (Real.exp (-((y-D.v (cutAt P c) e)^2/2))*unitR*(h-(y-D.v (cutAt P c) e)))
      (priceQ P win Y hw (cutAt P c) e) := by
  have hf := hP.fits
  have h5 := hP.s56
  have hu := hP.endv c hc e
  exact ((((centred_ok hP hy hu).sq hf h5).gexp hf h5).near56 hf hN).times' hf h5 (offQ_ok hP hwin hh hu)

theorem gradQ_ok (hP : PanelOK P M D) (hwin : win < D.C)
    (hy : Mem P.S M 56 y Y) (hJ : Mem P.S M 56 J Jq) (hh : Mem P.S M 56 (h-(y-D.U win)) hw)
    {c : ℕ} (hc : c < P.U) (e : Bool) {x : ℝ} {q : Q} (hq : Mem P.S M 56 x q) :
    Mem P.S M 56 (x*((h-(y-D.v (cutAt P c) e))*(y-D.v (cutAt P c) e)/2+1)*J)
      (gradQ P win Y Jq hw (cutAt P c) e q) := by
  have hf := hP.fits
  have h5 := hP.s56
  have hu := hP.endv c hc e
  exact (hq.times' hf h5 ((((offQ_ok hP hwin hh hu).times' hf h5 (centred_ok hP hy hu)).half hf).add
    (unitQ_ok _ _))).times' hf h5 hJ
end one

end W19
