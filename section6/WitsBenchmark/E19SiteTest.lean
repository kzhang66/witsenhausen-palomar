/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E19SiteSeg_T
public import WitsBenchmark.W19BaseFamily
public import WitsBenchmark.E19SiteCut
public import WitsBenchmark.E19SiteRec

@[expose] public section

/-! Kernel tests of the certificate of one window, split by cell, site and cut row, and what they say at one
marked point `M`. The signal of a site is not stored: it is `T.siteQ P i k`, computed from the table. The
totals enter only through the accumulated entries `sacc`, `pacc`, `gacc`. -/
namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false
open W19.Glue (allIdx allIdx_get)

/-! ### One site -/
/-- `horner` with every partial value forced. -/
def hornerK {α : Sort*} (S : Shape) (y : Q) : List Q → (Q → α) → α
  | [],k => k zeroQ
  | P::l,k => hornerK S y l fun A => (P.add (S.mul A y)).force k
theorem hornerK_eq {α : Sort*} (S : Shape) (y : Q) (l : List Q) (k : Q → α) :
    hornerK S y l k = k (horner S y l) := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [hornerK,ih,Q.force_eq,horner]

/-- Column test at a site: `r` the accumulated entry of (cell, column), `y` the pack of `4β`, `E` the pack of
`exp(-β^2/2)`, `L` the lift entry, `lam` the column scale, `mid`, `rad` the recorded sample. -/
def colOK (P : Panel) (r : List Q × ℕ × ℕ) (y E : Q) (L : ℤ) (lam : ℕ) (mid rad : ℤ) : Bool :=
  hornerK P.S y r.1 fun A => ((P.S.mul (A.pad r.2.1) E).pad r.2.2).force fun V =>
    seqZ V.a fun a => seqN V.dev fun d => bulkOK Dk P.H lam L a d mid rad
theorem colOK_eq (P : Panel) (r : List Q × ℕ × ℕ) (B : Q) (L : ℤ) (lam : ℕ) (mid rad : ℤ) :
    colOK P r (B.times 4) (P.S.gexp (P.S.sq B)) L lam mid rad =
      bulkOK Dk P.H lam L (siteVal P.S B r).a (siteVal P.S B r).dev mid rad := by
  unfold colOK siteVal
  simp only [hornerK_eq,Q.force_eq,seqZ_eq,seqN_eq]

/-- All columns of one site with signal pack `B`. -/
def siteTest (P : Panel) (n : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (B : Q)
    (z : Rec.Site) : Bool :=
  (B.times 4).force fun y => (P.S.gexp (P.S.sq B)).force fun E => (List.range n).all fun c =>
    colOK P (acc c) y E (LI c) (lam c) (Rec.atD z.u c) (Rec.atD z.ρ c)

/-- **Test of the sites `k₀, k₀+1, ...` of cell `i`** (`Z` lists their records). -/
def cellTest (T : Table) (P : Panel) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ)
    (sacc : ℕ → ℕ → List Q × ℕ × ℕ) (i k₀ : ℕ) (Z : List Rec.Site) : Bool :=
  forceL (T.chebs P.S) fun Ts => T.geoK P.S Ts i fun G => (cellAt P i).U.force fun U =>
    allIdx (fun k z => (T.site P.S G i U (T.nodes.getD k ⟨0,0,0,0⟩)).force fun B =>
      siteTest P n (LI i) lam (sacc i) B z) k₀ Z

/-- The records `Z` of the 48 sites of cell `i` pass. -/
def SitesOK (T : Table) (P : Panel) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ)
    (sacc : ℕ → ℕ → List Q × ℕ × ℕ) (i : ℕ) (Z : List Rec.Site) : Prop :=
  Z.length = 48 ∧ ∀ k < 48, siteTest P n (LI i) lam (sacc i) (T.siteQ P i k) (Z.getD k Rec.zeroSite) = true

section
variable {T : Table} {P : Panel} {n : ℕ} {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} {sacc : ℕ → ℕ → List Q × ℕ × ℕ}
  {i : ℕ}
theorem cellTest_ok {k₀ : ℕ} {Z : List Rec.Site} (h : cellTest T P n LI lam sacc i k₀ Z = true) :
    ∀ k < Z.length, siteTest P n (LI i) lam (sacc i) (T.siteQ P i (k₀+k)) (Z.getD k Rec.zeroSite) = true := by
  intro k hk
  unfold cellTest at h
  rw [forceL_eq,Table.geoK_eq,Q.force_eq] at h
  have h₁ := allIdx_get _ Rec.zeroSite Z k₀ k h hk
  rw [Q.force_eq] at h₁
  exact h₁
/-- One kernel run for the whole cell. -/
theorem SitesOK.one {Z : List Rec.Site} (hl : Z.length = 48) (h : cellTest T P n LI lam sacc i 0 Z = true) :
    SitesOK T P n LI lam sacc i Z :=
  ⟨hl,fun k hk => by have := cellTest_ok h k (hl ▸ hk); rwa [Nat.zero_add] at this⟩
/-- Two kernel runs: the sites of `Z₁` and those after them. -/
theorem cellTest_append {k₀ : ℕ} {Z₁ Z₂ : List Rec.Site} (h₁ : cellTest T P n LI lam sacc i k₀ Z₁ = true)
    (h₂ : cellTest T P n LI lam sacc i (k₀+Z₁.length) Z₂ = true) :
    cellTest T P n LI lam sacc i k₀ (Z₁++Z₂) = true := by
  have key : ∀ (F : ℕ → Rec.Site → Bool) (l l' : List Rec.Site) (k : ℕ), allIdx F k l = true →
      allIdx F (k+l.length) l' = true → allIdx F k (l++l') = true := by
    intro F l
    induction l with
    | nil => exact fun l' k _ h => h
    | cons x l ih =>
      intro l' k h h'
      rw [allIdx,Bool.and_eq_true] at h
      rw [List.cons_append,allIdx,Bool.and_eq_true]
      refine ⟨h.1,ih l' (k+1) h.2 ?_⟩
      rwa [show k+1+l.length = k+(x::l).length by rw [List.length_cons]; omega]
  unfold cellTest at h₁ h₂ ⊢
  rw [forceL_eq,Table.geoK_eq,Q.force_eq] at h₁ h₂ ⊢
  exact key _ _ _ _ h₁ h₂
end

variable {P : Panel} {M : Marks P.S.L} {D : Data} {Y J : ℤ → ℝ}

/-- The sample inequality of `bulkFits` at a site of cell `i` with signal `β`, column `c`. -/
theorem site_real (hP : PanelOK P M D) {segs : List Seg} {Ts : List Total} (hS : SegsOK P M D Y J segs Ts)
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

/-! ### One cut row -/
/-- `cutCellOK` with the accumulated entries. -/
def cpA (P : Panel) (pacc : ℕ → Bool → ℕ → Q × ℕ) (f : ℕ) (s : Bool) (j : ℕ) (X : Q) (L : ℤ) (h : ℕ) : Q :=
  (P.S.near (kA L h) 62 (riseQ P f s X)).sub (P.S.near (kInv P.H) 62 ((pacc f s j).1.pad (pacc f s j).2))
def csA (P : Panel) (gacc : ℕ → Bool → Q × ℕ) (f : ℕ) (s : Bool) (X : Q) : Q :=
  (riseQ P f s X).add (P.S.near (kInv P.H) 62 ((gacc f s).1.pad (gacc f s).2))
def cutEntryOK (P : Panel) (pacc : ℕ → Bool → ℕ → Q × ℕ) (gacc : ℕ → Bool → Q × ℕ) (i j : ℕ) (X : Q)
    (L₀ L₁ : ℤ) (lam wlo whi : ℕ) (RL : ℤ) : Bool :=
  let f := cutAt P i
  let h := hitN P i j
  let JQ := P.S.tidy ((cpA P pacc f false j X L₀ h).sub (cpA P pacc f true j X L₁ h))
  decide (i < P.U ∧ j < P.U ∧ 0 < lam) &&
    cutOK Dk (i == j) h lam JQ.a JQ.dev (P.S.tidy (csA P gacc f false X)).mag (P.S.tidy (csA P gacc f true X)).mag wlo whi RL
/-- **Test of the cut row `i`**: `X` encloses `r - left` at the cut, `wlo`, `whi` bound the row weight. -/
def cutRowTest (P : Panel) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (pacc : ℕ → Bool → ℕ → Q × ℕ)
    (gacc : ℕ → Bool → Q × ℕ) (X : ℕ → Q) (wlo whi : ℕ → ℕ) (RL : ℕ → ℕ → ℤ) (i : ℕ) : Bool :=
  (List.range n).all fun j => cutEntryOK P pacc gacc i j (X i) (LI (cutAt P i) j) (LI (cutAt P i+1) j)
    (lam j) (wlo i) (whi i) (RL i j)

theorem cutEntryOK_eq {segs : List Seg} {Ts : List Total} {sacc : ℕ → ℕ → List Q × ℕ × ℕ}
    {pacc : ℕ → Bool → ℕ → Q × ℕ} {gacc : ℕ → Bool → Q × ℕ} (hA : AccOK P segs Ts sacc pacc gacc)
    {i j : ℕ} (hi : i < P.U) (hj : j < P.U) (X : Q) (L₀ L₁ : ℤ) (lam wlo whi : ℕ) (RL : ℤ) :
    cutEntryOK P pacc gacc i j X L₀ L₁ lam wlo whi RL = cutCellOKT P segs Ts i j X L₀ L₁ lam wlo whi RL := by
  have hp : ∀ s L h, cpA P pacc (cutAt P i) s j X L h = cpQ P segs Ts (cutAt P i) s j X L h := by
    intro s L h
    unfold cpA cpQ
    rw [hA.price i hi s j hj]
  have hg : ∀ s, csA P gacc (cutAt P i) s X = csQ P segs Ts (cutAt P i) s X := by
    intro s
    unfold csA csQ
    rw [hA.grad i hi s]
  unfold cutEntryOK cutCellOKT
  simp only [hp,hg]

/-! ### `Recorded` row by row -/
theorem recOK_rows {P' : Wits.Gaussian.V14.MovingPanels.Panel} {n : ℕ} {L : ℕ → ℕ → ℤ} {lam : ℕ → ℤ}
    {RL : ℕ → ℕ → ℤ} {sites : List Rec.Site} (hl : ∀ i < n, 0 < lam i)
    (h : ∀ i < n, ((List.range n).all fun j => Rec60.pairOK P' L lam RL sites i j) = true) :
    Rec60.recOK P' n L lam RL sites = true := by
  unfold Rec60.recOK
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true (hl i hi),h i hi⟩

end W19.Cube
