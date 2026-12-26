/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W19BridgeNode
public import WitsBenchmark.FinCuts
public import WitsBenchmark.E19Score_M

@[expose] public section

/-! Final assembly of one panel, part 7: the three conclusions in the project's terms
(`bulkFits`, `finiteCuts`, `Recorded`), through the bridge `W19.Bridge` (`bulkFits_iff`,
`finiteCuts_iff`, `rise_eq`, `priceSum_eq`). -/
namespace W19.Glue
open Finset
set_option autoImplicit false
open Wits.Gaussian (Parameters)
open Wits.Gaussian.Central (dens)
open Wits.Gaussian.V13.Flow (left right val Joined)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Site Samples ix location samples)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate (sumG finiteCuts bulkFits allowance)
open W19.Bridge (PCell data off meshY meshJ siteSum)
local notation "siteMass" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.mass

/-! ### Lists checked with their index -/
def allIdx {α : Type} (F : ℕ → α → Bool) : ℕ → List α → Bool
  | _,[] => true
  | k,x::l => F k x && allIdx F (k+1) l

theorem allIdx_get {α : Type} (F : ℕ → α → Bool) (d : α) :
    ∀ (l : List α) (k i : ℕ), allIdx F k l = true → i < l.length → F (k+i) (l.getD i d) = true
  | [],_,_,_,hi => absurd hi (Nat.not_lt_zero _)
  | x::l,k,i,h,hi => by
    unfold allIdx at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := allIdx_get F d l (k+1) i h.2 (by simpa using hi)
      rw [show k+1+i = k+(i+1) by omega] at this
      simpa using this

theorem ix_fst {m : ℕ} (s : Site m) : ((ix s).1:ℕ) = (s:ℕ)/48 := by
  unfold ix
  rw [finProdFinEquiv_symm_apply]
  exact Fin.coe_divNat s

/-! ### The certificate of a site and the samples it defines -/
structure SiteCert where
  /-- enclosure of the signal `β` of the site -/
  B : Q
  /-- enclosure of `W exp(-ci)` -/
  Wq : Q
  ci : ℤ
  /-- mass, deviation, mids, radii at scale `2^36` -/
  m : ℤ
  d : ℤ
  u : List ℤ
  ρ : List ℤ

def zcert : SiteCert := ⟨zeroQ,zeroQ,0,0,0,[],[]⟩
def SiteCert.toRec (z : SiteCert) : Rec.Site := ⟨z.m,z.d,z.u,z.ρ⟩

noncomputable def samplesOf (n N : ℕ) (zs : List SiteCert) (lift : Fin N → Fin n → ℝ) : Samples n N where
  mass b := ((zs.getD b zcert).m:ℝ)/2^36
  dev b := ((zs.getD b zcert).d:ℝ)/2^36
  lift := lift
  mid b j := (Rec.atD (zs.getD b zcert).u j:ℝ)/2^36
  radius b j := (Rec.atD (zs.getD b zcert).ρ j:ℝ)/2^36

/-- All tests of site `k`: the mass and the samples of the `n` columns. -/
def bulkSiteOK (P : Panel) (l : List Seg) (T : List Total) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ)
    (k : ℕ) (z : SiteCert) : Bool :=
  decide (|z.ci*2^56| ≤ 2^62) && massUOK z.Wq.a z.Wq.dev (expI (z.ci*2^56)) z.m z.d &&
    (List.range n).all fun c =>
      siteOK P l T (k/48) c z.B (LI (k/48) c) (lam c) (Rec.atD z.u c) (Rec.atD z.ρ c)



end W19.Glue
