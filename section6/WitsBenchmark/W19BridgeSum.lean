/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19Bridge

@[expose] public section

/-! The finite sums of the project's tables written with `siteV`, `priceV`, `gradV` and `Data.speed`.
All cells are kept (`K` constantly true). Remaining factors, all explicit below:
`exp (-β^2/2)` at a site (none at a cut end), `1/H` for the mesh, `1/l c` for the column scale. The
samples are not divided by the site mass; that mass is a separate field, see `site_mass`. -/
namespace W19.Bridge
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian (Parameters)
open Wits.Gaussian.Central (dens)
open Wits.Gaussian.V13.Flow (left right val common_cut)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Site Samples ix location samples span mapped)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate (RealCell sumG sumPrice sumSlope sumJump
  jumpError finiteCuts bulkFits allowance)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score (Scan point)
open Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic (realY jac place mesh)
local notation "siteMass" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.mass
variable {m n d : ℕ}

/-- The shifted observation and its Jacobian at the mesh point `j/H`. -/
noncomputable def meshY (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (j : ℤ) : ℝ := realY b e (place H j)
noncomputable def meshJ (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (j : ℤ) : ℝ := (jac b e (place H j)).re

/-! The three mesh sums. `f` is the cut of the speed, `c` its column, `i` the observed cell. -/
noncomputable def siteSum (D : Data) (Y J : ℤ → ℝ) (H f c i : ℕ) (β : ℝ) : ℝ :=
  ∑ j ∈ mesh H, siteV D (Y j) i β*D.speed (Y j) (J j) f c i
noncomputable def priceSum (D : Data) (Y J : ℤ → ℝ) (H f c k : ℕ) (e : Bool) : ℝ :=
  ∑ j ∈ mesh H, priceV D (Y j) k e*D.speed (Y j) (J j) f c (endAt k e)
noncomputable def gradSum (D : Data) (Y J : ℤ → ℝ) (H k : ℕ) (e : Bool) : ℝ :=
  ∑ j ∈ mesh H, gradV D (Y j) (J j) k e

/-- The project's scan with every cell kept. -/
def scan (C : Fin (m+1) → PCell) (a r : ℝ) (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) : Scan m d :=
  ⟨C,a,r,b,e,H,fun _ _ => true,fun _ => 0⟩

section
variable {C : Fin (m+1) → PCell} {a : ℝ}

theorem scan_ready (hw : ∀ i, left (C i) a < right (C i) a) (r : ℝ) (b : Fin d → ℝ) (e : Fin (d+1) → ℝ)
    (H : ℕ) : (scan C a r b e H).ready := fun _ _ => mass_pos hw r _ _

variable (C a) (r : ℝ) (A : Fin (m+1) → Fin n → ℝ) (U τ : ℕ → ℝ) (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ)

theorem scan_site (k : Fin m) (c : Fin n) (i : Fin (m+1)) (x : ℝ) :
    (scan C a r b e H).G k (fun j => A j c) i true x =
      Real.exp (-(off C a r U i x^2/2))*
        siteSum (data C a r A U τ) (meshY b e H) (meshJ b e H) H k c i (off C a r U i x) := by
  unfold Scan.G Scan.indices siteSum
  rw [Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.grid_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  refine Eq.trans (if_pos rfl) ?_
  rw [←mul_assoc,←probe_site C a r A U τ (meshY b e H j) 0 i x,
    ←lifted_eq C a r A U τ (meshY b e H j) 0 (meshJ b e H j) k c i]
  rfl

theorem scan_price (f : Fin m) (c : Fin n) (k : Fin m) (s : Bool) :
    (scan C a r b e H).G f (fun j => A j c) (endCell k s) false (endPt C a k s) =
      priceSum (data C a r A U τ) (meshY b e H) (meshJ b e H) H f c k s := by
  unfold Scan.G Scan.indices priceSum
  rw [Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.grid_sum]
  refine sum_congr rfl fun j _ => ?_
  refine Eq.trans (if_pos rfl) ?_
  rw [endAt_eq,←probe_price C a r A U τ (meshY b e H j) 0 k s,
    ←lifted_eq C a r A U τ (meshY b e H j) 0 (meshJ b e H j) f c (endCell k s)]
  rfl

theorem scan_grad (k : Fin m) (s : Bool) : (scan C a r b e H).g0 (endCell k s) (endPt C a k s) =
    gradSum (data C a r A U τ) (meshY b e H) (meshJ b e H) H k s := by
  unfold Scan.g0 Scan.indices gradSum
  rw [Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.grid_sum]
  refine sum_congr rfl fun j _ => ?_
  refine Eq.trans (if_pos rfl) ?_
  rw [←grad_eq C a r A U τ (meshY b e H j) 0 (meshJ b e H j) k s]
  rfl
end

section
variable {p : Parameters} {C : Fin (m+1) → PCell} {a : ℝ}
variable (hp : p.σ = 5) (hw : ∀ i, left (C i) a < right (C i) a) (r : ℝ) (sel : Fin n → Fin m)
  (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (U τ : ℕ → ℝ) (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ)
include hp hw

/-- The bulk sum at any point `x` of cell `i`; `β = off` is the signal minus the centre `U i`. -/
theorem sumG_eq (c : Fin n) (i : Fin (m+1)) (x : ℝ) :
    sumG p C a r sel A l b e H (fun _ _ => true) c i x =
      (0.04*A i c-Real.exp (-(off C a r U i x^2/2))*
        siteSum (data C a r A U τ) (meshY b e H) (meshJ b e H) H (sel c) c i (off C a r U i x)/H)/l c := by
  have h := (scan_ready hw r b e H).bulk hp sel A l c i x
  rw [scan_site C a r A U τ b e H (sel c) c i x] at h
  refine Eq.trans h ?_
  change (1*(0.04*A i c)-_*(1/(H:ℝ)))*(1/l c) = _
  ring

/-- Every component of the samples used by `bulkFits`. The data belong to time `a`, the site to `t`. -/
theorem samples_eq (t : ℝ) (s : Site m) (c : Fin n) :
    samples C t (sumG p C a r sel A l b e H (fun _ _ => true)) s c =
      (0.04*A (ix s).1 c-Real.exp (-(off C a r U (ix s).1 (location C t s)^2/2))*
        siteSum (data C a r A U τ) (meshY b e H) (meshJ b e H) H (sel c) c (ix s).1
          (off C a r U (ix s).1 (location C t s))/H)/l c :=
  sumG_eq hp hw r sel A l U τ b e H c (ix s).1 (location C t s)

theorem sumPrice_eq (c : Fin n) (k : Fin m) (s : Bool) :
    sumPrice p C a r sel A l b e H (fun _ _ => true) c (endCell k s) (endPt C a k s) =
      (0.04*(val (C (endCell k s)) a (endPt C a k s)-endPt C a k s)*A (endCell k s) c-
        priceSum (data C a r A U τ) (meshY b e H) (meshJ b e H) H (sel c) c k s/H)/l c := by
  have h := (scan_ready hw r b e H).price hp sel A l c (endCell k s) (endPt C a k s)
  rw [scan_price C a r A U τ b e H (sel c) c k s] at h
  refine Eq.trans h ?_
  change ((val (C (endCell k s)) a (endPt C a k s)-endPt C a k s)*0.04*A (endCell k s) c-_*(1/(H:ℝ)))*(1/l c) = _
  ring

theorem sumSlope_eq (k : Fin m) (s : Bool) :
    sumSlope p C a r b e H (fun _ _ => true) (endCell k s) (endPt C a k s) =
      0.04*(val (C (endCell k s)) a (endPt C a k s)-endPt C a k s)+
        gradSum (data C a r A U τ) (meshY b e H) (meshJ b e H) H k s/H := by
  have h := (scan_ready hw r b e H).slope hp (endCell k s) (endPt C a k s)
  rw [scan_grad C a r A U τ b e H k s] at h
  refine Eq.trans h ?_
  change (val (C (endCell k s)) a (endPt C a k s)-endPt C a k s)*0.04+_*(1/(H:ℝ)) = _
  ring
end

/-! ### Cuts -/
section
variable (C : Fin (m+1) → PCell) (a r : ℝ) (sel : Fin n → Fin m) (A : Fin (m+1) → Fin n → ℝ)
  (U τ : ℕ → ℝ) (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ)
/-- `1` when column `c` moves the cut `k`. -/
def hit (c : Fin n) (k : Fin m) : ℝ := if sel c = k then 1 else 0
/-- `0.04 (T(x)-x)` on side `s` of cut `k`. -/
noncomputable def rise (k : Fin m) (s : Bool) : ℝ :=
  0.04*(val (C (endCell k s)) a (left (C k.succ) a)-left (C k.succ) a)
/-- Price on one side, slope on one side, and the jump; all times `l c`. -/
noncomputable def cutPrice (c : Fin n) (k : Fin m) (s : Bool) : ℝ :=
  rise C a k s*(A (endCell k s) c-hit sel c k)-
    priceSum (data C a r A U τ) (meshY b e H) (meshJ b e H) H (sel c) c k s/H
noncomputable def cutSlope (k : Fin m) (s : Bool) : ℝ :=
  rise C a k s+gradSum (data C a r A U τ) (meshY b e H) (meshJ b e H) H k s/H
noncomputable def cutJump (c : Fin n) (k : Fin m) : ℝ :=
  cutPrice C a r sel A U τ b e H c k false-cutPrice C a r sel A U τ b e H c k true+
    hit sel c k*(cutSlope C a r A U τ b e H k false*deriv (C k.castSucc).u (left (C k.succ) a)-
      cutSlope C a r A U τ b e H k true*deriv (C k.succ).u (left (C k.succ) a))

/-- Signal at a cut end: `T(x) = v + r`. -/
theorem rise_eq {C : Fin (m+1) → PCell} (hj : Wits.Gaussian.V13.Flow.Joined C) (k : Fin m) (s : Bool) :
    rise C a k s = 0.04*((data C a r A U τ).v k s+r-left (C k.succ) a) := by
  have h : endPt C a k s = left (C k.succ) a := by
    cases s
    · exact common_cut hj k a
    · rfl
  unfold rise
  rw [data_v,h]
  unfold RealCell
  ring
end

section
variable {p : Parameters} {C : Fin (m+1) → PCell} {a : ℝ}
variable (hp : p.σ = 5) (hj : Wits.Gaussian.V13.Flow.Joined C) (hw : ∀ i, left (C i) a < right (C i) a) (r : ℝ) (sel : Fin n → Fin m)
  (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (U τ : ℕ → ℝ) (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ)

theorem col_hit (c : Fin n) (k : Fin m) :
    (Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.column sel A l c).2 k = hit sel c k/l c := by
  unfold Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.column hit
  dsimp only
  split_ifs
  · rfl
  · rw [zero_div]

include hp hj hw
theorem sumJump_eq (c : Fin n) (k : Fin m) :
    sumJump p C a r sel A l b e H (fun _ _ => true) c k = cutJump C a r sel A U τ b e H c k/l c := by
  have p₀ := sumPrice_eq hp hw r sel A l U τ b e H c k false
  have p₁ := sumPrice_eq hp hw r sel A l U τ b e H c k true
  have s₀ := sumSlope_eq hp hw r A U τ b e H k false
  have s₁ := sumSlope_eq hp hw r A U τ b e H k true
  have h₀ : endPt C a k false = left (C k.succ) a := common_cut hj k a
  have h₁ : endPt C a k true = left (C k.succ) a := rfl
  rw [h₀] at p₀ s₀
  rw [h₁] at p₁ s₁
  unfold sumJump
  dsimp only
  rw [col_hit]
  change 0.04*(val (C k.succ) a (left (C k.succ) a)-val (C k.castSucc) a (left (C k.succ) a))*_+
    sumPrice p C a r sel A l b e H (fun _ _ => true) c (endCell k false) (left (C k.succ) a)-
    sumPrice p C a r sel A l b e H (fun _ _ => true) c (endCell k true) (left (C k.succ) a)+
    _*(sumSlope p C a r b e H (fun _ _ => true) (endCell k false) (left (C k.succ) a)*_-
      sumSlope p C a r b e H (fun _ _ => true) (endCell k true) (left (C k.succ) a)*_) = _
  rw [p₀,p₁,s₀,s₁]
  unfold cutJump cutPrice cutSlope rise
  change 0.04*(val (C (endCell k true)) a (left (C k.succ) a)-val (C (endCell k false)) a (left (C k.succ) a))*_+
    _-_+_ = _
  ring

omit hp hj hw in
theorem jumpError_eq (c : Fin n) (k : Fin m) : jumpError C a sel A l c k =
    2*allowance+|hit sel c k/l c| *(allowance*|deriv (C k.castSucc).u (left (C k.succ) a)|+
      allowance*|deriv (C k.succ).u (left (C k.succ) a)|) := by
  unfold jumpError
  dsimp only
  rw [col_hit]

/-- `finiteCuts` in the terms above. -/
theorem finiteCuts_iff (t : ℝ) (R : Fin n → Fin n → ℝ) :
    finiteCuts p C t a r sel A l b e H (fun _ _ => true) R ↔
      ∀ i j, let w := dens p (left (C (sel i).succ) t)/l i
             let mid := w*(cutJump C a r sel A U τ b e H j (sel i)/l j)
             let rad := |w| *(2*allowance+|hit sel j (sel i)/l j| *
               (allowance*|deriv (C (sel i).castSucc).u (left (C (sel i).succ) a)|+
                allowance*|deriv (C (sel i).succ).u (left (C (sel i).succ) a)|))
             if i = j then R i j ≤ mid-rad else |mid|+rad ≤ R i j := by
  unfold finiteCuts
  simp only [sumJump_eq hp hj hw r sel A l U τ b e H,jumpError_eq]
end

/-! ### The site mass -/
/-- The quadrature mass of a site is `unitR` times the node weight of the data at the site's time. -/
theorem site_mass {p : Parameters} (hp : p.σ = 5) (C : Fin (m+1) → PCell) (r : ℝ) (A : Fin (m+1) → Fin n → ℝ)
    (U τ : ℕ → ℝ) (t : ℝ) (s : Site m) :
    siteMass p C t s = unitR*(data C t r A U τ).W (ix s).1 (ix s).2 := by
  unfold Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.mass
  rw [data_W,Wits.Gaussian.V14.Outer.Debit.dens_eq hp]
  change ruleCoeff (ix s).2*((right (C (ix s).1) t-left (C (ix s).1) t)/2)*
    (unitR/5*Real.exp (-(point (C (ix s).1) t (ix s).2^2)/50)) = _
  have h : -(point (C (ix s).1) t (ix s).2^2)/50 = -0.02*point (C (ix s).1) t (ix s).2^2 := by ring
  rw [h]
  ring

/-- Node weights of the moments: `ω` contains `exp (-β^2/2)`, so at `t = a` mass times that factor is
`unitR * exp (τ i) * ω i k`. -/
theorem site_omega {p : Parameters} (hp : p.σ = 5) (C : Fin (m+1) → PCell) (r : ℝ) (A : Fin (m+1) → Fin n → ℝ)
    (U τ : ℕ → ℝ) (t : ℝ) (s : Site m) :
    siteMass p C t s*Real.exp (-(off C t r U (ix s).1 (location C t s)^2/2)) =
      unitR*Real.exp (τ (ix s).1)*(data C t r A U τ).ω (ix s).1 (ix s).2 := by
  rw [site_mass hp C r A U τ t s]
  unfold Data.ω Data.β
  rw [data_u,data_U,data_tau,sub_eq_add_neg,Real.exp_add]
  change _*Real.exp (-((RealCell (C (ix s).1) r t (point (C (ix s).1) t (ix s).2)-U (ix s).1)^2/2)) = _
  have h : Real.exp (τ (ix s).1)*Real.exp (-τ (ix s).1) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  calc
    _ = unitR*(Real.exp (τ (ix s).1)*Real.exp (-τ (ix s).1))*(data C t r A U τ).W (ix s).1 (ix s).2*
        Real.exp (-((RealCell (C (ix s).1) r t (point (C (ix s).1) t (ix s).2)-U (ix s).1)^2/2)) := by
      rw [h,mul_one]
    _ = _ := by ring

/-- `bulkFits` in the terms above. -/
theorem bulkFits_iff {p : Parameters} {C : Fin (m+1) → PCell} {a : ℝ} (hp : p.σ = 5)
    (hw : ∀ i, left (C i) a < right (C i) a) (r : ℝ) (sel : Fin n → Fin m) (A : Fin (m+1) → Fin n → ℝ)
    (l : Fin n → ℝ) (U τ : ℕ → ℝ) (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (t : ℝ)
    (S : Samples n ((m+1)*48)) :
    bulkFits S (siteMass p C t) (samples C t (sumG p C a r sel A l b e H (fun _ _ => true))) ↔
      ∀ s, 0 ≤ S.mass s ∧ |unitR*(data C t r A U τ).W (ix s).1 (ix s).2-S.mass s| ≤ S.dev s ∧
        ∀ c, |(0.04*A (ix s).1 c-Real.exp (-(off C a r U (ix s).1 (location C t s)^2/2))*
          siteSum (data C a r A U τ) (meshY b e H) (meshJ b e H) H (sel c) c (ix s).1
            (off C a r U (ix s).1 (location C t s))/H)/l c-S.mid s c|+allowance ≤ S.radius s c := by
  unfold bulkFits
  simp only [samples_eq hp hw r sel A l U τ b e H,site_mass hp C r A U τ t]

/-! ### The mesh as consecutive rows -/
theorem mesh_range (H : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ mesh H, f j = ∑ k ∈ range (114*H+1), f (-(57*H)+(k:ℤ)) := by
  have h : mesh H = (range (114*H+1)).image (fun k : ℕ => -(57*(H:ℤ))+(k:ℤ)) := by
    ext j
    unfold mesh
    rw [mem_Icc,mem_image]
    constructor
    · intro hj
      refine ⟨(j+57*H).toNat,?_,?_⟩
      · rw [mem_range]
        omega
      · omega
    · rintro ⟨k,hk,rfl⟩
      rw [mem_range] at hk
      constructor <;> omega
  rw [h,sum_image]
  intro x _ y _ hxy
  have hxy' : -(57*(H:ℤ))+(x:ℤ) = -(57*(H:ℤ))+(y:ℤ) := hxy
  omega

/-- Consecutive blocks `(j0,n)` starting at `j`, and the row after the last one. -/
def Chain : ℤ → List (ℤ × ℕ) → ℤ → Prop
  | j,[],j' => j = j'
  | j,s::L,j' => s.1 = j ∧ Chain (j+(s.2:ℤ)) L j'
instance : ∀ (j : ℤ) (L : List (ℤ × ℕ)) (j' : ℤ), Decidable (Chain j L j')
  | j,[],j' => inferInstanceAs (Decidable (j = j'))
  | j,s::L,j' => by
    have := instDecidableChain (j+(s.2:ℤ)) L j'
    exact inferInstanceAs (Decidable (s.1 = j ∧ Chain (j+(s.2:ℤ)) L j'))

theorem chain_sum (f : ℤ → ℝ) (L : List (ℤ × ℕ)) (j j' : ℤ) (h : Chain j L j') : ∃ N : ℕ, j' = j+(N:ℤ) ∧
    (L.map fun s => ∑ k ∈ range s.2, f (s.1+(k:ℤ))).sum = ∑ k ∈ range N, f (j+(k:ℤ)) := by
  induction L generalizing j with
  | nil => exact ⟨0,by rw [show j = j' from h]; simp,by simp⟩
  | cons s L ih =>
    obtain ⟨h₁,h₂⟩ := h
    obtain ⟨N,hN,hs⟩ := ih _ h₂
    refine ⟨s.2+N,by rw [hN]; push_cast; ring,?_⟩
    rw [List.map_cons,List.sum_cons,hs,h₁,sum_range_add]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    congr 1
    push_cast
    ring

/-- The mesh sum as a sum over consecutive segments, the form delivered by `segment_ok`. -/
theorem mesh_chain (H : ℕ) (f : ℤ → ℝ) (L : List (ℤ × ℕ)) (h : Chain (-(57*H)) L (57*H+1)) :
    ∑ j ∈ mesh H, f j = (L.map fun s => ∑ k ∈ range s.2, f (s.1+(k:ℤ))).sum := by
  obtain ⟨N,hN,hs⟩ := chain_sum f L _ _ h
  have : N = 114*H+1 := by omega
  rw [hs,mesh_range,this]

end W19.Bridge
