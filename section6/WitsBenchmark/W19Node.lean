/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19Axes

@[expose] public section

/-! Packs of the quadrature nodes of one cell: position, weight, logarithm and signal. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Integer data of a node `u` with rule weight `w`: `u`, `(1-u)/2`, `(1+u)/2` at scale `2^56`,
and `w/10`, `w` at scale `2^62`. -/
structure Node where
  u : ℤ
  p : ℤ
  q : ℤ
  w : ℤ
structure NodeOK (N : Node) (u w : ℝ) : Prop where
  hu : |u*2^56-N.u| ≤ 1
  p : |(1-u)/2*2^56-N.p| ≤ 1
  q : |(1+u)/2*2^56-N.q| ≤ 1
  hw : |w/10*2^62-N.w| ≤ 1
  pos : 0 ≤ w

/-- Packs of one cell: left end, length, inverse length, end displacements, the constant shift of
the signal, and the coefficients of the profile. -/
structure Geo where
  l : Q
  gap : Q
  ginv : Q
  d0 : Q
  d1 : Q
  shift : Q
  coef : List Q
structure GeoOK (S : Shape) (M : Marks S.L) (G : Geo) (l r d₀ d₁ sh : ℝ) (c : ℕ → ℝ) : Prop where
  hl : Mem S M 56 l G.l
  gap : Mem S M 56 (r-l) G.gap
  ginv : Mem S M 56 (1/(r-l)) G.ginv
  d0 : Mem S M 56 d₀ G.d0
  d1 : Mem S M 56 d₁ G.d1
  shift : Mem S M 56 sh G.shift
  coef : HasL S M 56 c G.coef
  ne : r-l ≠ 0

noncomputable def mixR (d₀ d₁ u : ℝ) : ℝ := (1-u)/2*d₀+(1+u)/2*d₁
/-- Position, argument and signal, given the displacement `μ` of the node. -/
noncomputable def posR (l r μ u : ℝ) : ℝ := l+(1+u)/2*(r-l)+μ
noncomputable def argR (l r μ u : ℝ) : ℝ := 2*(μ*(1/(r-l)))+u
noncomputable def sigR (l r μ sh : ℝ) (c : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  seriesR (argR l r μ u) 0 c n+sh

/-- The position is the affine image of the node on the displaced cell. -/
theorem posR_eq (l r d₀ d₁ u : ℝ) :
    posR l r (mixR d₀ d₁ u) u = ((r+d₁)-(l+d₀))/2*u+((l+d₀)+(r+d₁))/2 := by
  unfold posR mixR
  ring
/-- The argument is the coordinate of the position in the undisplaced cell. -/
theorem argR_eq (l r μ u : ℝ) (h : r-l ≠ 0) :
    argR l r μ u = 2*(posR l r μ u-l)/(r-l)-1 := by
  unfold argR posR
  field_simp
  ring

variable (S : Shape)
def lin2 (p q : ℤ) (A B : Q) : Q := S.down 56 (((A.times p).pad (1*A.mag)).add ((B.times q).pad (1*B.mag)))
def Geo.mix (G : Geo) (N : Node) : Q := lin2 S N.p N.q G.d0 G.d1
def Geo.pos (G : Geo) (N : Node) (m : Q) : Q :=
  (G.l.add (S.down 56 ((G.gap.times N.q).pad (1*G.gap.mag)))).add m
def Geo.arg (G : Geo) (N : Node) (m : Q) : Q := ((S.mul m G.ginv).times 2).add ⟨N.u,0,0,0,0,1⟩
def Geo.sig (G : Geo) (N : Node) (m : Q) : Q :=
  (G.arg S N m).force fun v => S.tidy ((S.poly v G.coef unitQ v zeroQ).add G.shift)
def twoPct : ℤ := -92233720368547758   -- -0.02 * 2^62
def Shape.logW (S : Shape) (x : Q) : Q := S.near twoPct 62 (S.mul x x)
def Geo.weight (G : Geo) (N : Node) : Q := S.near N.w 62 ((G.gap.add G.d1).sub G.d0)

variable {S : Shape} {M : Marks S.L} {G : Geo} {N : Node}
variable {l r d₀ d₁ sh u w : ℝ} {c : ℕ → ℝ}

theorem lin2_ok (hS : S.Fits) {x y a b : ℝ} {p q : ℤ} {A B : Q} (hA : Mem S M 56 x A)
    (hB : Mem S M 56 y B) (hp : |a*2^56-p| ≤ 1) (hq : |b*2^56-q| ≤ 1) :
    Mem S M 56 (x*a+y*b) (lin2 S p q A B) :=
  Mem.down hS (by have := hS.wide; omega)
    ((hA.coefn (n:=1) (by simpa using hp)).add (hB.coefn (n:=1) (by simpa using hq)))

theorem mix_ok (hS : S.Fits) (hG : GeoOK S M G l r d₀ d₁ sh c) (hN : NodeOK N u w) :
    Mem S M 56 (mixR d₀ d₁ u) (G.mix S N) := by
  have h := lin2_ok hS hG.d0 hG.d1 hN.p hN.q
  have he : d₀*((1-u)/2)+d₁*((1+u)/2) = mixR d₀ d₁ u := by unfold mixR; ring
  rwa [he] at h

theorem pos_ok (hS : S.Fits) (hG : GeoOK S M G l r d₀ d₁ sh c) (hN : NodeOK N u w) {μ : ℝ} {m : Q}
    (hm : Mem S M 56 μ m) : Mem S M 56 (posR l r μ u) (G.pos S N m) := by
  have h := (hG.hl.add (Mem.down hS (by have := hS.wide; omega)
    (hG.gap.coefn (n:=1) (by simpa using hN.q)))).add hm
  have he : l+(r-l)*((1+u)/2)+μ = posR l r μ u := by unfold posR; ring
  rwa [he] at h

theorem sigQ_ok (hS : S.Fits) (hs : S.s = 56) (hG : GeoOK S M G l r d₀ d₁ sh c) (hN : NodeOK N u w)
    {μ : ℝ} {m : Q} (hm : Mem S M 56 μ m) :
    Mem S M 56 (sigR l r μ sh c G.coef.length u) (G.sig S N m) := by
  have hv : Mem S M 56 (argR l r μ u) (G.arg S N m) := by
    have h₁ := (hm.times' hS hs hG.ginv).times 2
    have h₂ : Mem S M 56 u ⟨N.u,0,0,0,0,1⟩ := Mem.const S M 56 (by simpa using hN.hu)
    have h₃ := h₁.add h₂
    have he : ((2:ℤ):ℝ)*(μ*(1/(r-l)))+u = argR l r μ u := by
      unfold argR
      push_cast
      ring
    rwa [he] at h₃
  unfold Geo.sig
  rw [Q.force_eq]
  have h₁ := poly_ok hS hs hv hG.coef 0 (A:=unitQ) (by simpa [chebR] using unitQ_ok S M)
    (by simpa [chebR] using hv) (zeroQ_ok S M 56)
  rw [zero_add] at h₁
  exact (h₁.add hG.shift).tidy hS

theorem logW_ok (hS : S.Fits) (hs : S.s = 56) {x : ℝ} {X : Q} (hx : Mem S M 56 x X) :
    Mem S M 56 (-0.02*x^2) (S.logW X) := by
  have h := (hx.times' hS hs hx).near56 hS (c:=-0.02) (k:=twoPct) (by norm_num [twoPct,abs_le])
  have he : x*x*(-0.02) = -0.02*x^2 := by ring
  rwa [he] at h

theorem weight_ok (hS : S.Fits) (hG : GeoOK S M G l r d₀ d₁ sh c) (hN : NodeOK N u w) :
    Mem S M 56 (((r+d₁)-(l+d₀))*(w/10)) (G.weight S N) := by
  have h := ((hG.gap.add hG.d1).sub hG.d0).near56 hS hN.hw
  have he : r-l+d₁-d₀ = (r+d₁)-(l+d₀) := by ring
  rwa [he] at h

/-! ### Moments of a cell -/
/-- `z, z p, z p^2, ...`. -/
def Shape.pows (S : Shape) (p : Q) : ℕ → Q → List Q
  | 0,_ => []
  | n+1,z => z.force fun z => z :: S.pows p n (S.mul z p)
theorem pows_ok (hS : S.Fits) (hs : S.s = 56) {x z : ℝ} {X Z : Q} (hx : Mem S M 56 x X) (n : ℕ)
    (hz : Mem S M 56 z Z) : HasL S M 56 (fun m => z*x^m) (S.pows X n Z) ∧
      (S.pows X n Z).length = n := by
  induction n generalizing z Z with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    unfold Shape.pows
    rw [Q.force_eq]
    have h := ih (hz.times' hS hs hx)
    refine ⟨⟨by simpa using hz,?_⟩,by rw [List.length_cons,h.2]⟩
    have he : (fun m => z*x^(m+1)) = fun m => z*x*x^m := by
      funext m
      rw [pow_succ]
      ring
    rw [he]
    exact h.1

theorem HasL.zip {e : ℕ} {x y : ℕ → ℝ} {A B : List Q} (hA : HasL S M e x A) (hB : HasL S M e y B) :
    HasL S M e (fun m => x m+y m) (List.zipWith Q.add A B) := by
  induction A generalizing x y B with
  | nil => simp [HasL]
  | cons P A ih =>
    cases B with
    | nil => simp [HasL]
    | cons R B => exact ⟨hA.1.add hB.1,ih hA.2 hB.2⟩
theorem HasL.tidy (hS : S.Fits) {x : ℕ → ℝ} {A : List Q} (hA : HasL S M 56 x A) :
    HasL S M 56 x (A.map S.tidy) := by
  induction A generalizing x with
  | nil => trivial
  | cons P A ih => exact ⟨hA.1.tidy hS,ih hA.2⟩

/-- Sum over the nodes of lists of packs. -/
def sumLists : List (List Q) → List Q → List Q
  | [],a => a
  | l::t,a => forceL (List.zipWith Q.add a l) fun a => sumLists t a
theorem sumLists_ok {n : ℕ} (t : List (List Q)) {x : ℕ → ℕ → ℝ}
    (h : ∀ k (hk : k < t.length), HasL S M 56 (x k) t[k] ∧ t[k].length = n) {y : ℕ → ℝ} {a : List Q}
    (ha : HasL S M 56 y a) (hn : a.length = n) :
    HasL S M 56 (fun m => y m+∑ k ∈ range t.length, x k m) (sumLists t a) ∧
      (sumLists t a).length = n := by
  induction t generalizing x y a with
  | nil => simpa [sumLists] using ⟨ha,hn⟩
  | cons l t ih =>
    unfold sumLists
    rw [forceL_eq]
    have h₀ := h 0 (by simp)
    have h₁ := ha.zip h₀.1
    have h₂ : (List.zipWith Q.add a l).length = n := by
      rw [List.length_zipWith,hn]
      have := h₀.2
      simp at this
      rw [this,Nat.min_self]
    have h₃ := ih (x:=fun k => x (k+1)) (fun k hk => by
      have := h (k+1) (by simpa using hk)
      simpa using this) h₁ h₂
    refine ⟨?_,h₃.2⟩
    have he : (fun m => y m+∑ k ∈ range (l::t).length, x k m) =
        fun m => y m+x 0 m+∑ k ∈ range t.length, x (k+1) m := by
      funext m
      rw [List.length_cons,sum_range_succ']
      ring
    rw [he]
    exact h₃.1

theorem Mem.linear {e : ℕ} {x : ℝ} {A : Q} (h : Mem S M e x A) (a : ℤ) :
    ∃ y, Mem S M e y ⟨a,A.b,0,A.w,0,0⟩ := by
  obtain ⟨y,hy⟩ := h.straight
  have h₁ := hy.move (A.a-a)
  refine ⟨y-((A.a-a:ℤ):ℝ)/2^e,?_⟩
  have he : A.straight.a-(A.a-a) = a := by simp [Q.straight]
  rw [he] at h₁
  exact h₁

end W19
