/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BaseTS30_M
public import WitsBenchmark.W19Row

@[expose] public section

/-! What a successful test of a cell says about the real cell. -/
namespace W19
open Finset
set_option autoImplicit false

theorem Mem.cap {S : Shape} {M : Marks S.L} {x : ℝ} {A : Q} {c : ℕ} (h : Mem S M 56 x A)
    (hc : A.mag ≤ c*ONE) : |x| ≤ c := by
  have h₁ := h.abs
  have h₂ : (A.mag:ℝ) ≤ c*2^56 := by
    have : (A.mag:ℝ) ≤ ((c*ONE:ℕ):ℝ) := by exact_mod_cast hc
    rwa [Nat.cast_mul,ONE_real] at this
  exact le_of_mul_le_mul_right (h₁.trans h₂) (by positivity)

namespace Table
section real
variable (T : Table) (p : Point) (nu nw : ℕ → ℝ)
noncomputable section
def leftR (i : ℕ) : ℝ := T.cutR p i+T.velR p i
def rightR (i : ℕ) : ℝ := T.cutR p (i+1)+T.velR p (i+1)
def dispR (i : ℕ) (u : ℝ) : ℝ := mixR (T.velR p i) (T.velR p (i+1)) u
def placeR (i : ℕ) (u : ℝ) : ℝ := posR (T.cutR p i) (T.cutR p (i+1)) (T.dispR p i u) u
/-- Mass of a node, without the normal constant. -/
def massR (i k : ℕ) : ℝ := (T.rightR p i-T.leftR p i)*(nw k/10)*Real.exp (-0.02*T.placeR p i (nu k)^2)
def nodeR (i k : ℕ) : ℝ := T.signalR p i (T.dispR p i (nu k)) (nu k)
/-- Displacement of the observed node. -/
def movedR (i : ℕ) (N : Node) : ℝ := (T.travel i N:ℝ)/2^56*p.z (T.n+1)+(T.skew:ℝ)/2^56*p.z T.n
end
end real

/-- The real cell `i` is described by entry `i` of the panel, with centre `U` and logarithm `τ`. -/
structure CellFacts (T : Table) (p : Point) (nu nw : ℕ → ℝ) (P : Panel) (M : Marks P.S.L) (i : ℕ)
    (U τ : ℝ) : Prop where
  cell : CellOK P.S M P.MS (cellAt P i) U τ
    (fun k => T.massR p nu nw i k*Real.exp (-((T.nodeR p nu i k-U)^2/2)-τ)) (fun k => T.nodeR p nu i k-U)
  ord : T.leftR p i < T.rightR p i
  ne : T.cutR p (i+1)-T.cutR p i ≠ 0
  top : ∑ k : Fin 48, T.massR p nu nw i k ≤ 2*Real.exp (((cellAt P i).lx:ℝ)/2^56)
  node : ∀ k : Fin 48, |T.nodeR p nu i k| ≤ 46
  centre : |U| ≤ 46
  reach : (cellAt P i).bz ≤ 6*ONE
  loL : Mem P.S M 56 (-0.02*T.leftR p i^2) (P.lo.getD i ⟨zeroQ,zeroQ,0⟩).L
  loU : Mem P.S M 56 (T.signalR p i (T.velR p i) (-1)) (P.lo.getD i ⟨zeroQ,zeroQ,0⟩).u
  loB : |T.signalR p i (T.velR p i) (-1)| ≤ 46
  loT : -0.02*T.leftR p i^2*2^56 ≤ (P.lo.getD i ⟨zeroQ,zeroQ,0⟩).lx
  hiL : Mem P.S M 56 (-0.02*T.rightR p i^2) (P.hi.getD i ⟨zeroQ,zeroQ,0⟩).L
  hiU : Mem P.S M 56 (T.signalR p i (T.velR p (i+1)) 1) (P.hi.getD i ⟨zeroQ,zeroQ,0⟩).u
  hiB : |T.signalR p i (T.velR p (i+1)) 1| ≤ 46
  hiT : -0.02*T.rightR p i^2*2^56 ≤ (P.hi.getD i ⟨zeroQ,zeroQ,0⟩).lx
  /-- The signal of an observed node whose displacement is the last axis times its bound. -/
  site : ∀ k (hk : k < T.nodes.length), let N := T.nodes[k]
    Mem P.S M 56 (T.signalR p i (T.movedR p i N) (nu k)-U)
      (T.site P.S (T.geo P.S (T.chebs P.S) i) i (cellAt P i).U N) ∧
    |T.signalR p i (T.movedR p i N) (nu k)-U| *2^56 ≤ (cellAt P i).bz

variable {S : Shape} {T : Table} {p : Point} {R : Ruler (T.n+2) S.L}

theorem loNode_ok : NodeOK loNode (-1) 0 := by
  constructor <;> norm_num [loNode]
theorem hiNode_ok : NodeOK hiNode 1 0 := by
  constructor <;> norm_num [hiNode]

/-- The knot of an end node. -/
theorem knot_ok (hS : S.Fits) (hs : S.s = 56) {hp : p.OK T} {i : ℕ}
    (hG : GeoOK S (marks R hp) (T.geo S (T.chebs S) i) (T.cutR p i) (T.cutR p (i+1)) (T.velR p i)
      (T.velR p (i+1)) (T.shiftR p i) (T.coefR p i)) {N : Node} {u w : ℝ} (hN : NodeOK N u w) :
    let K := (T.geo S (T.chebs S) i).knot S N
    Mem S (marks R hp) 56 (-0.02*T.placeR p i u^2) K.L ∧
    Mem S (marks R hp) 56 (T.signalR p i (T.dispR p i u) u) K.u ∧
    -0.02*T.placeR p i u^2*2^56 ≤ (K.lx:ℝ) := by
  intro K
  have hm := mix_ok hS hG hN
  have h₁ := (logW_ok hS hs (pos_ok hS hG hN hm)).tidy hS
  have h₂ := signal_ok hS hs hG hN hm
  set X := S.tidy (S.logW ((T.geo S (T.chebs S) i).pos S N ((T.geo S (T.chebs S) i).mix S N))) with hX
  have hK : K = ⟨X,(T.geo S (T.chebs S) i).sig S N ((T.geo S (T.chebs S) i).mix S N),X.a+X.dev⟩ := by
    simp only [K,Geo.knot,Q.force_eq,hX]
  rw [hK]
  refine ⟨h₁,h₂,?_⟩
  have h₃ := (abs_le.mp h₁.dev).2
  change -0.02*posR _ _ (mixR _ _ u) u^2*2^56 ≤ _
  push_cast
  linarith

theorem dispR_lo (T : Table) (p : Point) (i : ℕ) : T.dispR p i (-1) = T.velR p i := by
  unfold dispR mixR
  ring
theorem dispR_hi (T : Table) (p : Point) (i : ℕ) : T.dispR p i 1 = T.velR p (i+1) := by
  unfold dispR mixR
  ring
theorem placeR_lo (T : Table) (p : Point) (i : ℕ) : T.placeR p i (-1) = T.leftR p i := by
  unfold placeR posR leftR
  rw [dispR_lo]
  ring
theorem placeR_hi (T : Table) (p : Point) (i : ℕ) : T.placeR p i 1 = T.rightR p i := by
  unfold placeR posR rightR
  rw [dispR_hi]
  ring

/-- Weights, logarithms and signals of all nodes. -/
theorem nodes_ok (hS : S.Fits) (hs : S.s = 56) {hp : p.OK T} {i : ℕ}
    (hG : GeoOK S (marks R hp) (T.geo S (T.chebs S) i) (T.cutR p i) (T.cutR p (i+1)) (T.velR p i)
      (T.velR p (i+1)) (T.shiftR p i) (T.coefR p i)) {nu nw : ℕ → ℝ}
    (hN : Fam 48 T.nodes fun k N => NodeOK N (nu k) (nw k)) :
    Fam 48 ((T.geo S (T.chebs S) i).nodes S T.nodes) fun k n =>
      Mem S (marks R hp) 56 ((T.rightR p i-T.leftR p i)*(nw k/10)) n.1 ∧
      Mem S (marks R hp) 56 (-0.02*T.placeR p i (nu k)^2) n.2.1 ∧
      Mem S (marks R hp) 56 (T.nodeR p nu i k) n.2.2 := by
  refine hN.map _ fun k N _ h => ?_
  simp only [Q.force_eq]
  have hm := mix_ok hS hG h
  exact ⟨weight_ok hS hG h,(logW_ok hS hs (pos_ok hS hG h hm)).tidy hS,signal_ok hS hs hG h hm⟩

/-- The sum of the masses, from the zeroth moment. -/
theorem mass_top {M : Marks S.L} {MS : ℕ} {C : Cell} {U τ : ℝ} {W β : Fin 48 → ℝ}
    (h : CellOK S M MS C U τ (fun k => W k*Real.exp (-(β k^2/2)-τ)) β)
    (hc : C.w0*expU (excess C) ≤ 2^117) :
    ∑ k, W k ≤ 2*Real.exp ((C.lx:ℝ)/2^56) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have h₁ : ∀ k, W k ≤ W k*Real.exp (-(β k^2/2)-τ)*Real.exp ((excess C:ℝ)/2^56+(C.lx:ℝ)/2^56) := by
    intro k
    have h₂ : β k^2/2+τ ≤ (excess C:ℝ)/2^56+(C.lx:ℝ)/2^56 := by
      rw [←add_div,le_div_iff₀ hp]
      have h₃ := h.b k
      have h₄ := (abs_le.mp h.tau.dev).2
      have h₅ : (C.b:ℝ)*C.b/2^57 ≤ ((C.b*C.b/2^57:ℕ):ℝ)+1 := by
        have h := (Nat.lt_div_mul_add (a:=C.b*C.b) (b:=2^57) (by positivity)).le
        rw [div_le_iff₀ (by positivity)]
        have : ((C.b*C.b:ℕ):ℝ) ≤ ((C.b*C.b/2^57:ℕ):ℝ)*((2^57:ℕ):ℝ)+((2^57:ℕ):ℝ) := by exact_mod_cast h
        rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at this
        linarith
      have h₆ : (C.tau.a:ℝ)+C.tau.dev-C.lx ≤ ((C.tau.a+C.tau.dev-C.lx).toNat:ℝ) := by
        have : (C.tau.a+C.tau.dev-C.lx:ℤ) ≤ ((C.tau.a+C.tau.dev-C.lx).toNat:ℤ) := Int.self_le_toNat _
        exact_mod_cast this
      have h₇ : β k^2*2^112 ≤ (C.b:ℝ)*C.b := by
        have : (|β k| *2^56)*(|β k| *2^56) ≤ (C.b:ℝ)*C.b :=
          mul_le_mul h₃ h₃ (by positivity) (Nat.cast_nonneg _)
        have h₈ : (|β k| *2^56)*(|β k| *2^56) = β k^2*2^112 := by
          rw [←sq_abs (β k)]
          ring
        rwa [h₈] at this
      have h₉ : (excess C:ℝ) = ((C.b*C.b/2^57:ℕ):ℝ)+1+((C.tau.a+C.tau.dev-C.lx).toNat:ℝ) := by
        unfold excess
        push_cast
        ring
      rw [h₉]
      have : β k^2/2*2^56 ≤ (C.b:ℝ)*C.b/2^57 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    have h₃ : Real.exp (-(β k^2/2)-τ)*Real.exp (β k^2/2+τ) = 1 := by
      rw [←Real.exp_add]
      simp
    have h₄ := h.pos k
    calc
      W k = W k*Real.exp (-(β k^2/2)-τ)*Real.exp (β k^2/2+τ) := by rw [mul_assoc,h₃,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) h₄
  refine (sum_le_sum fun k _ => h₁ k).trans ?_
  rw [←sum_mul,Real.exp_add,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h₂ := h.w0
  have h₃ : Real.exp ((excess C:ℝ)/2^56)*2^60 ≤ expU (excess C) :=
    expU_ok (le_of_eq (div_mul_cancel₀ _ hp.ne'))
  have h₄ : (C.w0:ℝ)*expU (excess C) ≤ 2^117 := by exact_mod_cast hc
  have h₅ : (∑ k, W k*Real.exp (-(β k^2/2)-τ))*2^56*(Real.exp ((excess C:ℝ)/2^56)*2^60) ≤
      C.w0*expU (excess C) :=
    mul_le_mul h₂ h₃ (by positivity) (Nat.cast_nonneg _)
  have h₆ : (0:ℝ) < 2^116 := by positivity
  refine le_of_mul_le_mul_right ?_ h₆
  calc
    _ = (∑ k, W k*Real.exp (-(β k^2/2)-τ))*2^56*(Real.exp ((excess C:ℝ)/2^56)*2^60) := by ring
    _ ≤ 2^117 := h₅.trans h₄
    _ = _ := by norm_num

theorem cell_eq (T : Table) (S : Shape) (MS : ℕ) (G : Geo) (i : ℕ) (P : List (Q × Q × Q)) :
    T.cell S MS G i P = mkCell S MS (midZ P) (topZ P) (weights P (topZ P))
      (T.siteMax S G i (centre (midZ P) P)) P := by
  simp only [cell,seqZ_eq,seqN_eq,Q.force_eq,forceN_eq]
theorem mkCell_parts (S : Shape) (MS : ℕ) (um m₀ : ℤ) (ws : List ℕ) (bz : ℕ) (P : List (Q × Q × Q)) :
    (mkCell S MS um m₀ ws bz P).U = centre um P ∧ (mkCell S MS um m₀ ws bz P).bz = bz := by
  unfold mkCell
  simp only [Q.force_eq,forceL_eq]
  exact ⟨rfl,trivial⟩

theorem cellOK_ok {P : Panel} {R : Ruler (T.n+2) P.S.L} (hS : P.S.Fits) (hs : P.S.s = 56)
    (hR : T.Axes P.S R) (hp : p.OK T) {nu nw : ℕ → ℝ}
    (hN : Fam 48 T.nodes fun k N => NodeOK N (nu k) (nw k)) (hw : ∀ k, 0 ≤ nw k) {i : ℕ}
    (h₀ : (T.cutOf i).length ≤ T.deg) (h₁ : (T.cutOf (i+1)).length ≤ T.deg)
    (h₂ : ∀ l ∈ T.cellOf i, l.length ≤ T.deg) (hc : T.cellOK P i = true) :
    ∃ U τ, CellFacts T p nu nw P (marks R hp) i U τ := by
  unfold cellOK at hc
  simp only [forceL_eq,geoK_eq,Q.force_eq,forceP_eq,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,boundOK,Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c₁,c₂⟩,c₃⟩,c₄⟩,c₅⟩,c₆⟩,⟨⟨c₇,c₈⟩,c₉⟩⟩,c₁₀,c₁₁⟩ := hc
  have hG := geo_ok hS hs hR hp i h₀ h₁ h₂ c₁
  have hP := nodes_ok hS hs hG hN
  have hmove := ((hG.gap.add hG.d1).sub hG.d0)
  have hord : T.leftR p i < T.rightR p i := by
    have h₃ := (abs_le.mp hmove.dev).1
    generalize ((T.geo P.S (T.chebs P.S) i).gap.add (T.geo P.S (T.chebs P.S) i).d1).sub
      (T.geo P.S (T.chebs P.S) i).d0 = g at h₃ c₂
    have h₄ : (g.dev:ℝ) < (g.a:ℝ) := by exact_mod_cast c₂
    have h₅ : 0 < (T.cutR p (i+1)-T.cutR p i+T.velR p (i+1)-T.velR p i)*2^56 := by linarith
    have h₆ : 0 < T.cutR p (i+1)-T.cutR p i+T.velR p (i+1)-T.velR p i :=
      (mul_pos_iff_of_pos_right (by positivity : (0:ℝ) < 2^56)).mp h₅
    unfold leftR rightR
    linarith
  have hC := (Cell.same_eq c₁₁).symm
  rw [cell_eq] at hC
  have hgap : 0 ≤ T.rightR p i-T.leftR p i := by linarith
  obtain ⟨U,τ,-,-,hU⟩ := mkCell_ok (MS:=P.MS)
    (bz:=T.siteMax P.S (T.geo P.S (T.chebs P.S) i) i
      (centre (midZ ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes)) ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes)))
    (um:=midZ ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes))
    (m₀:=topZ ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes))
    (ws:=weights ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes) (topZ ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes)))
    hS hs hP (fun k => mul_nonneg hgap (div_nonneg (hw k) (by norm_num)))
  have hparts := mkCell_parts P.S P.MS (midZ ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes))
    (topZ ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes))
    (weights ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes) (topZ ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes)))
    (T.siteMax P.S (T.geo P.S (T.chebs P.S) i) i
      (centre (midZ ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes)) ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes)))
    ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes)
  rw [←hC] at hU hparts
  have hlo := knot_ok hS hs hG loNode_ok
  have hhi := knot_ok hS hs hG hiNode_ok
  rw [Knot.same_eq c₃,placeR_lo,dispR_lo] at hlo
  rw [Knot.same_eq c₄,placeR_hi,dispR_hi] at hhi
  refine ⟨U,τ,?_⟩
  refine ⟨hU,hord,hG.ne,mass_top hU c₉,?_,by exact_mod_cast hU.U.cap c₇,c₈,hlo.1,hlo.2.1,
    by exact_mod_cast hlo.2.1.cap c₅,hlo.2.2,hhi.1,hhi.2.1,by exact_mod_cast hhi.2.1.cap c₆,hhi.2.2,?_⟩
  · intro k
    have hk : (k:ℕ) < ((T.geo P.S (T.chebs P.S) i).nodes P.S T.nodes).length := by rw [hP.1]; exact k.isLt
    exact_mod_cast (hP.2 k hk).2.2.cap (c₁₀ _ (List.getElem_mem hk))
  · intro k hk N
    have h₃ : Mem P.S (marks R hp) 56 (T.movedR p i N)
        ((T.axis P.S (T.n+1) (T.travel i N)).add (T.axis P.S T.n T.skew)) := by
      refine (axis_mem hR hp (by omega) ?_).add (axis_mem hR hp (by omega) ?_) <;>
        rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^56 ≠ 0)] <;> simp
    have h₄ := ((signal_ok hS hs hG (hN.2 k hk) h₃).sub hU.U).tidy hS
    have h₅ : T.site P.S (T.geo P.S (T.chebs P.S) i) i (cellAt P i).U N =
        P.S.tidy (((T.geo P.S (T.chebs P.S) i).sig P.S N ((T.axis P.S (T.n+1) (T.travel i N)).add
          (T.axis P.S T.n T.skew))).sub (cellAt P i).U) := by
      simp only [site,Q.force_eq]
    rw [h₅]
    refine ⟨h₄,h₄.abs.trans ?_⟩
    rw [←h₅]
    have h₆ := (maxN_ge (fun N => (T.site P.S (T.geo P.S (T.chebs P.S) i) i (cellAt P i).U N).mag)
      T.nodes 0).2 N (List.getElem_mem hk)
    rw [hparts.2,←hparts.1]
    exact_mod_cast h₆
end Table
end W19
