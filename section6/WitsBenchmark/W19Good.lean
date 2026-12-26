/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19Core

@[expose] public section

/-! The whole row: `rowEval` encloses the site coefficients, the column speeds and the cut ends. -/
namespace W19
open Finset
set_option autoImplicit false

theorem unit_close : |unitR*2^62-unitN| ≤ 1 := by
  have h₁ := Real.pi_gt_d20
  have h₂ := Real.pi_lt_d20
  have hs : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have ha : ((unitN:ℝ)-1)/2^62 ≤ unitR := by
    unfold unitR
    rw [le_inv_comm₀ (by norm_num [unitN]) hs,Real.sqrt_le_iff]
    refine ⟨by norm_num [unitN],?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left h₂.le (by norm_num)) ?_
    norm_num [unitN]
  have hb : unitR ≤ ((unitN:ℝ)+1)/2^62 := by
    unfold unitR
    rw [inv_le_comm₀ hs (by norm_num [unitN]),Real.le_sqrt' (by norm_num [unitN])]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁.le (by norm_num))
    norm_num [unitN]
  rw [div_le_iff₀ (by positivity)] at ha
  rw [le_div_iff₀ (by positivity)] at hb
  rw [abs_le]
  constructor <;> linarith

variable {P : Panel} {M : Marks P.S.L} {D : Data}

theorem rowEval_eq (P : Panel) (g : Seg) (j : ℤ) : rowEval P g j =
    let Y := (shiftRow P j).1
    let W := cellAt P g.win
    let Rw := centred P.S Y W.U
    let T := tiltT P.S Rw W.tau (moments P.S P.MS W Rw).1
    rowCore P g Y (shiftRow P j).2 T (g.near.map (srcAt P T Y)) := by
  unfold rowEval
  simp only [Q.force_eq,momentsF_eq,srcAtF_eq]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  cases hb : Nat.beq i g.win
  · rfl
  · have he : i = g.win := Nat.eq_of_beq_eq_true hb
    subst he
    rfl

/-- The real site factor of cell `i`: the coefficients of the series and its value. -/
noncomputable def siteK (D : Data) (y : ℝ) (i : ℕ) : ℝ := Real.exp (-((y-D.U i)^2/2))*unitR
noncomputable def siteV (D : Data) (y : ℝ) (i : ℕ) (β : ℝ) : ℝ :=
  siteK D y i*((((D.mean y-(y-D.U i))+β)*((y-D.U i)-β)+1)*Real.exp ((y-D.U i)*β))
noncomputable def priceV (D : Data) (y : ℝ) (f : ℕ) (e : Bool) : ℝ :=
  Real.exp (-((y-D.v f e)^2/2))*unitR*(D.mean y-(y-D.v f e))
noncomputable def gradV (D : Data) (y J : ℝ) (f : ℕ) (e : Bool) : ℝ :=
  priceV D y f e*((D.mean y-(y-D.v f e))*(y-D.v f e)/2+1)*J

structure RowGood (P : Panel) (M : Marks P.S.L) (D : Data) (g : Seg) (y J : ℝ) (o : RowOut) : Prop where
  site : Fam g.site.length o.site (fun a l => ∀ i, g.site[a]? = some i →
    Fam (P.MT+1) l (fun m q => Mem P.S M 56
      (siteC (siteK D y i) (y-D.U i) (D.mean y-(y-D.U i)) m) q))
  speed : Fam g.site.length o.speed (fun a l => ∀ i, g.site[a]? = some i →
    Fam P.U l (fun c q => Mem P.S M 56 (D.speed y J (cutAt P c) c i) q))
  rem : Fam g.site.length o.rem (fun a r => ∀ i, g.site[a]? = some i → ∀ b β : ℝ, 0 ≤ b →
    b*2^56 ≤ (cellAt P i).bz → |β| ≤ b → |siteV D y i β - ∑ m ∈ range (P.MT+1),
      siteC (siteK D y i) (y-D.U i) (D.mean y-(y-D.U i)) m*(4*β)^m| * 2^56 ≤ r)
  ends : Fam g.obs.length o.ends (fun a l => ∀ x, g.obs[a]? = some x →
    Mem P.S M 56 (priceV D y x.1 x.2) l.1 ∧
    Fam P.U l.2.1 (fun c q => Mem P.S M 56 (D.speed y J (cutAt P c) c (endAt x.1 x.2)) q) ∧
    Mem P.S M 56 (gradV D y J x.1 x.2) l.2.2)
  farSite : ∀ i < D.C, i ∉ g.site → ∀ β : ℝ, |β| *2^56 ≤ (cellAt P i).bz → ∀ c < P.U,
    |Real.exp (-(β^2/2))*siteV D y i β*D.speed y J (cutAt P c) c i| * 2^56 ≤ 1
  farPrice : ∀ c < P.U, ∀ e, (cutAt P c,e) ∉ g.obs → ∀ c' < P.U,
    |priceV D y (cutAt P c) e*D.speed y J (cutAt P c') c' (endAt (cutAt P c) e)| * 2^56 ≤ 1
  farGrad : ∀ c < P.U, ∀ e, (cutAt P c,e) ∉ g.obs → |gradV D y J (cutAt P c) e| * 2^56 ≤ 64

/-- Sum of magnitudes. -/
theorem mag_fold {α : Type*} (l : List α) (q : α → Q) (f : α → ℝ)
    (h : ∀ x ∈ l, |f x| *2^56 ≤ (q x).mag) (a : ℕ) :
    (a:ℝ) + (l.map fun x => |f x|).sum*2^56 ≤ ((l.foldl (fun n x => n+(q x).mag) a:ℕ):ℝ) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.foldl_cons]
    refine le_trans ?_ (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _)
    have := h x List.mem_cons_self
    push_cast
    linarith

theorem floor_two (n : ℕ) : (n:ℝ)+16 ≤ ((n/ONE+2:ℕ):ℝ)*2^56 := by
  have h := (Nat.lt_div_mul_add (a:=n) (b:=ONE) (by unfold ONE; positivity)).le
  have h₁ : (n:ℝ) ≤ ((n/ONE:ℕ):ℝ)*2^56+2^56 := by
    have : (n:ℝ) ≤ ((n/ONE:ℕ):ℝ)*((ONE:ℕ):ℝ)+((ONE:ℕ):ℝ) := by exact_mod_cast h
    rw [ONE_real] at this
    exact this
  push_cast
  nlinarith

theorem unit_small : 0 ≤ unitR ∧ unitR ≤ 0.4 := by
  have h := unit_close
  have h₁ := (abs_le.mp h).2
  refine ⟨by unfold unitR; positivity,?_⟩
  have h₂ : unitR*2^62 ≤ 0.4*2^62 := by
    refine le_trans (by linarith : unitR*2^62 ≤ unitN+1) ?_
    norm_num [unitN]
  exact le_of_mul_le_mul_right h₂ (by positivity)

/-- Bounds for the polynomial factors once the row passes its size tests. -/
theorem poly_diff {h d : ℝ} (hh : |h| ≤ 126) (hd : |d| ≤ 112) : |h-d| ≤ 238 :=
  (abs_sub _ _).trans (by linarith)
theorem poly_tilt {h d : ℝ} (hh : |h| ≤ 126) (hd : |d| ≤ 112) : |(h-d)*d+1| ≤ 27000 := by
  calc
    _ ≤ |(h-d)*d| + |(1:ℝ)| := abs_add_le _ _
    _ ≤ 238*112+1 := by
      rw [abs_mul,abs_one]
      exact add_le_add (mul_le_mul (poly_diff hh hd) hd (abs_nonneg _) (by norm_num)) le_rfl
    _ ≤ _ := by norm_num

/-- A Gaussian factor whose exponent passes the observation test. -/
theorem far_obs {n ρ : ℕ} (hn : 0 < n) {z : ℝ} (hρ : ((ρ*ρ:ℕ):ℝ) ≤ z^2*2^112)
    (h : lnTwo n*ONE ≤ ρ*ρ) : Real.exp (-(z^2/2))*2^56*n ≤ 1 := by
  refine tiny hn ?_
  have h₁ : ((lnTwo n*ONE:ℕ):ℝ) ≤ ((ρ*ρ:ℕ):ℝ) := by exact_mod_cast h
  have h₂ := h₁.trans hρ
  have hp : (0:ℝ) < 2^56 := by positivity
  have h₃ : (lnTwo n:ℝ)*2^56 ≤ (z^2*2^56)*2^56 := by
    have h₄ : ((lnTwo n*ONE:ℕ):ℝ) = (lnTwo n:ℝ)*2^56 := by rw [Nat.cast_mul,ONE_real]
    rw [h₄] at h₂
    calc
      _ ≤ _ := h₂
      _ = _ := by ring
  have h₅ := le_of_mul_le_mul_right h₃ hp
  calc
    _ ≤ _ := h₅
    _ = _ := by ring

structure SegOK (P : Panel) (D : Data) (g : Seg) : Prop where
  near : g.near.Nodup
  src : g.src.Nodup
  nearC : ∀ i ∈ g.near, i < D.C
  siteC : ∀ i ∈ g.site, i < D.C
  win : g.win < D.C
  obs : ∀ x ∈ g.obs, ∃ c < P.U, cutAt P c = x.1

theorem segOK_ok (hP : PanelOK P M D) {g : Seg} (h : segOK P g = true) : SegOK P D g := by
  unfold segOK at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  refine ⟨h₁,h₂,fun i hi => ?_,fun i hi => ?_,?_,fun x hx => ?_⟩
  · exact hP.len ▸ Nat.blt_eq.mp (h₃ i hi)
  · exact hP.len ▸ Nat.blt_eq.mp (h₄ i hi)
  · exact hP.len ▸ Nat.blt_eq.mp h₅
  · obtain ⟨c,hc,he⟩ := h₆ x hx
    exact ⟨c,hc,Nat.eq_of_beq_eq_true he⟩

structure FarOK (P : Panel) (D : Data) (g : Seg) (Y J T hw : Q) (v s : ℕ) : Prop where
  y : Y.mag ≤ 60*ONE
  j : J.mag ≤ 2*ONE
  w : hw.mag ≤ 20*ONE
  source : FarSrc P D g Y T (50000*v)
  site : ∀ i < D.C, i ∉ g.site → lnTwo (50000*s)*ONE ≤
    gapN Y (cellAt P i).U (cellAt P i).bz*gapN Y (cellAt P i).U (cellAt P i).bz
  obs : ∀ c < P.U, ∀ e, (cutAt P c,e) ∉ g.obs → lnTwo (50000*s)*ONE ≤
    gapN Y (knotAt P (cutAt P c) e).u 0*gapN Y (knotAt P (cutAt P c) e).u 0

theorem farOK_ok (hP : PanelOK P M D) {g : Seg} {Y J T hw V : Q} {s : ℕ}
    (h : farOK P g Y J T hw V s = true) : FarOK P D g Y J T hw ((V.mag/ONE+1)*4) s := by
  unfold farOK at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    List.contains_iff_mem,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  have hb : ∀ e : Bool, e ∈ [false,true] := fun e => by cases e <;> simp
  refine ⟨h₁,h₂,h₃,⟨fun i hi hn => ?_,fun c hc e hn => ?_⟩,fun i hi hn => ?_,fun c hc e hn => ?_⟩
  · have := ((h₄ i (hP.len.symm ▸ hi)).1).resolve_left hn
    push_cast at this ⊢
    exact this
  · have := ((h₅ c hc e (hb e)).1).resolve_left hn
    push_cast at this ⊢
    exact this
  · exact ((h₄ i (hP.len.symm ▸ hi)).2).resolve_left hn
  · exact ((h₅ c hc e (hb e)).2).resolve_left hn

end W19
