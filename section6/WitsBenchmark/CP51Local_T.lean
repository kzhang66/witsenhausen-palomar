/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP49Eight_T
public import WitsBenchmark.CP48FinalPrior_T
public import WitsBenchmark.CP51Cell_T
public import WitsBenchmark.V13EndFlowLinearity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
variable {m n : ℕ}
structure Grid (C : Fin (m+1) → V13.Flow.Cell) (sel : Fin n → Fin m)
    (c v : Fin n → ℝ) : Prop where
  join : V13.Flow.Joined C
  ordered : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, V13.Flow.left (C i) a < V13.Flow.right (C i) a
  smooth : ∀ i, ContDiff ℝ 1 (C i).u
  injective : Function.Injective sel
  pin : ∀ k, (∀ i, sel i ≠ k) → (C k.succ).vl = 0
  base : ∀ i, (C (sel i).succ).l = c i
  dir : ∀ i, (C (sel i).succ).vl = v i

def longSel : Fin 11 → Fin 12 := ![0,1,2,3,4,5,7,8,9,10,11]

def localCuts (θ : ℝ) (i : Fin 11) := refcut θ (Rows.Thirteen.free i)

end Wits.Gaussian.V14.Outer.Debit.Moving
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open MovingPanels
set_option maxHeartbeats 115000000
set_option maxRecDepth 48000
set_option Elab.async false

def component (P : Panel) (i j : ℕ) := MovingPanels.get P.lifts i j
def qentry {m n : ℕ} (P : Panel) (i : Fin m) (j : Fin n) : ℝ :=
  (component P i.val j.val:ℝ)/MovingPanels.D

theorem local_register : ∀ i : Fin 13, ∀ j : Fin 11,
    component panel_local_0 i.val j.val * 2^105 =
      Lift.matrix i j * MovingPanels.D := by decide +kernel

theorem extraction {m n : ℕ} (P : Panel) (i : Fin m) (j : Fin n)
    {A : ℤ} {d : ℕ} (h : component P i.val j.val * 2^d = A * MovingPanels.D) :
    qentry P i j = (A : ℝ)/2^d := by
  rw [qentry,div_eq_div_iff D_positive.ne' (by positivity)]
  exact_mod_cast h

theorem local_shift (i : Fin 13) (v : Fin 11 → ℝ) :
    Lift.shift v i = ∑ j, qentry panel_local_0 i j * v j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extraction _ _ _ (local_register i j),div_mul_eq_mul_div]

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open V13.Flow
set_option maxRecDepth 24000
set_option maxHeartbeats 10500000
set_option Elab.async false
variable {m n : ℕ} {f : ℝ → ℝ}

/- Generalization of V14BridgeMatrixPair to any number of cells,
   free cuts, and any continuous source density. -/
def mix (U : Fin n → V13.Flow.Rows m) (w : Fin n → ℝ) (i : Fin (m+1)) (x : ℝ) :=
  ∑ k, U k i x * w k

theorem mix_cont {U : Fin n → V13.Flow.Rows m} (hu : ∀ k i, Continuous (U k i)) (w : Fin n → ℝ)
    (i : Fin (m+1)) : Continuous (mix U w i) :=
  continuous_finsetSum _ fun k _ => (hu k i).mul continuous_const

theorem pairing_left (hf : Continuous f) {U : Fin n → V13.Flow.Rows m} {P : V13.Flow.Rows m}
    (C : Fin (m+1) → Cell) (t : ℝ) (w : Fin n → ℝ)
    (hu : ∀ k i, Continuous (U k i)) (hp : ∀ i, Continuous (P i)) :
    pairing (n:=m) C f t (mix U w) P =
    ∑ k, pairing (n:=m) C f t (U k) P * w k := by
  simp only [pairing,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let F (k : Fin n) (x : ℝ) := (U k i x*P i x*f x)*w k
  have he (x : ℝ) : mix U w i x * P i x * f x = ∑ k, F k x := by
    rw [mix,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by dsimp only [F];ring
  have hi (k : Fin n) (_ : k ∈ Finset.univ) :
      IntervalIntegrable (F k) volume (left (C i) t) (right (C i) t) :=
    ((((hu k i).mul (hp i)).mul hf).mul continuous_const).intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum hi]
  exact Finset.sum_congr rfl fun k _ => by dsimp only [F];rw [intervalIntegral.integral_mul_const]

theorem pairing_flip (f : ℝ → ℝ) (C : Fin (m+1) → Cell) (t : ℝ) (U P : V13.Flow.Rows m) :
    pairing (n:=m) C f t U P = pairing (n:=m) C f t P U := by
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun x _ => ?_
  try dsimp only
  rw [mul_comm (U i x) (P i x)]

theorem pairing_both (hf : Continuous f) {U P : Fin n → V13.Flow.Rows m} (C : Fin (m+1) → Cell) (t : ℝ)
    (w : Fin n → ℝ) (hu : ∀ k i, Continuous (U k i)) (hp : ∀ k i, Continuous (P k i)) :
    pairing (n:=m) C f t (mix U w) (mix P w) =
    MovingPanels.form (fun k l => pairing (n:=m) C f t (U k) (P l)) w := by
  rw [pairing_left hf C t w hu (mix_cont hp w),MovingPanels.form]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairing_flip f,pairing_left hf C t w hp (hu k),Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pairing_flip f]
  ring

theorem sum_columns {E : Type} [AddCommMonoid E] [Module ℝ E] (u : Fin n → E)
    (x : Fin n → ℝ) (g : E → ℝ)
    (h : ∀ w v : E, ∀ a b : ℝ, g (a • w + b • v) = a*g w + b*g v) :
    g (∑ j, x j • u j) = ∑ j, g (u j) * x j := by
  let G : E →ₗ[ℝ] ℝ :=
    { toFun := g
      map_add' := fun w v => by simpa only [one_smul,one_mul] using h w v 1 1
      map_smul' := fun a w => by
        simpa only [zero_smul,add_zero,zero_mul,RingHom.id_apply,smul_eq_mul] using h w w a 0 }
  change G _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]; rfl

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open V13.Flow Central Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ}

def coord (l v : Fin n → ℝ) (j : Fin n) := l j*v j

/-- Basis velocity in the scaled coordinates, evaluated while
    keeping the state, row partition, and posterior fixed. -/
def column (sel : Fin n → Fin m) (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (j : Fin n) : Direction m :=
  (fun i => A i j/l j, fun k => if sel j = k then 1/l j else 0)

theorem decompose (r : Grid C sel c v) (hl : ∀ j, 0 < l j)
    (hq : ∀ i, (C i).q = ∑ j, A i j*v j) :
    speed C = ∑ j, coord l v j • column sel A l j := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    funext i
    simp only [speed,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,column,coord,hq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn := (hl j).ne'
    field_simp
  rw [Prod.snd_sum]
  funext k
  simp only [speed,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,column,coord]
  by_cases h : ∃ j, sel j = k
  · obtain ⟨j,rfl⟩ := h
    rw [r.dir,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),if_pos rfl]
    · have hn := (hl j).ne'
      field_simp
    intro i _ hi
    rw [if_neg (fun he => hi (r.injective he)),mul_zero]
  have h' : ∀ j, sel j ≠ k := not_exists.mp h
  rw [r.pin k h']
  exact (Finset.sum_eq_zero (fun j _ => by rw [if_neg (h' j),mul_zero])).symm

def qcol (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (j : Fin n) (i : Fin (m+1))
    (_ : ℝ) := A i j/l j

def gcol (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (a : ℝ) (j : Fin n) :=
  slopeRate C (dens p) 0.04 a (column sel A l j)

def bcol (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (a : ℝ) (j : Fin n) :=
  jumpRate C (dens p) 0.04 a (column sel A l j)

theorem q_expand (C : Fin (m+1) → Cell) (hl : ∀ j, 0 < l j)
    (hq : ∀ i, (C i).q = ∑ j, A i j*v j) :
    fieldQ C = mix (qcol A l) (coord l v) := by
  funext i x
  rw [fieldQ,hq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [qcol,coord,←mul_assoc,div_mul_cancel₀ _ (hl j).ne']

theorem g_expand (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j*v j) :
    gfield C (dens p) 0.04 a = mix (gcol p C sel A l a) (coord l v) := by
  funext i x
  rw [gfield,← (same_rates C (dens p) 0.04 a i x).1,decompose r hl hq]
  exact sum_columns _ _ (fun w => slopeRate C (dens p) 0.04 a w i x) fun w u b d =>
    (row_linear r.join (continuous_dens hp) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
      (r.ordered a ha) r.smooth 0.04 w u b d i x).1

theorem b_expand (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j*v j) (k : Fin m) :
    bCut C (dens p) 0.04 a k = ∑ j, bcol p C sel A l a j k * coord l v j := by
  rw [← same_jump C (dens p) 0.04 a k,decompose r hl hq]
  exact sum_columns _ _ (fun w => jumpRate C (dens p) 0.04 a w k) fun w u b d =>
    jump_linear r.join (continuous_dens hp) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
      (r.ordered a ha) r.smooth 0.04 w u b d k

theorem gcol_cont (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (j : Fin n) (i : Fin (m+1)) :
    Continuous (gcol p C sel A l a j i) := by
  let w := column sel A l j
  have he : gcol p C sel A l a j i = gfield (rebase C a w) (dens p) 0.04 0 i := by
    funext x
    unfold gcol slopeRate gfield
    rw [shift_D (linked r.join a w)]
    rw [(rate_rows r.join (dens p) a w i (val (C i) a x)).1]
    rfl
  rw [he]
  exact rate_cont (linked r.join a w) (continuous_dens hp)
    (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos) (rebase_order (r.ordered a ha) w)
    (rebase_smooth r.smooth a w) 0.04 i

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters MovingPanels
set_option maxHeartbeats 11800000
set_option maxRecDepth 25000
set_option Elab.async false
variable {n : ℕ} {P : Panel} {F G : Fin n → Fin n → ℝ}

def center (P : Panel) (i j : Fin n) := (MovingPanels.signed P i.val j.val:ℝ)/MovingPanels.D
def err (P : Panel) (i j : Fin n) := (MovingPanels.rad P i.val j.val:ℝ)/MovingPanels.D + 1e-25
def ceiling (P : Panel) (i j : Fin n) := (MovingPanels.gram P i.val j.val:ℝ)/MovingPanels.D + 1e-25

/-- The diagonal cut term in the signed center uses only its lower endpoint. -/
def LowerEntry (P : Panel) (F : Fin n → Fin n → ℝ) :=
  ∀ i j, center P i j - err P i j ≤ F i j ∧
    (i ≠ j → F i j ≤ center P i j + err P i j)

def UpperEntry (P : Panel) (G : Fin n → Fin n → ℝ) :=
  ∀ i j, |G i j| ≤ ceiling P i j

def avg (F : Fin n → Fin n → ℝ) (i j : Fin n) := (F i j + F j i)/2

theorem central_eq (P : Panel) (i j : Fin n) :
    MovingPanels.lower P i j =
      (if i = j then avg (center P) i j else
       -max (avg (center P) i j) (-(avg (center P) i j))) - avg (err P) i j := by
  have hd := D_positive
  unfold MovingPanels.lower MovingPanels.central avg center err
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte,Int.cast_sub,Int.cast_add]
    ring
  have h' : i.val ≠ j.val := fun he => h (Fin.ext he)
  simp only [h,h',↓reduceIte,Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_max]
  rw [show ∀ a b : ℝ, (a/(MovingPanels.D:ℝ)+b/MovingPanels.D)/2 =
      (a+b)/(2*MovingPanels.D) from fun a b => by ring]
  rw [←neg_div,max_div_div_right (by positivity : 0 ≤ 2*(MovingPanels.D:ℝ))]
  ring

theorem symmetric_form (F : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    form (avg F) x = form F x := by
  have h : (∑ i, ∑ j, F j i*x j*x i) = form F x := Finset.sum_comm
  calc
    _ = ((∑ i, ∑ j, F i j*x i*x j)+(∑ i, ∑ j, F j i*x j*x i))/2 := by
      rw [←Finset.sum_add_distrib,Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [←Finset.sum_add_distrib,Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold avg
      ring
    _ = _ := by rw [h]; unfold form; ring

theorem lower (h : LowerEntry P F) (x : Fin n → ℝ) :
    form (MovingPanels.lower P) (fun i => |x i|) ≤ form F x := by
  rw [←symmetric_form F x]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [central_eq,mul_assoc,mul_assoc,←abs_mul]
  rcases le_or_gt 0 (x i*x j) with hp|hp
  · rw [abs_of_nonneg hp]
    apply mul_le_mul_of_nonneg_right _ hp
    have he : (if i = j then avg (center P) i j else
       -max (avg (center P) i j) (-(avg (center P) i j))) ≤ avg (center P) i j := by
      split
      · exact le_rfl
      · exact neg_le.mp (le_max_right _ _)
    refine le_trans (sub_le_sub he le_rfl) ?_
    unfold avg
    linarith only [(h i j).1,(h j i).1]
  have hn : i ≠ j := by
    rintro rfl
    exact (not_lt_of_ge (mul_self_nonneg _)) hp
  rw [if_neg hn,abs_of_neg hp,mul_neg,←neg_mul]
  apply mul_le_mul_of_nonpos_right _ hp.le
  have hm := le_max_left (avg (center P) i j) (-(avg (center P) i j))
  unfold avg at hm ⊢
  linarith only [hm,(h i j).2 hn,(h j i).2 hn.symm]

theorem upper (h : UpperEntry P G) (x : Fin n → ℝ) :
    form G x ≤ form (MovingPanels.upper P) (fun i => |x i|) := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul,abs_mul]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((h i j).trans ?_) (abs_nonneg _)) (abs_nonneg _)
  unfold ceiling MovingPanels.upper MovingPanels.symmetric
  refine add_le_add ?_ le_rfl
  exact div_le_div_of_nonneg_right
    ((Int.cast_le (R:=ℝ)).mpr (le_max_left _ _)) D_positive.le

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open V13.Flow Central Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ}

def bulk (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (t a : ℝ) (i j : Fin n) :=
  pairing C (dens p) t (qcol A l i) (gcol p C sel A l a j)

def boundary (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (t a : ℝ) (i j : Fin n) :=
  dens p (left (C (sel i).succ) t) / l i * bcol p C sel A l a j (sel i)

def mixed (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (t a : ℝ) (i j : Fin n) :=
  bulk p C sel A l t a i j + boundary p C sel A l t a i j

def squares (p : Parameters) (C : Fin (m+1) → Cell) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (t a : ℝ) (i j : Fin n) :=
  pairing C (dens p) t (gcol p C sel A l a i) (gcol p C sel A l a j)

theorem cut_expand (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j*v j) (t : ℝ) :
    (∑ k : Fin m, atCut C (dens p) t k * bCut C (dens p) 0.04 a k) =
      MovingPanels.form (boundary p C sel A l t a) (coord l v) := by
  let w := fun k => atCut C (dens p) t k * bCut C (dens p) 0.04 a k
  have h : (∑ k, w k) = ∑ i, w (sel i) := by
    have hj : Set.InjOn sel (↑(Finset.univ : Finset (Fin n))) := fun _ _ _ _ h => r.injective h
    rw [← Finset.sum_image hj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hn => ?_
    have hz : (C k.succ).vl = 0 :=
      r.pin k (fun i he => hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩))
    simp only [w,atCut,hz,mul_zero,zero_mul]
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  unfold w
  rw [atCut,r.dir,b_expand hp r ha hl hq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn := (hl i).ne'
  unfold boundary coord
  field_simp

theorem mixed_eq (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j*v j) (t : ℝ) :
    gram C (dens p) 0.04 t a = MovingPanels.form (mixed p C sel A l t a) (coord l v) := by
  rw [gram,q_expand C hl hq,g_expand hp r ha hl hq,
    pairing_both (U:=qcol A l) (continuous_dens hp) C t (coord l v)
      (fun _ _ => continuous_const) (gcol_cont hp r ha A l),cut_expand hp r ha hl hq]
  simp only [MovingPanels.form,mixed,bulk,add_mul,Finset.sum_add_distrib]

theorem square_eq (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j*v j)
    (ht : t ∈ Icc (0:ℝ) 1) :
    fieldNorm C (dens p) t (gfield C (dens p) 0.04 a)^2 =
      MovingPanels.form (squares p C sel A l t a) (coord l v) := by
  rw [fieldNorm,Real.sq_sqrt (nonnegative_pair (f:=dens p) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
    (r.ordered t ht) _),g_expand hp r ha hl hq]
  exact pairing_both (continuous_dens hp) C t _ (gcol_cont hp r ha A l) (gcol_cont hp r ha A l)

/-- Signed-center and absolute Gram inclusions for the exact scaled columns.
    All times, including the two independent cell partitions, are explicit. -/
def Entries (p : Parameters) (P : MovingPanels.Panel) (l : Fin n → ℝ) (sel : Fin n → Fin m)
    (C : Fin (m+1) → Cell) :=
  (∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1,
    LowerEntry P (mixed p C sel (Zone.qentry P) l t a)) ∧
  (∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1,
    UpperEntry P (squares p C sel (Zone.qentry P) l t a))

variable {P : MovingPanels.Panel}

theorem coords (hl : ∀ j, 0 < l j) (v : Fin n → ℝ) :
    MovingPanels.magnitude l v = fun j => |coord l v j| := by
  funext j
  rw [MovingPanels.magnitude,coord,abs_mul,abs_of_pos (hl j)]

theorem both (hp : p.σ = 5) (r : Grid C sel c v) (hl : ∀ j, 0 < l j)
    (hq : ∀ i, (C i).q = ∑ j, Zone.qentry P i j*v j) (h : Entries p P l sel C)
    (ht : t ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    MovingPanels.form (MovingPanels.lower P) (MovingPanels.magnitude l v) ≤
      gram C (dens p) 0.04 t a ∧
    fieldNorm C (dens p) t (gfield C (dens p) 0.04 a)^2 ≤
      MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l v) := by
  rw [mixed_eq hp r ha hl hq,square_eq hp r ha hl hq ht,coords hl]
  exact ⟨lower (h.1 t ht a ha) _,upper (h.2 t ht a ha) _⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000
set_option Elab.async false
open Central Parameters
variable {m n : ℕ} {θ : ℝ} {v : Fin n → ℝ}
    {C : Fin (m+1) → V13.Flow.Cell}

def Widths (C : Fin (m+1) → V13.Flow.Cell) :=
  ∀ i, (C i).r - (C i).l < 12.2 ∧
    ((C i).r - (C i).l > 6.5 ∨
      (3.5 < (C i).r - (C i).l ∧ (C i).vl = 0 ∧ (C i).vr = 0)) ∧
    |(C i).vl| ≤ 0.45 ∧ |(C i).vr| ≤ 0.45

theorem motion {s t : ℝ} (hs : |s| ≤ 0.45) (ht : t ∈ Icc (0:ℝ) 1) :
    |t*s| ≤ 0.45 := by
  rw [abs_mul,abs_of_nonneg ht.1]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht.2) hs

theorem Widths.moved (h : Widths C) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : Fin (m+1)) :
    V13.Flow.left (C i) t < V13.Flow.right (C i) t ∧
    V13.Flow.right (C i) t - V13.Flow.left (C i) t < 13.1 := by
  obtain ⟨hu,hl,ha,hb⟩ := h i
  obtain ⟨h₀,h₁⟩ := abs_le.mp (motion ha ht)
  obtain ⟨h₂,h₃⟩ := abs_le.mp (motion hb ht)
  unfold V13.Flow.left V13.Flow.right V13.Flow.cut
  rcases hl with he|⟨he,_,_⟩ <;> constructor <;> linarith only [hu,he,h₀,h₁,h₂,h₃]

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial
end
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ} {c : Cut → ℝ}

/-- Reconstruct the unscaled grid directly on the actual shifted cells. -/
theorem physical_grid (ht : |θ-phase| ≤ 0.00026) (hc : Moved c (refcut θ)) :
    Moving.Grid (state θ c) Moving.longSel (Moving.localCuts θ) (diffcut c θ) := by
  have hf : ∀ i : Fin 11, (Moving.longSel i).succ.castSucc = free i := by decide +kernel
  refine ⟨join hc,fun _ h => separated ht hc h,smooth_polynomial θ,?_,?_,?_,?_⟩
  · have h : ∀ i j, Moving.longSel i = Moving.longSel j → i = j := by decide +kernel
    exact fun i j => h i j
  · intro k hk
    have hpin : ∀ k : Fin 12, (∀ i, Moving.longSel i ≠ k) →
        displacement k.succ.castSucc = 0 := by decide +kernel
    change c k.succ.castSucc - refcut θ k.succ.castSucc = 0
    refine abs_nonpos_iff.mp ((hc.2.2 _).trans ?_)
    rw [Rows.coord,hpin k hk]
    norm_num
  · intro i
    change refcut θ (Moving.longSel i).succ.castSucc = refcut θ (free i)
    rw [hf]
  · intro i
    change c (Moving.longSel i).succ.castSucc-refcut θ (Moving.longSel i).succ.castSucc =
      c (free i)-refcut θ (free i)
    rw [hf]

theorem physical_velocity (θ : ℝ) (c : Cut → ℝ) (i : Cell) :
    (state θ c i).q =
      ∑ j : Fin 11, Moving.Zone.qentry panel_local_0 i j * diffcut c θ j :=
  Moving.Zone.local_shift i (diffcut c θ)

/-- The source-rule width assumptions hold on the whole displacement box.
    Neither of the two component tests needs a smaller velocity bound. -/
theorem physical_widths (ht : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ)) :
    Moving.Trial.Widths (state θ c) := by
  have hx := small_argument ht
  have chk : ∀ i : Cell, Outer.lower phaseB 7500 (-122000)
      (minus (cuts i.castSucc) (cuts i.succ)) = true := by decide +kernel
  intro i
  refine ⟨?_,Or.inl (lt_trans (by norm_num) (nominal_width hx i)),
    move_limit hc i.castSucc,move_limit hc i.succ⟩
  have e := lower13 hx (chk i)
  change location i.succ (argument θ) - location i.castSucc (argument θ) < 12.2
  unfold location
  norm_num at e
  linarith only [e]

theorem physical_coefficients (i : Cell) (j : Fin 11) :
    |Moving.Zone.qentry panel_local_0 i j / lam j| ≤ 1e19 := by
  have chk : ∀ a : Cell, ∀ b : Fin 11,
      |Moving.Zone.component panel_local_0 a.val b.val| ≤ 10^19 * rawScale b := by
    decide +kernel
  rw [abs_div,abs_of_pos (lam_pos j),div_le_iff₀ (lam_pos j),Moving.Zone.qentry,lam,
      abs_div,abs_of_pos D_positive,←mul_div_assoc,div_le_div_iff_of_pos_right D_positive]
  have e := (Int.cast_le (R:=ℝ)).mpr (chk i j)
  norm_num at e ⊢
  exact e

/-- The true first matrix is needed only in the open time triangle and the
    second one only at the terminal partition. No column tests at t = a. -/
structure PhysicalEntries (p : Parameters) (θ : ℝ) (c : Cut → ℝ) : Prop where
  mixed : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    Moving.Matrix.LowerEntry panel_local_0
      (Moving.Matrix.mixed p (state θ c) Moving.longSel
        (Moving.Zone.qentry panel_local_0) lam t a)
  gram : ∀ a ∈ Icc (0:ℝ) 1, Moving.Matrix.UpperEntry panel_local_0
      (Moving.Matrix.squares p (state θ c) Moving.longSel
        (Moving.Zone.qentry panel_local_0) lam 1 a)

theorem physical_of_full_entries
    (he : Moving.Matrix.Entries p panel_local_0 lam Moving.longSel (state θ c)) :
    PhysicalEntries p θ c :=
  ⟨fun _ ht _ ha => he.1 _ (Ioo_subset_Icc_self ht) _ ⟨ha.1.le,(ha.2.trans ht.2).le⟩,
    fun a ha => he.2 1 (by norm_num) a ha⟩

theorem enclosure_from_entries (hσ : p.σ = 5) (ht : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (he : PhysicalEntries p θ c) : Enclosure p θ c := by
  have r := physical_grid ht hc
  have hq := physical_velocity θ c
  constructor
  · intro t htt a ha
    have h : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,(ha.2.trans htt.2).le⟩
    rw [K,Moving.Matrix.mixed_eq hσ r h lam_pos hq,B,vector,Moving.Matrix.coords lam_pos]
    exact Moving.Matrix.lower (he.mixed t htt a ha) _
  intro a ha
  rw [normG,Moving.Matrix.square_eq hσ r ha lam_pos hq (by norm_num),
    M,vector,Moving.Matrix.coords lam_pos]
  exact Moving.Matrix.upper (he.gram a ha) _

theorem scalar_from_entries (hσ : p.σ = 5) (hp : PhaseApproximations p) (hn : PhysicalNodes p)
    (hc : ∀ θ, |θ-phase| ≤ 0.00026 → CellError p θ)
    (hi : ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) →
      (∃ i, diffcut c θ i ≠ 0) → PhysicalEntries p θ c) :
    ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) → required p θ c ≤ available p θ c :=
  scalar_from_nodes hσ hp hn hc fun _ _ ht hm he =>
    enclosure_from_entries hσ ht hm (hi _ _ ht hm he)
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
end Wits.Gaussian.V14.Inward.Jumps
end

