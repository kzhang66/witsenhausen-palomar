/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP55MergedIntegral

@[expose] public section

-- V14StableWeightGrid.lean
section

/-! Integer arithmetic for source windows. The logarithm has a
fixed denominator at source centers and endpoints in hundredths. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 12000000
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {f : ℝ → ℝ} {g : ℕ → ℤ} {left : Bool}
variable {a l U S T W : ℤ} {n i : ℕ} {q : ℝ}

def axis (a : ℤ) := (a:ℝ)/100

def argW (a l : ℤ) (i : ℕ) : ℤ :=
  -(4*10^30)*((i:ℤ)-l)*(2*a+((i:ℤ)-l))

theorem argW_identity (a l : ℤ) (i : ℕ) :
    quad (argW a l i) = 2*(-node (axis l) i*(2*axis a+node (axis l) i)/50) := by
  norm_num [argW,node,axis,quad,Fees.Fixed.scale]
  ring

def permits (a l : ℤ) : ℕ → Bool
  | 0 => true
  | i+1 => permits a l i && decide (upperOK (argW a l i) ∧ lowerOK (argW a l (i+1)))

def balance (a l U : ℤ) (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => balance a l U g i+U*Fees.Fixed.low (argW a l (i+1))-g i*high (argW a l i)

theorem source_upper (h : upperOK (argW a l i)) :
    sourceWeight (axis a) (node (axis l) i) ≤ coeff (high (argW a l i)) := by
  rw [co_val]
  exact high_sound h (argW_identity a l i)

theorem source_lower (h : lowerOK (argW a l i)) :
    coeff (low (argW a l i)) ≤ sourceWeight (axis a) (node (axis l) i) := by
  rw [co_val]
  exact low_sound h (argW_identity a l i)

theorem balance_sound (hU : 0 ≤ coeff U) (h : permits a l n = true)
    (hg : ∀ i < n, f (getEdge (axis l) left i) ≤ coeff (g i))
    (hf : ∀ x, 0 ≤ f x) :
    quad (balance a l U g n)+
      (∑ i ∈ Finset.range n, f (getEdge (axis l) left i)*sourceWeight (axis a) (node (axis l) i)) ≤
    coeff U*(∑ i ∈ Finset.range n, sourceWeight (axis a) (node (axis l) (i+1))) := by
  induction n with
  | zero => simp [balance,qu_zero]
  | succ n ih =>
    rw [permits,Bool.and_eq_true,decide_eq_true_eq] at h
    have hi := ih h.1 (fun i hi => hg i (Nat.lt_succ_of_lt hi))
    have hu := mul_le_mul_of_nonneg_left (source_lower h.2.2) hU
    have hv := mul_le_mul (hg n (Nat.lt_succ_self _)) (source_upper h.2.1)
      (show 0 ≤ sourceWeight (axis a) (node (axis l) n) from (Real.exp_pos _).le)
      ((hf _).trans (hg n (Nat.lt_succ_self _)))
    rw [balance,qu_sub,qu_add,co_mul,co_mul,Finset.sum_range_succ,Finset.sum_range_succ,mul_add]
    linarith only [hi,hu,hv]

theorem integer_mesh (hU : 0 ≤ U) (h : permits a l n = true) (hb : 0 ≤ balance a l U g n)
    (he : node (axis l) n = q)
    (hg : ∀ i < n, f (getEdge (axis l) left i) ≤ coeff (g i)) (hf : ∀ x, 0 ≤ f x) :
    MeshBound (axis a) (axis l) q left f (coeff U) := by
  have hU' : 0 ≤ coeff U := co_zero.ge.trans (co_le hU)
  have hpos : 0 ≤ quad (balance a l U g n) := qu_zero.ge.trans (qu_le hb)
  exact ⟨n,he,hU',(le_add_of_nonneg_left hpos).trans (balance_sound hU' h hg hf)⟩

def negMean (l S : ℤ) (i : ℕ) := max (-(S*10^13)*min ((i:ℤ)-l) 0) 0
def posMean (l T W : ℤ) (i : ℕ) :=
  max (min (W*10^15) (T*10^13*max ((i:ℤ)+1-l) 0)) 0

def milli (x : ℤ) := (x:ℝ)/1000

theorem neg_mean (S l : ℤ) (i : ℕ) :
    coeff (negMean l S i) = max (-milli S*min (getEdge (axis l) true i) 0) 0 := by
  rw [negMean,co_max,co_zero]
  congr 1
  have had : (getEdge (axis l) true i)*100=(((i:ℤ)-l):ℝ) := by
    norm_num [getEdge,node,axis]
    ring
  rcases le_total ((i:ℤ)-l) 0 with hi | hi
  · have ht : (((i:ℤ)-l):ℝ) ≤ 0 := by exact_mod_cast hi
    rw [min_eq_left hi,min_eq_left (by linarith only [ht,had] : getEdge (axis l) true i ≤ 0)]
    norm_num [coeff,milli,Fees.Fixed.scale,getEdge,node,axis]
    ring
  have ht : 0 ≤ (((i:ℤ)-l):ℝ) := by exact_mod_cast hi
  rw [min_eq_right hi,min_eq_right (by linarith only [ht,had] : 0 ≤ getEdge (axis l) true i)]
  simp [co_zero]

theorem pos_mean (T W l : ℤ) (i : ℕ) :
    coeff (posMean l T W i) =
      max (min (milli W) (milli T*max (getEdge (axis l) false i) 0)) 0 := by
  rw [posMean,co_max,co_min,co_zero]
  congr 2
  · norm_num [coeff,milli,Fees.Fixed.scale]
    ring
  have had : (getEdge (axis l) false i)*100=(((i:ℤ)+1-l):ℝ) := by
    norm_num [getEdge,node,axis]
    ring
  rcases le_total ((i:ℤ)+1-l) 0 with hi | hi
  · have ht : (((i:ℤ)+1-l):ℝ) ≤ 0 := by exact_mod_cast hi
    rw [max_eq_right hi,max_eq_right (by linarith only [ht,had] : getEdge (axis l) false i ≤ 0)]
    simp [co_zero]
  have ht : 0 ≤ (((i:ℤ)+1-l):ℝ) := by exact_mod_cast hi
  rw [max_eq_left hi,max_eq_left (by linarith only [ht,had] : 0 ≤ getEdge (axis l) false i)]
  norm_num [coeff,milli,Fees.Fixed.scale,getEdge,node,axis]
  ring

theorem negative_mesh (hU : 0 ≤ U) (h : permits a l n = true)
    (hb : 0 ≤ balance a l U (negMean l S) n) (he : node (axis l) n = q)
    (ht : 0 ≤ milli T) (hw : 0 ≤ milli W) :
    MeshBound (axis a) (axis l) q true (negative (milli S) (milli T) (milli W)) (coeff U) := by
  refine integer_mesh hU h hb he ?_ (fun x => le_max_right _ _)
  intro i _
  rw [neg_mean,negative,displacement,neg_mul]
  exact max_le_max (neg_le_neg (le_add_of_nonneg_right
    (le_min hw (mul_nonneg ht (le_max_right _ _))))) le_rfl

theorem positive_mesh (hU : 0 ≤ U) (h : permits a l n = true)
    (hb : 0 ≤ balance a l U (posMean l T W) n) (he : node (axis l) n = q)
    (hs : 0 ≤ milli S) :
    MeshBound (axis a) (axis l) q false (positive (milli S) (milli T) (milli W)) (coeff U) := by
  refine integer_mesh hU h hb he ?_ (fun x => le_max_right _ _)
  intro i _
  rw [pos_mean,positive,displacement]
  exact max_le_max (add_le_of_nonpos_left
    (mul_nonpos_of_nonneg_of_nonpos hs (min_le_right _ _))) le_rfl

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableExtremeMeans.lean
section

/-! The two extreme source windows of the first row in the
lowest center range. Each comparison is a kernel computation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 350000000
set_option maxRecDepth 110000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {a L q : ℝ}

theorem negative720 :
    permits 1300 490 720 = true ∧
    balance 1300 490 280101000000000000 (negMean 490 93) 720 =
      1094046518127301605744000000000000 := by decide +kernel

theorem positive765 :
    permits 1000 190 765 = true ∧
    balance 1000 190 140316000000000000 (posMean 190 200 900) 765 =
      208421637939864490144000000000000 := by decide +kernel

theorem start_mean_left : MeshBound 13 4.9 2.3 true (negative 0.093 0.20 0.90) 0.280101 := by
  have h := negative_mesh (U:=280101000000000000) (T:=200) (W:=900) (S:=93)
    (by decide) negative720.1 (by rw [negative720.2];decide)
    (show node (axis 490) 720 = 2.3 by norm_num [node,axis])
    (by norm_num [milli]) (by norm_num [milli])
  norm_num [axis,milli,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem start_mean_right : MeshBound 10 1.9 5.75 false (positive 0.093 0.20 0.90) 0.140316 := by
  have h := positive_mesh (U:=140316000000000000) (T:=200) (W:=900) (S:=93)
    (by decide) positive765.1 (by rw [positive765.2];decide)
    (show node (axis 190) 765 = 5.75 by norm_num [node,axis])
    (by norm_num [milli])
  norm_num [axis,milli,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem early_means (hp : p.σ=5) (ha : a ∈ Icc (10:ℝ) 13)
    (hL : L ∈ Icc (1.9:ℝ) 4.9) (hq : q ∈ Icc (2.3:ℝ) 5.75) :
    window p a L q (negative 0.093 0.20 0.90) ≤ 0.280101 ∧
    window p a L q (positive 0.093 0.20 0.90) ≤ 0.140316 := by
  have hcell : Cell p a L q 13 1.9 10 4.9 :=
    ⟨hp,by linarith only [hL.1],by norm_num,ha.2,ha.1,hL.2,hL.1,hq.1,hq.2⟩
  have hY := displacement_mono (by norm_num : (0:ℝ) ≤ 0.093)
    (by norm_num : (0:ℝ) ≤ 0.20) 0.90
  have hn : Antitone (negative 0.093 0.20 0.90) :=
    fun _ _ he => max_le_max (neg_le_neg (hY he)) le_rfl
  have hm : Monotone (positive 0.093 0.20 0.90) :=
    fun _ _ he => max_le_max (hY he) le_rfl
  have hc := displacement_cont 0.093 0.20 0.90
  exact ⟨(hcell.low hn (hc.neg.max continuous_const)).trans
      (start_mean_left.mean_lower hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
    (hcell.high hm (hc.max continuous_const)).trans
      (start_mean_right.mean_upper hp (by norm_num) (by norm_num) (by norm_num) (by norm_num))⟩

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableSourcePowers.lean
section

/-! Integer checks for both centered powers and the tilted square moment.
The numerator is accumulated before division by the scale. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 12000000
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {f : ℝ → ℝ} {g : ℕ → ℤ} {left : Bool}
variable {a l U S T W D w b e m₁ m₂ : ℤ} {n i : ℕ} {q : ℝ}

theorem axis_min (x : ℤ) : axis (min x 0) = min (axis x) 0 := by
  rcases le_total x 0 with hx|hx
  · have hn : axis x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hx) (by norm_num)
    rw [min_eq_left hx,min_eq_left hn]
  have hn : 0 ≤ axis x := div_nonneg (by exact_mod_cast hx) (by norm_num)
  rw [min_eq_right hx,min_eq_right hn]
  simp [axis]

theorem axis_max (x : ℤ) : axis (max x 0) = max (axis x) 0 := by
  rcases le_total x 0 with hx|hx
  · have hn : axis x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hx) (by norm_num)
    rw [max_eq_right hx,max_eq_right hn]
    simp [axis]
  have hn : 0 ≤ axis x := div_nonneg (by exact_mod_cast hx) (by norm_num)
  rw [max_eq_left hx,max_eq_left hn]

def motion (S T W x : ℤ) :=
  S*10^13*min x 0 + min (W*10^15) (T*10^13*max x 0)

theorem motion_value (S T W x : ℤ) :
    coeff (motion S T W x) = displacement (milli S) (milli T) (milli W) (axis x) := by
  rw [motion,co_add,co_min,displacement,←axis_min,←axis_max]
  congr 1
  · norm_num [coeff,milli,axis,Fees.Fixed.scale];ring
  congr 1 <;> norm_num [coeff,milli,axis,Fees.Fixed.scale] <;> ring

def negPower (l S T W D : ℤ) (i : ℕ) :=
  max (-motion S T W ((i:ℤ)-l)-D) 0 ^ 2

def posPower (l S T W D : ℤ) (i : ℕ) :=
  max (motion S T W ((i:ℤ)+1-l)+D) 0 ^ 2

theorem first_edge (l : ℤ) (i : ℕ) :
    axis ((i:ℤ)-l) = getEdge (axis l) true i := by
  norm_num [getEdge,node,axis];ring

theorem last_edge (l : ℤ) (i : ℕ) :
    axis ((i:ℤ)+1-l) = getEdge (axis l) false i := by
  norm_num [getEdge,node,axis];ring

theorem minus_coeff (u : ℤ) : coeff (-u) = -coeff u := by
  simp [coeff,neg_div]

theorem neg_power (l S T W D : ℤ) (i : ℕ) : quad (negPower l S T W D i) =
    sqL (milli S) (milli T) (milli W) (coeff D) (getEdge (axis l) true i) := by
  rw [negPower,co_sq,co_max,co_zero,co_sub,minus_coeff,motion_value,first_edge,sqL]

theorem pos_power (l S T W D : ℤ) (i : ℕ) : quad (posPower l S T W D i) =
    sqR (milli S) (milli T) (milli W) (coeff D) (getEdge (axis l) false i) := by
  rw [posPower,co_sq,co_max,co_zero,co_add,motion_value,last_edge,sqR]

theorem coeff_mul_int (u v : ℤ) : coeff (u*v) = coeff u * (v:ℝ) := by
  rw [coeff,coeff,Int.cast_mul]
  ring

theorem mesh_scaled {M : ℤ} (hM : 0 < M) (hU : 0 ≤ U) (h : permits a l n = true)
    (hb : 0 ≤ balance a l (U*M) g n)
    (he : node (axis l) n = q)
    (hg : ∀ i < n, f (getEdge (axis l) left i)*M ≤ coeff (g i)) (hf : ∀ x, 0 ≤ f x) :
    MeshBound (axis a) (axis l) q left f (coeff U) := by
  have hm : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have H := integer_mesh (f:=fun x => f x*M) (left:=left)
    (mul_nonneg hU hM.le) h hb he hg (fun x => mul_nonneg (hf x) hm.le)
  obtain ⟨k,hk,_,hs⟩ := H
  refine ⟨k,hk,co_zero.ge.trans (co_le hU),?_⟩
  rw [coeff_mul_int] at hs
  apply le_of_mul_le_mul_right _ hm
  rw [Finset.sum_mul,mul_right_comm (coeff U)]
  refine le_trans ?_ hs
  exact Finset.sum_le_sum (fun i _ => (mul_right_comm _ _ _).le)

theorem quad_scale (u : ℤ) : quad u*(s:ℝ) = coeff u := by
  rw [quad,coeff,Fees.Fixed.s,Int.cast_natCast]
  field_simp [real_pos.ne']

theorem negative_square_mesh (hU : 0 ≤ U) (h : permits a l n = true)
    (hb : 0 ≤ balance a l (U*s) (negPower l S T W D) n) (he : node (axis l) n = q) :
    MeshBound (axis a) (axis l) q true (sqL (milli S) (milli T) (milli W) (coeff D)) (coeff U) := by
  refine mesh_scaled (by decide : 0 < s) hU h hb he ?_ (fun _ => sq_nonneg _)
  intro i _
  rw [←neg_power,quad_scale]

theorem positive_square_mesh (hU : 0 ≤ U) (h : permits a l n = true)
    (hb : 0 ≤ balance a l (U*s) (posPower l S T W D) n) (he : node (axis l) n = q) :
    MeshBound (axis a) (axis l) q false (sqR (milli S) (milli T) (milli W) (coeff D)) (coeff U) := by
  refine mesh_scaled (by decide : 0 < s) hU h hb he ?_ (fun _ => sq_nonneg _)
  intro i _
  rw [←pos_power,quad_scale]

def capInt (w b e m₁ m₂ : ℤ) := max (m₁*(b+m₁)) ((w+m₂)*(e+m₂))
def tiltInt (w b e m₁ m₂ y : ℤ) := max (capInt w b e m₁ m₂) ((m₁+y)*(b+m₁))

theorem cap_value (w b e m₁ m₂ : ℤ) :
    quad (capInt w b e m₁ m₂) = cap0 (coeff w) (coeff b) (coeff e) (coeff m₁) (coeff m₂) := by
  rw [capInt,qu_max,co_mul,co_mul,co_add,co_add,co_add,cap0]

theorem tilt_value (w b e m₁ m₂ y : ℤ) :
    quad (tiltInt w b e m₁ m₂ y) =
    capY (coeff w) (coeff b) (coeff e) (coeff m₁) (coeff m₂) (coeff y) := by
  rw [tiltInt,qu_max,cap_value,co_mul,co_add,co_add,capY]

def tiltArg (l S T W w b e m₁ m₂ : ℤ) (i : ℕ) :=
  twice (tiltInt w b e m₁ m₂ (motion S T W ((i:ℤ)+1-l)))

def tiltTest (l S T W w b e m₁ m₂ : ℤ) : ℕ → Bool
  | 0 => true
  | i+1 => tiltTest l S T W w b e m₁ m₂ i &&
      decide (upperOK (tiltArg l S T W w b e m₁ m₂ i))

def tiltPower (l S T W w b e m₁ m₂ D : ℤ) (i : ℕ) :=
  posPower l S T W D i * (high (tiltArg l S T W w b e m₁ m₂ i):ℤ)

theorem tilt_ok (h : tiltTest l S T W w b e m₁ m₂ n = true) (hi : i < n) :
    upperOK (tiltArg l S T W w b e m₁ m₂ i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tiltTest,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
    · exact ih h.1 h'
    exact h.2

theorem cube_scale (u : ℤ) : cube u*((s*s:ℤ):ℝ) = coeff u := by
  rw [cube,coeff,Fees.Fixed.s,Int.cast_mul,Int.cast_natCast]
  field_simp [real_pos.ne']

theorem tilted_square_mesh (hU : 0 ≤ U) (h : permits a l n = true)
    (ht : tiltTest l S T W w b e m₁ m₂ n = true)
    (hb : 0 ≤ balance a l (U*(s*s)) (tiltPower l S T W w b e m₁ m₂ D) n)
    (he : node (axis l) n = q) :
    MeshBound (axis a) (axis l) q false (upsilon (milli S) (milli T) (milli W)
      (coeff w) (coeff b) (coeff e) (coeff m₁) (coeff m₂) (coeff D)) (coeff U) := by
  refine mesh_scaled (by decide : 0 < s*s) hU h hb he ?_
    (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  intro i hi
  rw [←cube_scale (tiltPower l S T W w b e m₁ m₂ D i),tiltPower,qu_mul,pos_power,co_val,upsilon,mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (high_sound (tilt_ok ht hi) ?_) (sq_nonneg _)) (by exact_mod_cast (show 0 ≤ s*s by decide))
  rw [tiltArg,qu_twice,tilt_value,motion_value,last_edge]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSourceProof.lean
section

/-! One certificate covers all six window bounds and both outer
exponential factors for a single source rectangle. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false

def fixedSource (w W S T U t n₁ n₂ V' F' A α l β : ℝ) : Prop :=
  ∃ m₁ m₂ v d V F lo hi vl vr fl fr,
    0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    m₁ ≤ n₁ ∧ m₂ ≤ n₂ ∧ V ≤ V' ∧ F ≤ F' ∧
    v ∈ Icc 0 (S*l) ∧ d ∈ Icc 0 (S*l) ∧
    MeshBound A β 2.3 true (negative S T W) lo ∧ min w lo ≤ m₁ ∧
    MeshBound α l 5.75 false (positive S T W) hi ∧ min W hi ≤ m₂ ∧
    MeshBound A β 2.3 true (sqL S T W v) vl ∧
    MeshBound α l 5.75 false (sqR S T W v) vr ∧ vl+vr ≤ V ∧
    MeshBound A β 2.3 true (sqL S T W d) fl ∧
    MeshBound α l 5.75 false (upsilon S T W w t U m₁ m₂ d) fr ∧
    Real.exp (V/2)*(Real.exp (cap0 w t U m₁ m₂)*fl+fr) ≤ F

theorem fixedSource.raise {w W S T U t n₁ n₂ V F m₁ m₂ R G A α l β : ℝ}
    (h : fixedSource w W S T U t n₁ n₂ V F A α l β)
    (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) (hV : V ≤ R) (hF : F ≤ G) :
    fixedSource w W S T U t m₁ m₂ R G A α l β := by
  obtain ⟨x,y,v,d,V',F',lo,hi,vl,vr,fl,fr,hx,hy,hb,hx',hy',hV',hF',r⟩ := h
  exact ⟨x,y,v,d,V',F',lo,hi,vl,vr,fl,fr,hx,hy,hb,hx'.trans h₁,hy'.trans h₂,
    hV'.trans hV,hF'.trans hF,r⟩

structure Trial where
  w : ℤ
  W : ℤ
  S : ℤ
  T : ℤ
  U : ℤ
  t : ℤ
  A : ℤ
  α : ℤ
  l : ℕ
  β : ℕ
  m₁ : ℤ
  m₂ : ℤ
  V : ℤ
  F : ℤ
  v : ℤ
  d : ℤ
  vl : ℤ
  vr : ℤ
  fl : ℤ
  fr : ℤ

def inScale (u : ℤ) := u*10^15

theorem inScale_value (u : ℤ) : coeff (inScale u) = milli u := by
  norm_num [coeff,milli,inScale,Fees.Fixed.scale]
  ring

theorem shift_value (x : ℤ) (l : ℕ) : coeff (x*l*10^13) = milli x*axis l := by
  norm_num [coeff,milli,axis,Fees.Fixed.scale]
  ring

theorem coeff_pos {u : ℤ} (h : 0 ≤ u) : 0 ≤ coeff u := co_zero.ge.trans (co_le h)
theorem milli_pos {u : ℤ} (h : 0 ≤ u) : 0 ≤ milli u := div_nonneg
  (by exact_mod_cast h) (by norm_num)

def Trial.cap (r : Trial) :=
  twice (capInt (inScale r.w) (inScale r.t) (inScale r.U) r.m₁ r.m₂)

def Trial.Valid (r : Trial) : Prop :=
  0 ≤ r.W ∧ 0 ≤ r.S ∧ 0 ≤ r.T ∧ 0 ≤ r.t ∧
  0 ≤ r.m₁ ∧ 0 ≤ r.m₂ ∧
  0 ≤ r.v ∧ r.v ≤ r.S*r.l*10^13 ∧ 0 ≤ r.d ∧ r.d ≤ r.S*r.l*10^13 ∧
  0 ≤ r.vl ∧ 0 ≤ r.vr ∧ 0 ≤ r.fl ∧ 0 ≤ r.fr ∧ r.vl+r.vr ≤ r.V

def Trial.Likelihood (r : Trial) : Prop :=
  permits r.A r.β (r.β+230) = true ∧ permits r.α r.l (r.l+575) = true ∧
  0 ≤ balance r.A r.β r.m₁ (negMean r.β r.S) (r.β+230) ∧
  0 ≤ balance r.α r.l r.m₂ (posMean r.l r.T r.W) (r.l+575) ∧
  0 ≤ balance r.A r.β (r.vl*s) (negPower r.β r.S r.T r.W r.v) (r.β+230) ∧
  0 ≤ balance r.α r.l (r.vr*s) (posPower r.l r.S r.T r.W r.v) (r.l+575) ∧
  0 ≤ balance r.A r.β (r.fl*s) (negPower r.β r.S r.T r.W r.d) (r.β+230) ∧
  tiltTest r.l r.S r.T r.W (inScale r.w) (inScale r.t) (inScale r.U) r.m₁ r.m₂ (r.l+575) = true ∧
  0 ≤ balance r.α r.l (r.fr*(s*s))
    (tiltPower r.l r.S r.T r.W (inScale r.w) (inScale r.t) (inScale r.U) r.m₁ r.m₂ r.d)
    (r.l+575)

def Trial.Flux (r : Trial) : Prop :=
  upperOK r.cap ∧ upperOK (r.V*s) ∧
    ((high r.cap:ℤ)*r.fl + r.fr*s)*high (r.V*s) ≤ (r.F*s)*s

instance (r : Trial) : Decidable (r.Valid) := by unfold Trial.Valid;infer_instance
instance (r : Trial) : Decidable (r.Likelihood) := by unfold Trial.Likelihood;infer_instance
instance (r : Trial) : Decidable (r.Flux) := by unfold Trial.Flux;infer_instance

theorem Trial.flux_sound {r : Trial} (h : r.Flux) (hl : 0 ≤ r.fl) (hr : 0 ≤ r.fr) :
    Real.exp (coeff r.V/2)*
        (Real.exp (cap0 (milli r.w) (milli r.t) (milli r.U) (coeff r.m₁) (coeff r.m₂))*
          coeff r.fl+coeff r.fr) ≤ coeff r.F := by
  obtain ⟨hcap,hV,hF⟩ := h
  have hc : Real.exp (cap0 (milli r.w) (milli r.t) (milli r.U) (coeff r.m₁) (coeff r.m₂)) ≤
      coeff (high r.cap) := by
    rw [co_val]
    apply high_sound hcap
    rw [Trial.cap,qu_twice,cap_value,inScale_value,inScale_value,inScale_value]
  have hv : Real.exp (coeff r.V/2) ≤ coeff (high (r.V*s)) := by
    rw [co_val]
    apply high_sound hV
    rw [co_mul,co_ss]
    ring
  have hf := cu_le hF
  rw [qu_mul,qu_add,co_mul,co_mul,qu_mul,co_mul,co_ss,mul_one,mul_one,mul_one] at hf
  rw [mul_comm]
  exact (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hc (coeff_pos hl)) le_rfl)
    hv (Real.exp_pos _).le (add_nonneg (mul_nonneg ((Real.exp_pos _).le.trans hc) (coeff_pos hl))
      (coeff_pos hr))).trans hf

def Trial.claim (r : Trial) :=
  fixedSource (milli r.w) (milli r.W) (milli r.S) (milli r.T) (milli r.U) (milli r.t)
    (coeff r.m₁) (coeff r.m₂) (coeff r.V) (coeff r.F) (axis r.A) (axis r.α) (axis r.l) (axis r.β)

theorem Trial.sound {r : Trial} (hv : r.Valid) (hl : r.Likelihood) (hf : r.Flux) :
    r.claim := by
  obtain ⟨hW,hS,hT,ht,h₁,h₂,hv,hv',hd,hd',hvl,hvr,hfl,hfr,hV⟩ := hv
  obtain ⟨hp,hq,hN,hP,hL,hR,hD,hE,hG⟩ := hl
  have he : node (axis r.β) (r.β+230)=2.3 := by norm_num [axis,node];ring
  have he' : node (axis r.l) (r.l+575)=5.75 := by norm_num [axis,node];ring
  have hR' := tilted_square_mesh hfr hq hE hG he'
  rw [inScale_value,inScale_value,inScale_value] at hR'
  refine ⟨coeff r.m₁,coeff r.m₂,coeff r.v,coeff r.d,coeff r.V,coeff r.F,
    coeff r.m₁,coeff r.m₂,coeff r.vl,coeff r.vr,coeff r.fl,coeff r.fr,
    coeff_pos h₁,coeff_pos h₂,add_nonneg (milli_pos ht) (coeff_pos h₁),
    le_rfl,le_rfl,le_rfl,le_rfl,⟨coeff_pos hv,(co_le hv').trans_eq (shift_value ..)⟩,
    ⟨coeff_pos hd,(co_le hd').trans_eq (shift_value ..)⟩,
    negative_mesh h₁ hp hN he (milli_pos hT) (milli_pos hW),min_le_right _ _,
    positive_mesh h₂ hq hP he' (milli_pos hS),min_le_right _ _,
    negative_square_mesh hvl hp hL he,positive_square_mesh hvr hq hR he',?_,
    negative_square_mesh hfl hp hD he,hR',Trial.flux_sound hf hfl hfr⟩
  rw [←co_add]
  exact co_le hV

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableFirstTrial.lean
section
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
set_option maxHeartbeats 500000000
set_option maxRecDepth 115000
set_option autoImplicit false
set_option Elab.async false

def row0a10p0 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,190,210,
    78660164536335547,140315564645073032,85599501014563787,127969596893406830,0,
    0,10923554619896864,74675946394666923,10923554619896864,110724534650361559⟩

theorem row0a10p0_valid : row0a10p0.Valid := by decide +kernel

theorem row0a10p0_likelihood : row0a10p0.Likelihood := by decide +kernel

theorem row0a10p0_flux : row0a10p0.Flux := by decide +kernel

theorem row0a10p0_verified : row0a10p0.claim :=
  Trial.sound row0a10p0_valid row0a10p0_likelihood row0a10p0_flux

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableRectangleJoin.lean
section

/-! Combine separately checked source certificates with common ceilings
into the three center ranges. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 13000000
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false
variable {k : CenterRange} {i j a b c d : ℕ}
variable {w W S T U t n₁ n₂ V F : ℝ}

inductive PartitionTest (k : CenterRange) (w W S T U t n₁ n₂ V F : ℝ) :
    ℕ → ℕ → ℕ → ℕ → Prop
  | one {a b c d : ℕ}
      (hh : fixedSource w W (min S (boundSlope k.start)) T U t n₁ n₂ V F
        (k.col b) (k.col a) (rowLength c) (rowLength d)) :
      PartitionTest k w W S T U t n₁ n₂ V F a b c d
  | vertical {a b c d y : ℕ} (le : y ≤ b) (first : PartitionTest k w W S T U t n₁ n₂ V F a y c d)
      (other : PartitionTest k w W S T U t n₁ n₂ V F y b c d) :
      PartitionTest k w W S T U t n₁ n₂ V F a b c d
  | horizontal {a b c d y : ℕ} (le : y ≤ d) (first : PartitionTest k w W S T U t n₁ n₂ V F a b c y)
      (other : PartitionTest k w W S T U t n₁ n₂ V F a b y d) :
      PartitionTest k w W S T U t n₁ n₂ V F a b c d

theorem PartitionTest.locate (h : PartitionTest k w W S T U t n₁ n₂ V F a b c d)
    (hi : a ≤ i) (hi' : i < b) (hj : c ≤ j) (hj' : j < d) (hb : b ≤ k.columns) (hd : d ≤ k.rows) :
    ∃ A α l β, α ≤ k.col i ∧ k.col i+1 ≤ A ∧
      0 ≤ l ∧ l ≤ rowLength j ∧ rowLength j+0.2 ≤ β ∧ β ≤ A ∧ l ≤ α ∧
      fixedSource w W (min S (boundSlope k.start)) T U t n₁ n₂ V F A α l β := by
  induction h with
  | @one a b c d h =>
    have hk : 10 ≤ k.start := by cases k <;> norm_num [CenterRange.start]
    have hb₀ : 10 ≤ k.col b := hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have ha₀ : 10 ≤ k.col a := hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hd₀ : d ≤ 21 := hd.trans (by cases k <;> decide)
    have hd' : (d:ℝ) ≤ 21 := by exact_mod_cast hd₀
    have hi₀ : (i:ℝ)+1 ≤ b := by exact_mod_cast Nat.succ_le_iff.mpr hi'
    have hj₀ : (j:ℝ)+1 ≤ d := by exact_mod_cast Nat.succ_le_iff.mpr hj'
    have hc₀ : (c:ℝ) ≤ j := Nat.cast_le.mpr hj
    refine ⟨k.col b,k.col a,rowLength c,rowLength d,
      add_le_add le_rfl (Nat.cast_le.mpr hi),?_,?_,?_,?_,?_,?_,h⟩
    · unfold CenterRange.col
      linarith only [hi₀]
    · unfold rowLength; positivity
    · unfold rowLength; linarith only [hc₀]
    · unfold rowLength; linarith only [hj₀]
    · unfold rowLength; linarith only [hb₀,hd']
    unfold rowLength
    linarith only [ha₀,hd',hc₀,hj₀]
  | @vertical a b c d y le h₁ h₂ ih jh =>
    by_cases hy : i < y
    · exact ih hi hy hj hj' (le.trans hb) hd
    exact jh (le_of_not_gt hy) hi' hj hj' hb hd
  | @horizontal a b c d y le h₁ h₂ ih jh =>
    by_cases hy : j < y
    · exact ih hi hi' hj hy hb (by omega)
    exact jh hi hi' (le_of_not_gt hy) hj' hb hd

theorem PartitionTest.sound
    (h : PartitionTest k w W S T U t n₁ n₂ V F 0 k.columns 0 k.rows) :
    WideSource k w W S T U t n₁ n₂ V F :=
  fun i hi j hj => h.locate (Nat.zero_le i) hi (Nat.zero_le j) hj le_rfl le_rfl

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableIntegerPull.lean
section

/-! Upper arithmetic for the two posterior displacement bounds.
The integer exponent is in twice the squared coefficient scale. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 11000000
set_option maxRecDepth 52000
set_option autoImplicit false
set_option Elab.async false
variable {P D B V v z H U t x y : ℤ}

def ceilDiv (x y : ℤ) := -((-x)/y)

theorem coverDiv (x : ℤ) (hy : 0 < y) : x ≤ y*ceilDiv x y := by
  unfold ceilDiv
  linarith only [Int.ediv_mul_le (-x) hy.ne']

theorem ceil_quad (x : ℤ) (hy : 0 < y) :
    quad x / coeff y ≤ coeff (ceilDiv x y) := by
  have hp : 0 < coeff y := co_zero.ge.trans_lt (co_lt hy)
  rw [div_le_iff₀ hp,mul_comm,←co_mul]
  exact qu_le (coverDiv x hy)

theorem ceil_cube (x : ℤ) (hy : 0 < y) :
    cube x / quad y ≤ coeff (ceilDiv x y) := by
  have hp : 0 < quad y := by
    have hr : (0:ℝ) < y := by exact_mod_cast hy
    unfold quad
    exact div_pos hr (mul_pos real_pos real_pos)
  rw [div_le_iff₀ hp,mul_comm,←qu_mul]
  exact cu_le (coverDiv x hy)

theorem cu_mul (u v : ℤ) : Fees.Fixed.fourth (u*v) = cube u*coeff v := by
  unfold Fees.Fixed.fourth cube coeff
  rw [Int.cast_mul,div_mul_div_comm]
  ring

theorem ceil_fourth (x : ℤ) (hy : 0 < y) :
    Fees.Fixed.fourth x / cube y ≤ coeff (ceilDiv x y) := by
  have hp : 0 < cube y := by
    have hr : (0:ℝ) < y := by exact_mod_cast hy
    unfold cube
    exact div_pos hr (mul_pos (mul_pos real_pos real_pos) real_pos)
  rw [div_le_iff₀ hp,mul_comm,←cu_mul]
  exact fo_le (coverDiv x hy)

def clip (h : ℤ) := twice h+14*s

theorem twice_value (u : ℤ) : coeff (twice u) = 2*coeff u := by
  rw [twice,co_add,two_mul]

theorem clip_value (h : ℤ) : coeff (clip h) = 2*coeff h+14 := by
  rw [clip,co_add,twice_value]
  norm_num [coeff,Fees.Fixed.s,Fees.Fixed.scale]

def rightArg (D V v z H : ℤ) := (H+v)^2+V*s-(max (D-z) 0)^2
def boundRight (P D B V v z H : ℤ) :=
  let ξ := rightArg D V v z H
  if 32*s*s < ξ then clip H else
    min (clip H) (ceilDiv ((s-P)*(max D (z+s)+B)*(high ξ:ℤ)) (P*s))
def rightAllowed (D V v z H : ℤ) : Prop :=
  let ξ := rightArg D V v z H
  32*s*s < ξ ∨ upperOK ξ

instance (D V v z H : ℤ) : Decidable (rightAllowed D V v z H) := by
  unfold rightAllowed;infer_instance

theorem right_argument (D V v z H : ℤ) :
    quad (rightArg D V v z H) =
      2*(((coeff H+coeff v)^2+coeff V-(max (coeff D-coeff z) 0)^2)/2) := by
  rw [rightArg,qu_sub,qu_add,co_sq,co_add,co_mul,co_ss,co_sq,co_max,co_zero,co_sub]
  ring

theorem right_integer (hP : 0 < P) (hP' : P ≤ s) (hD : Fees.Fixed.gap ≤ D)
    (hB : 0 ≤ B) (h : rightAllowed D V v z H) :
    rightRect (coeff P) (coeff D) (coeff B) (coeff V) (coeff v) (coeff z) (coeff H) ≤
      coeff (boundRight P D B V v z H) := by
  have hp : 0 < coeff P := co_zero.ge.trans_lt (co_lt hP)
  have hp' := (co_le hP').trans_eq co_ss
  have hd := co_gap.ge.trans (co_le hD)
  have hb := coeff_pos hB
  have hn : 0 ≤ max (coeff D) (coeff z+1)+coeff B :=
    add_nonneg (le_max_of_le_left (by linarith only [hd])) hb
  simp only [boundRight,rightRect]
  split
  · rw [clip_value]
    exact min_le_left _ _
  rename_i hq
  have hq' := high_sound (Or.resolve_left h hq) (right_argument D V v z H)
  rw [co_min,clip_value]
  refine min_le_min le_rfl ((mul_le_mul_of_nonneg_left hq'
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hp') hp.le) hn)).trans ?_)
  have h₁ := ceil_cube ((s-P)*(max D (z+s)+B)*(high (rightArg D V v z H):ℤ))
    (mul_pos hP (by decide : 0 < s))
  rw [qu_mul,co_mul,co_sub,co_add,co_max,co_add,co_mul,co_ss,co_val,mul_one] at h₁
  refine le_trans ?_ h₁
  exact le_of_eq (by ring)

def leftArgument (B U t z : ℤ) :=
  -(twice (Fees.Fixed.gap*(near+t-z))) + U*max (twice z+B-twice t) 0

def boundLeft (P B U t z H : ℤ) :=
  if z ≤ near+t then min (clip H)
    (ceilDiv (mid*(Fees.Fixed.gap+B)*(high (leftArgument B U t z):ℤ)) (Fees.Fixed.gap*P))
  else clip H

def leftAllowed (B U t z : ℤ) := near+t < z ∨ upperOK (leftArgument B U t z)

instance (B U t z : ℤ) : Decidable (leftAllowed B U t z) := by
  unfold leftAllowed;infer_instance

theorem double_max (x : ℝ) : 2*max x 0 = max (2*x) 0 := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_right (by linarith only [h] : 2*x ≤ 0),mul_zero]
  rw [max_eq_left h,max_eq_left (by linarith only [h] : 0 ≤ 2*x)]

theorem left_argument (B U t z : ℤ) :
    quad (leftArgument B U t z) =
      2*(-4.2*(1.9+coeff t-coeff z)+coeff U*max (coeff z+coeff B/2-coeff t) 0) := by
  rw [leftArgument,qu_add,qu_neg,qu_twice,co_mul,co_gap,co_sub,co_add,co_near,
    co_mul,co_max,co_zero,co_sub,co_add,twice_value,twice_value]
  rw [show 2*coeff z+coeff B-2*coeff t=2*(coeff z+coeff B/2-coeff t) by ring,←double_max]
  ring

theorem left_integer (hP : 0 < P) (hB : 0 ≤ B) (h : leftAllowed B U t z) :
    leftRect (coeff P) (coeff B) (coeff U) (coeff t) (coeff z) (coeff H) ≤
      coeff (boundLeft P B U t z H) := by
  have hp : 0 < coeff P := co_zero.ge.trans_lt (co_lt hP)
  have hb := coeff_pos hB
  unfold boundLeft leftRect
  by_cases hz : z ≤ near+t
  · have hr := co_le hz
    rw [co_add,co_near] at hr
    rw [if_pos hr,if_pos hz,co_min,clip_value]
    have hu := high_sound (Or.resolve_left h (not_lt_of_ge hz)) (left_argument B U t z)
    unfold fallBound
    refine min_le_min le_rfl ((mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_)
    have h₁ := ceil_cube (mid*(Fees.Fixed.gap+B)*(high (leftArgument B U t z):ℤ))
      (mul_pos (by decide : 0 < Fees.Fixed.gap) hP)
    rw [qu_mul,co_mul,co_add,co_mul,co_gap,co_mid,co_val] at h₁
    refine le_trans ?_ h₁
    exact le_of_eq (by field_simp)
  have hr := co_lt (lt_of_not_ge hz)
  rw [co_add,co_near] at hr
  rw [if_neg (not_le_of_gt hr),if_neg hz,clip_value]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableIntegerSides.lean
section

/-! Positive and negative sign regimes of the coefficient C. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 11000000
set_option maxRecDepth 52000
set_option autoImplicit false
set_option Elab.async false
variable {D B l h e u v : ℤ} {x y : ℝ}

theorem fo_add (u v : ℤ) : Fees.Fixed.fourth (u+v) = Fees.Fixed.fourth u+Fees.Fixed.fourth v := by
  rw [Fees.Fixed.fourth,Fees.Fixed.fourth,Fees.Fixed.fourth,Int.cast_add,add_div]
theorem fo_twice (x : ℤ) : Fees.Fixed.fourth (twice x) = 2*Fees.Fixed.fourth x := by rw [twice,fo_add,two_mul]
theorem cu_twice (x : ℤ) : cube (twice x) = 2*cube x := by rw [twice,cu_add,two_mul]
theorem cu_sub (u v : ℤ) : cube (u-v) = cube u-cube v := by
  rw [cube,cube,cube,Int.cast_sub,sub_div]
theorem cu_zero : cube 0 = 0 := by simp [cube]
theorem cu_max (u v : ℤ) : cube (max u v) = max (cube u) (cube v) := by
  rcases le_total u v with h|h
  · rw [max_eq_right h,max_eq_right (cu_le h)]
  rw [max_eq_left h,max_eq_left (cu_le h)]
theorem cu_min (u v : ℤ) : cube (min u v) = min (cube u) (cube v) := by
  rcases le_total u v with h|h
  · rw [min_eq_left h,min_eq_left (cu_le h)]
  rw [min_eq_right h,min_eq_right (cu_le h)]
theorem qu_abs (x : ℤ) : quad |x| = |quad x| := by
  simp only [quad,Int.cast_abs,abs_div,abs_of_pos (mul_pos real_pos real_pos)]

def signedC (z : ℤ) := z^2-s*s

theorem signed_value (z : ℤ) : quad (signedC z) = 2*C (coeff z) := by
  rw [signedC,qu_sub,co_sq,co_mul,co_ss,C]
  ring

theorem twice_cube : cube (twice (s*s*s)) = 2 := by
  rw [cu_twice,qu_mul,co_mul,co_ss]
  norm_num

def smallAmount (B l h u v : ℤ) :=
  let c := |signedC l|
  ceilDiv (twice ((twice h*s*s+c*B)*(u+v))+c*(u^2+v^2)) (twice (s*s*s))

theorem small_integer (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ coeff u) (hv : y ≤ coeff v) :
    lowRect (coeff B/2) (coeff l) (coeff h) x y ≤ coeff (smallAmount B l h u v) := by
  have hb := coeff_pos hB
  have hh' := coeff_pos hh
  have ha : lowRect (coeff B/2) (coeff l) (coeff h) x y ≤
      lowRect (coeff B/2) (coeff l) (coeff h) (coeff u) (coeff v) :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ hx hu 2)
        (pow_le_pow_left₀ hy hv 2)) (abs_nonneg _))
  refine ha.trans ?_
  simp only [smallAmount]
  refine le_trans ?_ (ceil_fourth _ (by decide : 0 < twice (s*s*s)))
  rw [twice_cube,fo_add,fo_twice,cu_mul,cu_add,qu_mul,co_mul,twice_value,
    qu_mul,qu_pair,qu_add,co_sq,co_sq,co_add,qu_abs,signed_value,co_ss,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),lowRect]
  exact le_of_eq (by ring)

def burden (B D e h : ℤ) := D-e-h-ceilDiv (B^2) (Fees.Fixed.four Fees.Fixed.gap)

theorem burden_lower (B D e h : ℤ) :
    coeff (burden B D e h) ≤ coeff D-coeff e-(coeff B/2)^2/4.2-coeff h := by
  have hs := ceil_quad (B^2) (by decide : 0 < Fees.Fixed.four Fees.Fixed.gap)
  rw [co_sq,Fees.Fixed.four,twice_value,twice_value,co_gap] at hs
  rw [burden,co_sub,co_sub,co_sub,Fees.Fixed.four]
  refine (sub_le_sub_left hs (coeff D-coeff e-coeff h)).trans ?_
  exact le_of_eq (by field_simp;ring)

def tallAmount (B D e l h u : ℤ) :=
  let K := burden B D e h
  let z := max (twice (h*s*s)-min (signedC l*K) (signedC h*K)) 0
  ceilDiv (z*u) (twice (s*s*s))

theorem tall_integer (hl : 1 ≤ coeff l) (hh : 1 ≤ coeff h)
    (hx : 0 ≤ x) (hu : x ≤ coeff u) :
    tallRect (coeff B/2) (coeff D) (coeff e) (coeff l) (coeff h) x ≤
    coeff (tallAmount B D e l h u) := by
  let t := coeff D-coeff e-(coeff B/2)^2/4.2-coeff h
  let k := coeff (burden B D e h)
  have hkl : C (coeff l)*k ≤ C (coeff l)*t := mul_le_mul_of_nonneg_left
    (burden_lower ..) (by unfold C;nlinarith only [hl])
  have hkh : C (coeff h)*k ≤ C (coeff h)*t := mul_le_mul_of_nonneg_left
    (burden_lower ..) (by unfold C;nlinarith only [hh])
  have he : tallRect (coeff B/2) (coeff D) (coeff e) (coeff l) (coeff h) x ≤
      max (coeff h-min (C (coeff l)*k) (C (coeff h)*k)) 0 * coeff u :=
    mul_le_mul (max_le_max (sub_le_sub le_rfl (min_le_min hkl hkh)) le_rfl) hu hx (le_max_right _ _)
  refine he.trans ?_
  simp only [tallAmount]
  refine le_trans ?_ (ceil_fourth _ (by decide : 0 < twice (s*s*s)))
  rw [twice_cube,cu_mul,cu_max,cu_zero,cu_sub,cu_twice,qu_mul,co_mul,co_ss,cu_min,
    qu_mul,qu_mul,signed_value,signed_value]
  have h₂ (x y : ℝ) : min (2*x) (2*y) = 2*min x y := by
    rcases le_total x y with hxy|hxy
    · rw [min_eq_left (by linarith only [hxy] : 2*x ≤ 2*y),min_eq_left hxy]
    rw [min_eq_right (by linarith only [hxy] : 2*y ≤ 2*x),min_eq_right hxy]
  change _ ≤ max (2*(coeff h*1*1)-min (2*C (coeff l)*k) (2*C (coeff h)*k)) 0 * coeff u/2
  rw [mul_one,mul_one,mul_assoc 2 (C _),mul_assoc 2 (C _),h₂,←mul_sub,←double_max]
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableIntegerCell.lean
section

/-! Both posterior pulls and both signs of noise in one integer certificate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 17000000
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false
variable {D B l h e u v : ℤ} {x y : ℝ}

def sideAmount (B D e l h u v : ℤ) :=
  if h ≤ s then smallAmount B l h u v else tallAmount B D e l h u

theorem amount_integer (hB : 0 ≤ B) (hh : 0 ≤ h) (h₁ : h ≤ s ∨ s ≤ l)
    (hx : 0 ≤ x) (hu : x ≤ coeff u)
    (hv : h ≤ s → 0 ≤ y ∧ y ≤ coeff v) :
    sideRect (coeff B/2) (coeff D) (coeff e) (coeff l) (coeff h) x y ≤
      coeff (sideAmount B D e l h u v) := by
  unfold sideAmount sideRect
  by_cases hc : h ≤ s
  · rw [if_pos hc,if_pos ((co_le hc).trans_eq co_ss)]
    exact small_integer hB hh hx (hv hc).1 hu (hv hc).2
  have he := co_ss.ge.trans_lt (co_lt (lt_of_not_ge hc))
  rw [if_neg hc,if_neg (not_le_of_gt he)]
  exact tall_integer (co_ss.ge.trans (co_le (h₁.resolve_left hc))) he.le hx hu

def CenterRange.percent : CenterRange → ℤ
  | .early => inScale 865
  | .middle => inScale 914
  | .late => inScale 971

def CenterRange.leftGap : CenterRange → ℤ
  | .early => inScale 5050
  | .middle | .late => Fees.Fixed.gap

theorem percent_value (k : CenterRange) : coeff k.percent = retainedFraction k.start := by
  cases k <;> norm_num [CenterRange.percent,CenterRange.start,retainedFraction,inScale_value,milli]

theorem percent_range (k : CenterRange) : 0 < k.percent ∧ k.percent ≤ s := by
  cases k <;> decide

theorem gap_value (k : CenterRange) : coeff k.leftGap = outerGap k.start := by
  cases k <;> norm_num [CenterRange.leftGap,CenterRange.start,outerGap,inScale_value,milli,co_gap]

structure Offer where
  k : CenterRange
  w : ℤ
  W : ℤ
  X : ℤ
  Y : ℤ
  m₁ : ℤ
  m₂ : ℤ
  V : ℤ
  F : ℤ
  D : ℤ

def Offer.width (p : Offer) := p.w+p.W
def Offer.radius (p : Offer) := max |p.Y+p.m₁| |p.X-p.m₂|
def Offer.t (p : Offer) := max p.X 0
def Offer.valid (p : Offer) : Prop := 0 ≤ p.width ∧ Fees.Fixed.gap ≤ p.D
instance (p : Offer) : Decidable p.valid := by unfold Offer.valid;infer_instance

def Offer.R (p : Offer) (z h : ℤ) := boundRight p.k.percent p.D p.width p.V p.radius z h
def Offer.L (p : Offer) (z h : ℤ) := boundLeft p.k.percent p.width (p.w+p.m₂) p.t z h

def Offer.allowed (p : Offer) (z h : ℤ) : Prop :=
  rightAllowed p.D p.V p.radius z h ∧ leftAllowed p.width (p.w+p.m₂) p.t z
instance (p : Offer) (z h : ℤ) : Decidable (p.allowed z h) := by
  unfold Offer.allowed;infer_instance

def Offer.addPrice (p : Offer) (l h : ℤ) :=
  max (sideAmount p.width p.D (p.Y+p.w) l h (p.R h h) (p.R (-l) h)+
       sideAmount p.width (p.k.leftGap+p.t) (p.m₂-p.X) l h (p.L h h) (p.L (-l) h)) 0

theorem Offer.R_interval {p : Offer} (hp : p.valid) {z : ℤ} (hh : 0 ≤ h)
    (hc : p.allowed z h) :
    0 ≤ rightRect (coeff p.k.percent) (coeff p.D) (coeff p.width) (coeff p.V) (coeff p.radius)
      (coeff z) (coeff h) ∧
    rightRect (coeff p.k.percent) (coeff p.D) (coeff p.width) (coeff p.V) (coeff p.radius)
      (coeff z) (coeff h) ≤ coeff (p.R z h) := by
  obtain ⟨hP,hP'⟩ := percent_range p.k
  refine ⟨?_,right_integer hP hP' hp.2 hp.1 hc.1⟩
  have h₁ := co_zero.ge.trans_lt (co_lt hP)
  have h₂ := sub_nonneg.mpr ((co_le hP').trans_eq co_ss)
  have h₃ := co_gap.ge.trans (co_le hp.2)
  have h₄ := coeff_pos hp.1
  have h₅ := coeff_pos hh
  have h₆ : 0 ≤ max (coeff p.D) (coeff z+1) := le_max_of_le_left (by linarith only [h₃])
  unfold rightRect
  exact le_min (by positivity) (mul_nonneg (mul_nonneg (div_nonneg h₂ h₁.le)
      (add_nonneg h₆ h₄)) (Real.exp_pos _).le)

theorem Offer.L_interval {p : Offer} (hp : p.valid) {z : ℤ} (hh : 0 ≤ h)
    (hc : p.allowed z h) :
    0 ≤ leftRect (coeff p.k.percent) (coeff p.width) (coeff (p.w+p.m₂)) (coeff p.t)
      (coeff z) (coeff h) ∧
    leftRect (coeff p.k.percent) (coeff p.width) (coeff (p.w+p.m₂)) (coeff p.t)
      (coeff z) (coeff h) ≤ coeff (p.L z h) := by
  have hP := (percent_range p.k).1
  refine ⟨?_,left_integer hP hp.1 hc.2⟩
  have h₁ := co_zero.ge.trans_lt (co_lt hP)
  have h₄ := coeff_pos hp.1
  have h₅ := coeff_pos hh
  unfold leftRect fallBound
  split
  · exact le_min (by positivity) (by positivity)
  positivity

theorem Offer.price {p : Offer} (hp : p.valid) (hh : 0 ≤ h)
    (hs : h ≤ s ∨ s ≤ l) (hr : p.allowed h h) (hl : h ≤ s → p.allowed (-l) h) :
    max (cellUpper p.k.start (coeff p.w) (coeff p.W) (coeff p.X) (coeff p.Y)
      (coeff p.m₁) (coeff p.m₂) (coeff p.V) (coeff p.D) (coeff l) (coeff h)) 0 ≤
      coeff (p.addPrice l h) := by
  have hR := Offer.R_interval hp hh hr
  have hL := Offer.L_interval hp hh hr
  have hR' := amount_integer (D:=p.D) (e:=p.Y+p.w) hp.1 hh hs hR.1 hR.2
    (fun hc => Offer.R_interval hp hh (hl hc))
  have hL' := amount_integer (D:=p.k.leftGap+p.t) (e:=p.m₂-p.X) hp.1 hh hs hL.1 hL.2
    (fun hc => Offer.L_interval hp hh (hl hc))
  rw [Offer.addPrice,co_max,co_zero,co_add]
  have H := add_le_add hR' hL'
  refine max_le_max ?_ le_rfl
  simpa only [cellUpper,Offer.radius,Offer.t,Offer.width,co_max,co_zero,co_add,co_sub,co_abs,minus_coeff,
    percent_value,gap_value] using H

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableIntegerPanel.lean
section

/-! Integer accumulation of the Gaussian weights, the cell upper
prices and the remaining 10⁻¹². No division is needed in the sum. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false
variable {p : Offer} {i n : ℕ} {l m : ℤ}

def density (l : ℤ) := ceilDiv (bell*(high (-(l^2)):ℤ)) s

theorem density_proof (h : upperOK (-(l^2))) :
    TableBound.bell (coeff l) ≤ coeff (density l) := by
  have hn : normal l l (density l) := by
    rw [normal,min_self]
    refine ⟨h,?_⟩
    rw [density,mul_comm _ s]
    exact coverDiv _ (by decide)
  rw [TableBound.bell_eq,Quad.shape]
  have hu := normal_sound hn
  rw [min_self,neg_div] at hu
  exact (mul_le_mul_of_nonneg_right Fees.normal_density (Real.exp_pos _).le).trans hu

def noiseInt (i : ℕ) : ℤ := (2*10^15)*i

theorem noise_int (i : ℕ) : coeff (noiseInt i) = noiseNode 0.002 i := by
  norm_num [noiseInt,noiseNode,coeff,Fees.Fixed.scale]
  ring

theorem split_int (i : ℕ) : noiseInt (i+1) ≤ s ∨ s ≤ noiseInt i := by
  unfold noiseInt Fees.Fixed.s Fees.Fixed.scale
  omega

def Offer.validPrice (p : Offer) (i : ℕ) : Prop :=
  let l := noiseInt i
  let h := noiseInt (i+1)
  upperOK (-(l^2)) ∧ p.allowed h h ∧ (s < h ∨ p.allowed (-l) h)
instance (p : Offer) (i : ℕ) : Decidable (p.validPrice i) := by
  unfold Offer.validPrice;infer_instance

def Offer.charge (p : Offer) (i : ℕ) :=
  let l := noiseInt i
  let h := noiseInt (i+1)
  2000000000000000*density l*p.addPrice l h

def Offer.realCharge (p : Offer) (i : ℕ) :=
  0.002*TableBound.bell (noiseNode 0.002 i)*
    cellPrice p.k.start (coeff p.w) (coeff p.W) (coeff p.X) (coeff p.Y) (coeff p.m₁)
    (coeff p.m₂) (coeff p.V) (coeff p.D) i

theorem Offer.charge_sound (hp : p.valid) (hi : p.validPrice i) :
    p.realCharge i ≤ cube (p.charge i) := by
  obtain ⟨hd,hh,hl⟩ := hi
  have ha := Offer.price hp (by unfold noiseInt;positivity) (split_int i) hh
    (fun h => hl.resolve_left (not_lt_of_ge h))
  have hb := density_proof hd
  rw [noise_int] at hb
  rw [noise_int,noise_int] at ha
  have hn : 0 ≤ TableBound.bell (noiseNode 0.002 i) := by
    rw [TableBound.bell_eq,Quad.shape]
    unfold unitFactor
    positivity
  simp only [Offer.charge]
  rw [qu_mul,co_mul,show coeff 2000000000000000 = 0.002 by norm_num [coeff,Fees.Fixed.scale]]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) ha (le_max_right _ _)
    (mul_nonneg (by norm_num) (hn.trans hb))

def Offer.check (p : Offer) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p.check start n && decide (p.validPrice (start+n))

def Offer.due (p : Offer) (start : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => p.due start n+p.charge (start+n)

theorem Offer.period {start : ℕ} (hp : p.valid) (hi : p.check start n = true) :
    (∑ j ∈ Finset.range n, p.realCharge (start+j)) ≤ cube (p.due start n) := by
  induction n with
  | zero => simp [Offer.due,cu_zero]
  | succ n ih =>
    rw [Offer.check,Bool.and_eq_true,decide_eq_true_eq] at hi
    rw [Finset.sum_range_succ,Offer.due,cu_add]
    exact add_le_add (ih hi.1) (Offer.charge_sound hp hi.2)

inductive NoisePrices (p : Offer) : ℕ → ℕ → ℤ → Prop
  | one {a n : ℕ} {v : ℤ} (check : p.check a n = true) (cost : p.due a n ≤ v) :
      NoisePrices p a n v
  | join {a n m : ℕ} {u v : ℤ} (h₁ : NoisePrices p a n u)
      (h₂ : NoisePrices p (a+n) m v) : NoisePrices p a (n+m) (u+v)

theorem NoisePrices.sound {a : ℕ} (h : NoisePrices p a n m) (hp : p.valid) :
    (∑ i ∈ Finset.range n, p.realCharge (a+i)) ≤ cube m := by
  induction h with
  | one hc hd => exact (Offer.period hp hc).trans (cu_le hd)
  | join _ _ ih jh =>
    rw [Finset.sum_range_add,cu_add]
    exact add_le_add ih (by simpa only [Nat.add_assoc] using jh)

def Offer.base (p : Offer) :=
  (twice (s*s)+p.width*max (p.W-p.X) (p.Y+p.w))*p.F

def Offer.certificate (p : Offer) (v z : ℤ) :=
    p.base + v + 10^42 ≤ (s-z)*s*s

instance (p : Offer) (v z : ℤ) : Decidable (p.certificate v z) := by
  unfold Offer.certificate;infer_instance

theorem Offer.base_value (p : Offer) :
    cube p.base =
      (2+(coeff p.w+coeff p.W)*max (coeff p.W-coeff p.X) (coeff p.Y+coeff p.w))*coeff p.F := by
  rw [Offer.base,qu_mul,qu_add,qu_twice,co_mul,co_ss,co_mul,Offer.width,co_add,co_max,co_sub,co_add]
  ring

theorem Offer.checked {v : ℤ} (hp : p.valid) (h : NoisePrices p 0 5000 v)
    (hm : p.certificate v m) :
    coeff m ≤ debit p.k.start (coeff p.w) (coeff p.W) (coeff p.X) (coeff p.Y)
      (coeff p.m₁) (coeff p.m₂) (coeff p.V) (coeff p.F) (coeff p.D) := by
  have hc := cu_le hm
  rw [cu_add,cu_add,Offer.base_value,qu_mul,co_mul,co_sub,co_ss,
    show cube (10^42) = 10^(-12:ℤ) by norm_num [cube,Fees.Fixed.scale]] at hc
  have hv := h.sound hp
  simp only [Nat.zero_add,Offer.realCharge] at hv
  have close {a b c z r : ℝ} (h₁ : c+b+r ≤ (1-z)*1*1) (h₂ : a ≤ b) :
      z ≤ 1-c-(a+r) := by linarith only [h₁,h₂]
  exact close hc hv

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableOrderedBounds.lean
section

/-! A price for a larger noise cell pays for all finer cells inside it,
provided the larger cell does not straddle unit noise. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 14000000
set_option maxRecDepth 52000
set_option autoImplicit false
set_option Elab.async false
variable {P D B V U v t z y H K l h x w e r u u' v' : ℝ}

theorem right_order (hP : 0 < P) (hP' : P ≤ 1) (hB : 0 ≤ B)
    (hD : 4.2 ≤ D) (hv : 0 ≤ v) (hz : z ≤ y) (hH : 0 ≤ H) (hK : H ≤ K) :
    0 ≤ rightRect P D B V v z H ∧
    rightRect P D B V v z H ≤ rightRect P D B V v y K := by
  have hp := div_nonneg (sub_nonneg.mpr hP') hP.le
  have hx (r : ℝ) : 0 ≤ max D (r+1)+B :=
    add_nonneg (le_max_of_le_left (by linarith only [hD])) hB
  refine ⟨le_min (by positivity)
      (mul_nonneg (mul_nonneg hp (hx _)) (Real.exp_pos _).le),?_⟩
  refine min_le_min (by linarith only [hK]) ?_
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (max_le_max le_rfl (add_le_add hz le_rfl)) le_rfl) hp
  · have h₁ := pow_le_pow_left₀ (add_nonneg hH hv) (add_le_add hK le_rfl) 2
    have h₂ := pow_le_pow_left₀ (le_max_right (D-y) 0)
      (max_le_max (sub_le_sub le_rfl hz) le_rfl) 2
    exact Real.exp_le_exp.mpr (by linarith only [h₁,h₂])
  · exact (Real.exp_pos _).le
  exact mul_nonneg hp (hx _)

theorem left_order (hP : 0 < P) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hz : z ≤ y) (hH : 0 ≤ H) (hK : H ≤ K) :
    0 ≤ leftRect P B U t z H ∧
    leftRect P B U t z H ≤ leftRect P B U t y K := by
  have hp : 0 ≤ leftRect P B U t z H := by
    unfold leftRect fallBound
    split
    · exact le_min (by positivity) (by positivity)
    positivity
  refine ⟨hp,?_⟩
  unfold leftRect
  by_cases hy : y ≤ 1.9+t
  · rw [if_pos hy,if_pos (hz.trans hy)]
    refine min_le_min (by linarith only [hK]) ?_
    unfold fallBound
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (add_le_add (by linarith only [hz])
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith only [hz]) le_rfl) hU))
  rw [if_neg hy]
  split
  · exact (min_le_left _ _).trans (by linarith only [hK])
  linarith only [hK]

theorem C_order (hx : 0 ≤ x) (hy : x ≤ y) : C x ≤ C y := by
  unfold C
  linarith only [pow_le_pow_left₀ hx hy 2]

theorem cost_order (hw : 0 ≤ w) (hl : 0 ≤ l) (he : h ≤ 1 ∨ 1 ≤ l)
    (hx : l ≤ x) (hxy : x < y) (hy : y ≤ h)
    (hu : 0 ≤ u ∧ u ≤ u') (hv : 0 ≤ v ∧ v ≤ v') :
    sideRect w D e x y u v ≤ sideRect w D e l h u' v' := by
  have h₀ := hl.trans hx
  have h₁ := h₀.trans hxy.le
  have h₂ := h₁.trans hy
  unfold sideRect
  rcases he with hc|hc
  · rw [if_pos hc,if_pos (hy.trans hc)]
    have hz : C x ≤ 0 := (C_order h₀ (hxy.le.trans (hy.trans hc))).trans
      (by norm_num [C])
    have hC : |C x| ≤ |C l| := by
      rw [abs_of_nonpos hz,abs_of_nonpos ((C_order hl hx).trans hz)]
      exact neg_le_neg (C_order hl hx)
    apply add_le_add
    · exact mul_le_mul (add_le_add (by linarith only [hy])
        (mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)))
        (add_le_add hu.2 hv.2) (add_nonneg hu.1 hv.1) (by positivity)
    exact mul_le_mul hC (add_le_add (pow_le_pow_left₀ hu.1 hu.2 2)
      (pow_le_pow_left₀ hv.1 hv.2 2)) (add_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _)
  have hr := (hc.trans hx).trans_lt hxy
  rw [if_neg (not_le_of_gt (hr.trans_le hy)),if_neg (not_le_of_gt hr)]
  let K := D-e-w^2/4.2-h
  let k := D-e-w^2/4.2-y
  have hk : K ≤ k := sub_le_sub le_rfl hy
  have hbound (q : ℝ) (hqx : l ≤ q) (hqy : q ≤ h) :
      min (C l*K) (C h*K) ≤ C q*k := by
    have hq := hc.trans hqx
    have hq' : 0 ≤ C q := by unfold C;nlinarith only [hq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk hq')
    rcases le_total 0 K with hK|hK
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (C_order hl hqx) hK)
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonpos_right (C_order (hl.trans hqx) hqy) hK)
  exact mul_le_mul (max_le_max (sub_le_sub hy (le_min
      (hbound x hx (hxy.le.trans hy)) (hbound y (hx.trans hxy.le) hy))) le_rfl)
    hu.2 hu.1 (le_max_right _ _)

theorem cell_order {a w W X Y m₁ m₂ : ℝ}
    (hB : 0 ≤ w+W) (hU : 0 ≤ w+m₂) (hD : 4.2 ≤ D)
    (hl : 0 ≤ l) (he : h ≤ 1 ∨ 1 ≤ l) (hx : l ≤ x) (hxy : x < y) (hy : y ≤ h) :
    cellUpper a w W X Y m₁ m₂ V D x y ≤ cellUpper a w W X Y m₁ m₂ V D l h := by
  obtain ⟨hp,hp'⟩ := fraction_range a
  have hw : 0 ≤ (w+W)/2 := by positivity
  have hv : 0 ≤ max |Y+m₁| |X-m₂| := le_max_of_le_left (abs_nonneg _)
  have hn := (hl.trans hx).trans hxy.le
  exact add_le_add (cost_order hw hl he hx hxy hy
      (right_order hp hp' hB hD hv hy hn hy)
      (right_order hp hp' hB hD hv (neg_le_neg hx) hn hy))
    (cost_order hw hl he hx hxy hy
      (left_order hp hB hU hy hn hy)
      (left_order hp hB hU (neg_le_neg hx) hn hy))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableFirstOffer.lean
section
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 130000
set_option autoImplicit false
set_option Elab.async false

def offer6a10 : Offer :=
  ⟨.early,265000000000000000,250000000000000000,245000000000000000,250000000000000000,129508797194544896,30651296430274732,8989908985652065,9835818511102885,4200000000000000000⟩

theorem offer6a10_valid : offer6a10.valid := by decide +kernel

theorem offer6a10_at_0 : NoisePrices offer6a10 0 3 1217636163635942345990646287986208000000000000000 :=
  .one (by decide +kernel) (by decide +kernel)

theorem offer6a10_at_495 : NoisePrices offer6a10 495 10 320135803660931299533362243869855354000000000000000 :=
  .one (by decide +kernel) (by decide +kernel)

theorem offer6a10_at_1500 : NoisePrices offer6a10 1500 5 302459122250731177713261418553920022000000000000000 :=
  .one (by decide +kernel) (by decide +kernel)

theorem offer6a10_at_4900 : NoisePrices offer6a10 4900 5 173698111028234486924862000000000000000 :=
  .one (by decide +kernel) (by decide +kernel)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableNoiseSlabs.lean
section

/-! Grouping consecutive noise indices preserves the original expression
in FiniteSeven. The payment uses the leftmost density and the widest
valid two-sided bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false
variable {p : Offer} {a b i n : ℕ} {x : ℤ} {slices : List ℕ}

def Offer.validSlab (p : Offer) (a b : ℕ) : Prop :=
  let l := noiseInt a
  let h := noiseInt b
  a < b ∧ (h ≤ s ∨ s ≤ l) ∧ upperOK (-(l^2)) ∧ p.allowed h h ∧ (s < h ∨ p.allowed (-l) h)
instance (p : Offer) (a b : ℕ) : Decidable (p.validSlab a b) := by
  unfold Offer.validSlab;infer_instance

def Offer.slab (p : Offer) (a b : ℕ) :=
  2000000000000000*density (noiseInt a)*p.addPrice (noiseInt a) (noiseInt b)

theorem noise_step (ha : a ≤ b) : noiseNode 0.002 a ≤ noiseNode 0.002 b :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (by norm_num)

theorem Offer.slab_point (hp : p.valid) (hu : 0 ≤ p.w+p.m₂)
    (hs : p.validSlab a b) (hi : a ≤ i) (hj : i < b) :
    p.realCharge i ≤ cube (p.slab a b) := by
  obtain ⟨_,hh,hd,hr,hl⟩ := hs
  have h := Offer.price hp (by unfold noiseInt;positivity) hh hr
    (fun h => hl.resolve_left (not_lt_of_ge h))
  have hb := density_proof hd
  rw [noise_int] at hb
  rw [noise_int,noise_int] at h
  have hB : 0 ≤ coeff p.w+coeff p.W := by rw [←co_add];exact coeff_pos hp.1
  have hU : 0 ≤ coeff p.w+coeff p.m₂ := by rw [←co_add];exact coeff_pos hu
  have hD := co_gap.ge.trans (co_le hp.2)
  have h₀ : 0 ≤ noiseNode 0.002 a := by unfold noiseNode;positivity
  have h₁ : noiseNode 0.002 b ≤ 1 ∨ 1 ≤ noiseNode 0.002 a := by
    rw [←noise_int,←noise_int,←co_ss]
    exact hh.imp co_le co_le
  have h₂ : noiseNode 0.002 i < noiseNode 0.002 (i+1) := by
    unfold noiseNode
    rw [Nat.cast_succ]
    linarith
  have h₃ := noise_step hi
  have h₄ := noise_step (Nat.succ_le_iff.mpr hj)
  have h₅ := (Geo.bell_order h₀ h₃).trans hb
  have h₆ := (max_le_max (cell_order hB hU hD h₀ h₁ h₃ h₂ h₄) le_rfl).trans h
  have hn : 0 ≤ TableBound.bell (noiseNode 0.002 i) := by
    rw [TableBound.bell_eq,Quad.shape]
    unfold unitFactor
    positivity
  rw [Offer.slab,qu_mul,co_mul,show coeff 2000000000000000 = 0.002 by norm_num [coeff,Fees.Fixed.scale]]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₅ (by norm_num)) h₆ (le_max_right _ _)
    (mul_nonneg (by norm_num) (hn.trans h₅))

theorem cube_count (n : ℕ) (x : ℤ) : cube ((n:ℤ)*x) = n*cube x := by
  rw [cube,cube,Int.cast_mul,Int.cast_natCast]
  ring

theorem Offer.slab_sum (hp : p.valid) (hu : 0 ≤ p.w+p.m₂)
    (hs : p.validSlab a b) :
    (∑ j ∈ Finset.range (b-a), p.realCharge (a+j)) ≤ cube (((b-a:ℕ):ℤ)*p.slab a b) := by
  have hf : (∑ j ∈ Finset.range (b-a), p.realCharge (a+j)) ≤
      ∑ _ ∈ Finset.range (b-a), cube (p.slab a b) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Offer.slab_point hp hu hs (by omega) (by omega)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hf
  rw [cube_count]
  exact hf

def lastKnot (a : ℕ) : List ℕ → ℕ
  | [] => a
  | b::rest => lastKnot b rest

def Offer.grid (p : Offer) (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::rest => decide (p.validSlab a b) && p.grid b rest

def Offer.bill (p : Offer) (a : ℕ) : List ℕ → ℤ
  | [] => 0
  | b::rest => ((b-a:ℕ):ℤ)*p.slab a b + p.bill b rest

theorem Offer.grid_sound (hp : p.valid) (hu : 0 ≤ p.w+p.m₂) (hs : p.grid a slices = true) :
    a ≤ lastKnot a slices ∧
    (∑ j ∈ Finset.range (lastKnot a slices-a), p.realCharge (a+j)) ≤ cube (p.bill a slices) := by
  induction slices generalizing a with
  | nil => simp [lastKnot,Offer.bill,cu_zero]
  | cons b rest ih =>
    rw [Offer.grid,Bool.and_eq_true,decide_eq_true_eq] at hs
    have h₁ : a < b := hs.1.1
    obtain ⟨hb,ih'⟩ := ih hs.2
    rw [lastKnot,Offer.bill,cu_add]
    refine ⟨h₁.le.trans hb,?_⟩
    rw [show lastKnot b rest-a=b-a+(lastKnot b rest-b) by omega,Finset.sum_range_add]
    refine add_le_add (Offer.slab_sum hp hu hs.1) ?_
    simpa only [←Nat.add_assoc,Nat.add_sub_of_le h₁.le] using ih'

theorem Offer.by_slabs (hp : p.valid) (hu : 0 ≤ p.w+p.m₂)
    (hs : p.grid 0 slices = true) (he : lastKnot 0 slices = 5000)
    {v : ℤ} (hb : p.bill 0 slices ≤ v) (hm : p.certificate v x) :
    coeff x ≤ debit p.k.start (coeff p.w) (coeff p.W) (coeff p.X) (coeff p.Y)
      (coeff p.m₁) (coeff p.m₂) (coeff p.V) (coeff p.F) (coeff p.D) := by
  have hc := cu_le hm
  rw [cu_add,cu_add,Offer.base_value,qu_mul,co_mul,co_sub,co_ss,
    show cube (10^42) = 10^(-12:ℤ) by norm_num [cube,Fees.Fixed.scale]] at hc
  have hv := (Offer.grid_sound hp hu hs).2.trans (cu_le hb)
  simp only [he,Nat.sub_zero,Nat.zero_add,Offer.realCharge] at hv
  have close {a b c z r : ℝ} (h₁ : c+b+r ≤ (1-z)*1*1) (h₂ : a ≤ b) :
      z ≤ 1-c-(a+r) := by linarith only [h₁,h₂]
  exact close hc hv

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableCluster0At20.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def row0a20p0 : Trial :=
  ⟨460,900,74,200,0,
    450,4100,2000,190,210,
    112947642922652315,47741459996269543,29945117000295936,41359262277001194,50000000000000000,
    40000000000000000,5317711583753800,24627405416542136,6713790822694373,33590079497122225⟩

theorem row0a20p0_valid : row0a20p0.Valid := by decide +kernel

theorem row0a20p0_likelihood : row0a20p0.Likelihood := by decide +kernel

theorem row0a20p0_flux : row0a20p0.Flux := by decide +kernel

theorem row0a20p0_verified : row0a20p0.claim :=
  Trial.sound row0a20p0_valid row0a20p0_likelihood row0a20p0_flux

theorem row0a20p0_promoted : PartitionTest .late 0.46 0.90 0.093 0.20 0 0.45 (coeff 406491646295721796) (coeff 47741459996269543) (coeff 38393622023152004) (coeff 55525187980701355) 0 21 0 1 := by
  apply PartitionTest.one
  have h := row0a20p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 47741459996269543)) (R:=(coeff 38393622023152004)) (G:=(coeff 55525187980701355)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a20p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a20p1 : Trial :=
  ⟨460,900,74,200,0,
    450,4100,2000,210,310,
    185687208637620068,40927563081947490,36225658797119490,52821687743048056,110000000000000000,
    100000000000000000,7216385054075011,29009273743044479,8855964864521953,41908039358556616⟩

theorem row0a20p1_valid : row0a20p1.Valid := by decide +kernel

theorem row0a20p1_likelihood : row0a20p1.Likelihood := by decide +kernel

theorem row0a20p1_flux : row0a20p1.Flux := by decide +kernel

theorem row0a20p1_verified : row0a20p1.claim :=
  Trial.sound row0a20p1_valid row0a20p1_likelihood row0a20p1_flux

theorem row0a20p1_promoted : PartitionTest .late 0.46 0.90 0.093 0.20 0 0.45 (coeff 406491646295721796) (coeff 47741459996269543) (coeff 38393622023152004) (coeff 55525187980701355) 0 21 1 6 := by
  apply PartitionTest.one
  have h := row0a20p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 47741459996269543)) (R:=(coeff 38393622023152004)) (G:=(coeff 55525187980701355)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a20p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a20p2 : Trial :=
  ⟨460,900,74,200,0,
    450,4100,2000,310,450,
    288726409498649339,19388921844994193,33355848407897313,51430701815477916,200000000000000000,
    200000000000000000,9305282227642982,24050566180254331,9305282227642982,39062506630005000⟩

theorem row0a20p2_valid : row0a20p2.Valid := by decide +kernel

theorem row0a20p2_likelihood : row0a20p2.Likelihood := by decide +kernel

theorem row0a20p2_flux : row0a20p2.Flux := by decide +kernel

theorem row0a20p2_verified : row0a20p2.claim :=
  Trial.sound row0a20p2_valid row0a20p2_likelihood row0a20p2_flux

theorem row0a20p2_promoted : PartitionTest .late 0.46 0.90 0.093 0.20 0 0.45 (coeff 406491646295721796) (coeff 47741459996269543) (coeff 38393622023152004) (coeff 55525187980701355) 0 21 6 13 := by
  apply PartitionTest.one
  have h := row0a20p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 47741459996269543)) (R:=(coeff 38393622023152004)) (G:=(coeff 55525187980701355)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a20p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a20p3 : Trial :=
  ⟨460,900,74,200,0,
    450,4100,2000,450,610,
    406491646295721796,7258855605904389,31515215805685067,51840606183190373,310000000000000000,
    310000000000000000,10614186370018696,20901029435666371,10614186370018696,35995615658996107⟩

theorem row0a20p3_valid : row0a20p3.Valid := by decide +kernel

theorem row0a20p3_likelihood : row0a20p3.Likelihood := by decide +kernel

theorem row0a20p3_flux : row0a20p3.Flux := by decide +kernel

theorem row0a20p3_verified : row0a20p3.claim :=
  Trial.sound row0a20p3_valid row0a20p3_likelihood row0a20p3_flux

theorem row0a20p3_promoted : PartitionTest .late 0.46 0.90 0.093 0.20 0 0.45 (coeff 406491646295721796) (coeff 47741459996269543) (coeff 38393622023152004) (coeff 55525187980701355) 0 21 13 21 := by
  apply PartitionTest.one
  have h := row0a20p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 47741459996269543)) (R:=(coeff 38393622023152004)) (G:=(coeff 55525187980701355)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a20p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block0a20_source : WideSource .late 0.46 0.90 0.093 0.20 0 0.45 (coeff 406491646295721796) (coeff 47741459996269543) (coeff 38393622023152004) (coeff 55525187980701355) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=1) (by decide) row0a20p0_promoted (PartitionTest.horizontal (y:=6) (by decide) row0a20p1_promoted (PartitionTest.horizontal (y:=13) (by decide) row0a20p2_promoted row0a20p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
