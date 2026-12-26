/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP66CutBase_T
public import WitsBenchmark.CP60Switch

@[expose] public section

-- V14RankMirror.lean
section
/-! Upper half-curvature on the initial branches. Pair opposite noise
values at the signal being tested. This removes any mesh in the signal
variable. The penalty is 2.2 times the actual risk at that signal. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Initial
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low
open Adjacent Outer.Debit
set_option maxRecDepth 50000
set_option maxHeartbeats 9500000
set_option Elab.async false
set_option autoImplicit false
variable {f : ℝ → ℝ} {a b c d x y z u v ℓ r q L R₀ A M X Y : ℝ}

def crossing (z v : ℝ) : ℝ := (z^2-5.4)/2*v^2-2*z*v
def charge (f : ℝ → ℝ) (z : ℝ) := crossing z (f z)+crossing z (-f (-z))

def Cap (M z q c : ℝ) : Prop :=
  1 ≤ c ∧ z < q ∧ 0 ≤ (q-z)*(c-q)+1 ∧
    M ≤ (q-z)*(c-0.35)*Real.exp (q^2/2-q*z-0.35*z-0.35^2/2)

def OneWing (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ ⦃z r q c⦄, z ∈ Icc 0 r → Cap M r q c → f z ≤ c

structure Paired (f : ℝ → ℝ) (L R₀ : ℝ) : Prop where
  order : Monotone f
  zero : |f 0| ≤ 1
  left : OneWing (fun x => -f (-x)) L
  right : OneWing f R₀

theorem tangent (hv : 0 ≤ v) (hz : z ≤ r) (hq : r < q)
    (hc : 0 ≤ (q-r)*(c-q)+1) :
    max (v-c) 0 * Real.exp (v*z-v^2/2) ≤
      Real.exp (q*r-q^2/2)/(q-r) := by
  have hp := sub_pos.mpr hq
  rw [le_div_iff₀ hp,mul_right_comm]
  have h : max (v-c) 0 * (q-r) ≤ Real.exp ((q-r)*(v-q)) := by
    rcases le_total v c with hx|hx
    · rw [max_eq_right (sub_nonpos.mpr hx),zero_mul]
      exact (Real.exp_pos _).le
    rw [max_eq_left (sub_nonneg.mpr hx)]
    linarith only [Real.add_one_le_exp ((q-r)*(v-q)),hc]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [sq_nonneg (v-q),mul_le_mul_of_nonneg_left hz hv]

theorem Cap.lower_bound (h : Cap M r q c) (hz : z ∈ Icc 0 r) (hm : 0 ≤ M)
    (v : ℝ) : M*max (v-c) 0*Real.exp (v*z-v^2/2) ≤
      (c-0.35)*Real.exp (-0.35*r-0.35^2/2) := by
  have hp : 0 < c-0.35 := by linarith only [h.1]
  rcases le_or_gt 0 v with hv|hv
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (tangent hv hz.2 h.2.1
      (by linarith only [h.2.2.1])) hm).trans ?_
    rw [←mul_div_assoc,div_le_iff₀ (sub_pos.mpr h.2.1)]
    refine (mul_le_mul_of_nonneg_right h.2.2.2 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,←Real.exp_add,show q^2/2-q*r-0.35*r-0.35^2/2+(q*r-q^2/2)=
      -0.35*r-0.35^2/2 by ring]
    ring
  rw [max_eq_right (by linarith only [h.1,hv] : v-c ≤ 0),mul_zero,zero_mul]
  positivity

theorem constant_floor (hz : z ∈ Icc 0 r) (hc : 1 ≤ c)
    (hv : |v| ≤ 0.35) :
    (c-0.35)*Real.exp (-0.35*r-0.35^2/2) ≤ (c-v)*Real.exp (v*z-v^2/2) := by
  refine mul_le_mul (by linarith only [(abs_le.mp hv).2]) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (by linarith only [(abs_le.mp hv).2,hc])
  have he := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs] at he
  linarith only [hz.2,he,mul_le_mul_of_nonneg_right (abs_le.mp hv).1 hz.1]

def family (a l x : ℝ) := a*x^2-2*l*x

theorem large (hx : 1 ≤ x) (hX : x ≤ X) (ha : 0 ≤ A) :
    family A ℓ x ≤ max (family A ℓ 1) (family A ℓ X) := by
  rcases le_total (A*(x+1)) (2*ℓ) with h|h
  · apply le_max_of_le_left
    unfold family
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx)]
  apply le_max_of_le_right
  unfold family
  have hs : 2*ℓ ≤ A*(X+x) := h.trans (mul_le_mul_of_nonneg_left (by linarith only [hx,hX]) ha)
  linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hX)]

def peak (A ℓ X Y : ℝ) :=
  max (max (2*A) (family A ℓ X+A+2*ℓ))
    (max (family A ℓ Y+A+2*ℓ) (family A ℓ X+family A ℓ Y))

theorem paired_peak (hx : x ∈ Icc (-1) X) (hy : y ∈ Icc (-1) Y)
    (h : 0 ≤ x+y) (ha : 0 ≤ A) (hl : 0 ≤ ℓ) :
    family A ℓ x+family A ℓ y ≤ peak A ℓ X Y := by
  let m := peak A ℓ X Y
  have h₁ : 2*A ≤ m := (le_max_left ..).trans (le_max_left ..)
  have h₂ : family A ℓ X+A+2*ℓ ≤ m := (le_max_right ..).trans (le_max_left ..)
  have h₃ : family A ℓ Y+A+2*ℓ ≤ m := (le_max_left ..).trans (le_max_right ..)
  have h₄ : family A ℓ X+family A ℓ Y ≤ m := (le_max_right ..).trans (le_max_right ..)
  have hf (v : ℝ) (hv : -1 ≤ v) (hv' : v ≤ 1) : family A ℓ v ≤ A-2*ℓ*v := by
    have hh : v^2 ≤ 1^2 := sq_le_sq.mpr (by simpa only [abs_one] using abs_le.mpr ⟨hv,hv'⟩)
    unfold family
    linarith only [mul_le_mul_of_nonneg_left hh ha]
  have he : family A ℓ 1 = A-2*ℓ := by unfold family;ring
  change _ ≤ m
  rcases le_total x 1 with hx'|hx'
  · have hx₀ := hf x hx.1 hx'
    rcases le_total y 1 with hy'|hy'
    · linarith only [hx₀,hf y hy.1 hy',mul_nonneg hl h,h₁]
    rcases le_max_iff.mp (large hy' hy.2 ha (ℓ:=ℓ)) with hv|hv
    · linarith only [hv,he,hx₀,mul_le_mul_of_nonneg_left hx.1 hl,h₁]
    linarith only [hv,hx₀,mul_le_mul_of_nonneg_left hx.1 hl,h₃]
  have hxx := le_max_iff.mp (large hx' hx.2 ha (ℓ:=ℓ))
  rcases le_total y 1 with hy'|hy'
  · have hy₀ := hf y hy.1 hy'
    rcases hxx with hv|hv
    · linarith only [hv,he,hy₀,mul_le_mul_of_nonneg_left hy.1 hl,h₁]
    linarith only [hv,hy₀,mul_le_mul_of_nonneg_left hy.1 hl,h₂]
  rcases le_max_iff.mp (large hy' hy.2 ha (ℓ:=ℓ)) with hv|hv <;>
    rcases hxx with hw|hw <;> linarith only [hv,hw,he,h₁,h₂,h₃,h₄,hl]

end Wits.Gaussian.V14.Inward.Reach.Joint.Initial

end
end
-- V14RankMirrorGrid.lean
section
/-! Integer upper sums. The two tangents and the total cost of each
noise cell are verified by integer inequalities, including the Gaussian
density bound on the entire cell. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Initial
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Adjacent
open Outer.Gap
set_option maxRecDepth 80000
set_option maxHeartbeats 10500000
set_option Elab.async false
set_option autoImplicit false
variable {f : ℝ → ℝ} {a b c d x y z u v ℓ r q L R₀ A M X Y : ℝ}

def knot (i : ℕ) : ℤ := 2000+25*i
def T (k : ℤ) : ℝ := (k:ℝ)/1000

def proposal (m r j c : ℤ) : Prop :=
  1000 ≤ c ∧ r < j ∧ 0 ≤ (j-r)*(c-j)+1000000 ∧
    m*1000*unit ≤ (j-r)*(c-350)*Lift.e (j^2-2*j*r-700*r-122500)

def square (r : ℤ) := max 0 (r^2-5400000)
def fee (a l x : ℤ) := a*x^2-4000000*l*x
def cost (l r x y : ℤ) :=
  let a := square r
  max (max (2000000*a) (fee a l x+1000000*a+4000000000*l))
    (max (fee a l y+1000000*a+4000000000*l) (fee a l x+fee a l y))

structure Offer where
  j : ℤ
  c : ℤ
  k : ℤ
  d : ℤ
  price : ℤ

def Offered (m n l r : ℤ) (s : Offer) : Prop :=
  proposal m r s.j s.c ∧ proposal n r s.k s.d ∧
    0 ≤ s.price ∧ 399*unit*cost l r s.c s.d ≤ 80000*s.price*Lift.e (l^2)

variable {m n l i k j r₀ c₀ : ℤ} {s : Offer}

theorem proposal_sound (h : proposal m r₀ j c₀) : Cap (T m) (T r₀) (T j) (T c₀) := by
  have h₁ : 1000 ≤ (c₀:ℝ) := by exact_mod_cast h.1
  have h₂ : (r₀:ℝ) < j := by exact_mod_cast h.2.1
  have h₃ : 0 ≤ ((j:ℝ)-r₀)*(c₀-j)+1000000 := by exact_mod_cast h.2.2.1
  have hv : (m:ℝ)*1000*unit ≤ ((j:ℝ)-r₀)*(c₀-350)*
      (Lift.e (j^2-2*j*r₀-700*r₀-122500):ℝ) := by exact_mod_cast h.2.2.2
  have he := Lift.down (j^2-2*j*r₀-700*r₀-122500)
  change (Lift.e _:ℝ)/unit ≤ _ at he
  rw [div_le_iff₀ unit_pos] at he
  push_cast at he
  have hh := hv.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (sub_nonneg.mpr h₂.le) (by linarith only [h₁])))
  have hq : (m:ℝ)*1000 ≤ ((j:ℝ)-r₀)*(c₀-350)*
      Real.exp (((j:ℝ)^2-2*j*r₀-700*r₀-122500)/2000000) := by
    apply le_of_mul_le_mul_right _ unit_pos
    linarith only [hh]
  unfold Cap T
  refine ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],?_⟩
  rw [show ((j:ℝ)/1000)^2/2-j/1000*(r₀/1000)-0.35*(r₀/1000)-0.35^2/2 =
      ((j:ℝ)^2-2*j*r₀-700*r₀-122500)/2000000 by ring]
  linarith only [hq]

theorem scaled_cost (l r x y : ℤ) :
    (cost l r x y:ℝ)/2000000000000 =
      peak (max 0 (((T r)^2-5.4)/2)) (T l) (T x) (T y) := by
  have hq : (square r:ℝ) = 2000000*max 0 (((T r)^2-5.4)/2) := by
    unfold square T
    push_cast
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2000000)]
    congr 1 <;> ring
  unfold cost peak family fee
  dsimp only
  push_cast
  rw [hq]
  unfold T
  rw [←max_div_div_right (by norm_num),←max_div_div_right (by norm_num),←max_div_div_right (by norm_num)]
  congr 2 <;> ring

theorem pair_bound (h : Paired f L R₀) (hz : z ∈ Icc ℓ r) (hl : 0 ≤ ℓ)
    (hX : Cap L r u X) (hY : Cap R₀ r v Y) :
    charge f z ≤ peak (max 0 ((r^2-5.4)/2)) ℓ X Y := by
  let A := max 0 ((r^2-5.4)/2)
  let x := -f (-z)
  let y := f z
  have hz' : z ∈ Icc 0 r := ⟨hl.trans hz.1,hz.2⟩
  have h₁ : x ∈ Icc (-1) X := ⟨by
      unfold x
      linarith only [(abs_le.mp h.zero).2,h.order (neg_nonpos.mpr hz'.1)],
      h.left hz' hX⟩
  have h₂ : y ∈ Icc (-1) Y := ⟨(abs_le.mp h.zero).1.trans (h.order hz'.1),h.right hz' hY⟩
  have h₃ : 0 ≤ x+y := by
    unfold x y
    linarith only [h.order ((neg_nonpos.mpr hz'.1).trans hz'.1)]
  have h₄ : (z^2-5.4)/2 ≤ A :=
    le_max_of_le_right (by linarith only [pow_le_pow_left₀ hz'.1 hz.2 2])
  refine le_trans ?_ (paired_peak h₁ h₂ h₃ (le_max_left ..) hl)
  change crossing z y+crossing z x ≤ family A ℓ x+family A ℓ y
  unfold family crossing
  calc
    _ = (z^2-5.4)/2*(x^2+y^2)-2*(z*(x+y)) := by ring
    _ ≤ A*(x^2+y^2)-2*(ℓ*(x+y)) := sub_le_sub
      (mul_le_mul_of_nonneg_right h₄ (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz.1 h₃) (by norm_num : (0:ℝ) ≤ 2))
    _ = _ := by ring

theorem charge_cell (h : Paired f (T m) (T n)) (hs : Offered m n l r₀ s)
    (hz : z ∈ Icc (T l) (T r₀)) (hl : 0 ≤ T l) :
    charge f z*gaussianPDFReal 0 1 z ≤ 40*(s.price:ℝ)/10^12 := by
  have hv := pair_bound h hz hl (proposal_sound hs.1) (proposal_sound hs.2.1)
  rw [←scaled_cost] at hv
  have hb : (s.price:ℝ) ≥ 0 := by exact_mod_cast hs.2.2.1
  have hh : 399*(unit:ℝ)*cost l r₀ s.c s.d ≤
      80000*(s.price:ℝ)*Lift.e (l^2) := by exact_mod_cast hs.2.2.2
  have he : (Lift.e (l^2):ℝ)/unit ≤ Real.exp (z^2/2) := by
    refine (Lift.down (l^2)).trans (Real.exp_le_exp.mpr ?_)
    have hw := pow_le_pow_left₀ hl hz.1 2
    unfold T at hw
    push_cast
    linarith only [hw]
  have hq := hh.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ unit_pos).mp he)
    (by positivity))
  have ha : 399*(cost l r₀ s.c s.d:ℝ) ≤ 80000*s.price*Real.exp (z^2/2) := by
    apply le_of_mul_le_mul_right _ unit_pos
    linarith only [hq]
  have hn : unitFactor ≤ 0.399 := Lift.normal_high.le.trans (by norm_num)
  rw [Wits.Gaussian.normalize,Wits.Gaussian.W,zero_sub,neg_sq,neg_div,
    Real.exp_neg,←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  rcases le_total (charge f z) 0 with hw|hw
  · exact (mul_nonpos_of_nonpos_of_nonneg hw norm_pos.le).trans (by positivity)
  refine (mul_le_mul_of_nonneg_left hn hw).trans ?_
  linarith only [ha,hv]

end Wits.Gaussian.V14.Inward.Reach.Joint.Initial

end
end
-- V14RankMirrorRows.lean
section
/-! Exact certificates for the 320 noise intervals of each of the
two initial branch families. Generated by first/generate.py. -/
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Initial
set_option maxRecDepth 90000
set_option maxHeartbeats 20000000
set_option Elab.async false
set_option autoImplicit false

def centerGrid (i : ℕ) : Offer :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then ⟨4000,3494,4000,3494,1⟩ else ⟨4043,3542,4043,3542,1⟩) else (if i < 3 then ⟨4086,3589,4086,3589,1⟩ else (if i < 4 then ⟨4130,3638,4130,3638,1⟩ else ⟨4173,3685,4173,3685,1⟩))) else (if i < 7 then (if i < 6 then ⟨4217,3734,4217,3734,1⟩ else ⟨4261,3782,4261,3782,1⟩) else (if i < 8 then ⟨4305,3830,4305,3830,1⟩ else (if i < 9 then ⟨4350,3880,4350,3880,1⟩ else ⟨4394,3928,4394,3928,1⟩)))) else (if i < 15 then (if i < 12 then (if i < 11 then ⟨4439,3977,4439,3977,1⟩ else ⟨4484,4027,4484,4027,1⟩) else (if i < 13 then ⟨4529,4076,4529,4076,3984067⟩ else (if i < 14 then ⟨4574,4125,4574,4125,81890316⟩ else ⟨4620,4175,4620,4175,151725339⟩))) else (if i < 17 then (if i < 16 then ⟨4665,4224,4665,4224,213978116⟩ else ⟨4711,4274,4711,4274,269123284⟩) else (if i < 18 then ⟨4757,4324,4757,4324,317620540⟩ else (if i < 19 then ⟨4803,4374,4803,4374,359914171⟩ else ⟨4849,4424,4849,4424,396432624⟩))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then ⟨4896,4475,4896,4475,427588195⟩ else ⟨4942,4524,4942,4524,453776774⟩) else (if i < 23 then ⟨4989,4575,4989,4575,475377746⟩ else (if i < 24 then ⟨5035,4625,5035,4625,492753864⟩ else ⟨5082,4675,5082,4675,506251252⟩))) else (if i < 27 then (if i < 26 then ⟨5129,4726,5129,4726,516199483⟩ else ⟨5176,4777,5176,4777,522911668⟩) else (if i < 28 then ⟨5223,4827,5223,4827,693602681⟩ else (if i < 29 then ⟨5271,4879,5271,4879,1088064480⟩ else ⟨5318,4929,5318,4929,1445578715⟩)))) else (if i < 35 then (if i < 32 then (if i < 31 then ⟨5366,4981,5366,4981,1772247129⟩ else ⟨5413,5031,5413,5031,2064129525⟩) else (if i < 33 then ⟨5461,5082,5461,5082,2326621085⟩ else (if i < 34 then ⟨5509,5133,5509,5133,2559728624⟩ else ⟨5557,5185,5557,5185,3081355241⟩))) else (if i < 37 then (if i < 36 then ⟨5605,5236,5605,5236,3568629084⟩ else ⟨5653,5287,5653,5287,4000384192⟩) else (if i < 38 then ⟨5701,5338,5701,5338,4379495891⟩ else (if i < 39 then ⟨5749,5389,5749,5389,4708837021⟩ else ⟨5797,5440,5797,5440,4991264925⟩)))))) else (if i < 60 then (if i < 50 then (if i < 45 then (if i < 42 then (if i < 41 then ⟨5846,5492,5846,5492,5232844406⟩ else ⟨5894,5543,5894,5543,5429864102⟩) else (if i < 43 then ⟨5943,5595,5943,5595,5591484728⟩ else (if i < 44 then ⟨5991,5646,5991,5646,5714019781⟩ else ⟨6040,5697,6040,5697,5803293313⟩))) else (if i < 47 then (if i < 46 then ⟨6089,5749,6089,5749,5864838111⟩ else ⟨6138,5801,6138,5801,5897995099⟩) else (if i < 48 then ⟨6186,5852,6186,5852,5902295959⟩ else (if i < 49 then ⟨6235,5903,6235,5903,5883022540⟩ else ⟨6284,5955,6284,5955,5845050536⟩)))) else (if i < 55 then (if i < 52 then (if i < 51 then ⟨6333,6006,6333,6006,5785055958⟩ else ⟨6383,6059,6383,6059,5712801140⟩) else (if i < 53 then ⟨6432,6111,6432,6111,5622434015⟩ else (if i < 54 then ⟨6481,6162,6481,6162,5516031234⟩ else ⟨6530,6214,6530,6214,5400029446⟩))) else (if i < 57 then (if i < 56 then ⟨6579,6265,6579,6265,5271495219⟩ else ⟨6629,6317,6629,6317,5136303685⟩) else (if i < 58 then ⟨6678,6369,6678,6369,4993644048⟩ else (if i < 59 then ⟨6728,6421,6728,6421,4844837323⟩ else ⟨6777,6472,6777,6472,4689330673⟩))))) else (if i < 70 then (if i < 65 then (if i < 62 then (if i < 61 then ⟨6827,6525,6827,6525,4533601221⟩ else ⟨6876,6576,6876,6576,4371744751⟩) else (if i < 63 then ⟨6926,6628,6926,6628,4209808188⟩ else (if i < 64 then ⟨6975,6679,6975,6679,4045524990⟩ else ⟨7025,6731,7025,6731,3882673583⟩))) else (if i < 67 then (if i < 66 then ⟨7075,6784,7075,6784,3721747477⟩ else ⟨7125,6836,7125,6836,3560726138⟩) else (if i < 68 then ⟨7174,6887,7174,6887,3400406844⟩ else (if i < 69 then ⟨7224,6939,7224,6939,3243690078⟩ else ⟨7274,6991,7274,6991,3089802050⟩)))) else (if i < 75 then (if i < 72 then (if i < 71 then ⟨7324,7043,7324,7043,2939138859⟩ else ⟨7374,7095,7374,7095,2792041712⟩) else (if i < 73 then ⟨7424,7147,7424,7147,2648800762⟩ else (if i < 74 then ⟨7474,7199,7474,7199,2509658553⟩ else ⟨7524,7250,7524,7250,2374065465⟩))) else (if i < 77 then (if i < 76 then ⟨7574,7302,7574,7302,2243722992⟩ else ⟨7624,7354,7624,7354,2117952406⟩) else (if i < 78 then ⟨7674,7406,7674,7406,1996839098⟩ else (if i < 79 then ⟨7724,7458,7724,7458,1880437104⟩ else ⟨7774,7510,7774,7510,1768772061⟩))))))) else (if i < 120 then (if i < 100 then (if i < 90 then (if i < 85 then (if i < 82 then (if i < 81 then ⟨7824,7561,7824,7561,1661350697⟩ else ⟨7875,7614,7875,7614,1559628861⟩) else (if i < 83 then ⟨7925,7666,7925,7666,1462083663⟩ else (if i < 84 then ⟨7975,7717,7975,7717,1368750942⟩ else ⟨8025,7769,8025,7769,1280371647⟩))) else (if i < 87 then (if i < 86 then ⟨8075,7821,8075,7821,1196428194⟩ else ⟨8126,7873,8126,7873,1116816794⟩) else (if i < 88 then ⟨8176,7925,8176,7925,1041423572⟩ else (if i < 89 then ⟨8226,7977,8226,7977,970126174⟩ else ⟨8277,8029,8277,8029,902795382⟩)))) else (if i < 95 then (if i < 92 then (if i < 91 then ⟨8327,8081,8327,8081,839296589⟩ else ⟨8377,8132,8377,8132,779280963⟩) else (if i < 93 then ⟨8428,8185,8428,8185,723236827⟩ else (if i < 94 then ⟨8478,8236,8478,8236,670212798⟩ else ⟨8528,8288,8528,8288,620644328⟩))) else (if i < 97 then (if i < 96 then ⟨8579,8340,8579,8340,574193732⟩ else ⟨8629,8392,8629,8392,530717328⟩) else (if i < 98 then ⟨8680,8444,8680,8444,490072930⟩ else (if i < 99 then ⟨8730,8495,8730,8495,452005063⟩ else ⟨8780,8547,8780,8547,416616651⟩))))) else (if i < 110 then (if i < 105 then (if i < 102 then (if i < 101 then ⟨8831,8599,8831,8599,383647258⟩ else ⟨8881,8651,8881,8651,352965827⟩) else (if i < 103 then ⟨8932,8703,8932,8703,324445036⟩ else (if i < 104 then ⟨8982,8754,8982,8754,297888288⟩ else ⟨9033,8807,9033,8807,273396270⟩))) else (if i < 107 then (if i < 106 then ⟨9083,8858,9083,8858,250573649⟩ else ⟨9134,8910,9134,8910,229510438⟩) else (if i < 108 then ⟨9185,8963,9185,8963,210084420⟩ else (if i < 109 then ⟨9235,9014,9235,9014,192043837⟩ else ⟨9286,9066,9286,9066,175442867⟩)))) else (if i < 115 then (if i < 112 then (if i < 111 then ⟨9336,9117,9336,9117,160101865⟩ else ⟨9387,9169,9387,9169,146012025⟩) else (if i < 113 then ⟨9437,9221,9437,9221,133049099⟩ else (if i < 114 then ⟨9488,9273,9488,9273,121134611⟩ else ⟨9539,9325,9539,9325,110194368⟩))) else (if i < 117 then (if i < 116 then ⟨9589,9376,9589,9376,100135651⟩ else ⟨9640,9428,9640,9428,90940114⟩) else (if i < 118 then ⟨9690,9480,9690,9480,82520587⟩ else (if i < 119 then ⟨9741,9532,9741,9532,74818805⟩ else ⟨9792,9584,9792,9584,67780141⟩)))))) else (if i < 140 then (if i < 130 then (if i < 125 then (if i < 122 then (if i < 121 then ⟨9842,9635,9842,9635,61339966⟩ else ⟨9893,9687,9893,9687,55478772⟩) else (if i < 123 then ⟨9944,9739,9944,9739,50136941⟩ else (if i < 124 then ⟨9994,9790,9994,9790,45263094⟩ else ⟨10045,9842,10045,9842,40839022⟩))) else (if i < 127 then (if i < 126 then ⟨10095,9893,10095,9893,36809984⟩ else ⟨10146,9945,10146,9945,33159050⟩) else (if i < 128 then ⟨10197,9997,10197,9997,29846460⟩ else (if i < 129 then ⟨10247,10048,10247,10048,26837876⟩ else ⟨10298,10100,10298,10100,24118575⟩)))) else (if i < 135 then (if i < 132 then (if i < 131 then ⟨10349,10152,10349,10152,21657732⟩ else ⟨10400,10204,10400,10204,19432706⟩) else (if i < 133 then ⟨10450,10255,10450,10255,17419062⟩ else (if i < 134 then ⟨10501,10307,10501,10307,15605107⟩ else ⟨10552,10359,10552,10359,13969179⟩))) else (if i < 137 then (if i < 136 then ⟨10602,10410,10602,10410,12492541⟩ else ⟨10653,10462,10653,10462,11165618⟩) else (if i < 138 then ⟨10704,10514,10704,10514,9971944⟩ else (if i < 139 then ⟨10754,10565,10754,10565,8897274⟩ else ⟨10805,10617,10805,10617,7933915⟩))))) else (if i < 150 then (if i < 145 then (if i < 142 then (if i < 141 then ⟨10856,10669,10856,10669,7069455⟩ else ⟨10907,10721,10907,10721,6294382⟩) else (if i < 143 then ⟨10957,10772,10957,10772,5598938⟩ else (if i < 144 then ⟨11008,10824,11008,10824,4977523⟩ else ⟨11059,10875,11059,10875,4420881⟩))) else (if i < 147 then (if i < 146 then ⟨11109,10926,11109,10926,3923533⟩ else ⟨11160,10978,11160,10978,3480181⟩) else (if i < 148 then ⟨11211,11030,11211,11030,3084607⟩ else (if i < 149 then ⟨11262,11082,11262,11082,2731947⟩ else ⟨11312,11133,11312,11133,2417344⟩)))) else (if i < 155 then (if i < 152 then (if i < 151 then ⟨11363,11185,11363,11185,2137775⟩ else ⟨11414,11236,11414,11236,1888781⟩) else (if i < 153 then ⟨11464,11287,11464,11287,1667551⟩ else (if i < 154 then ⟨11515,11339,11515,11339,1471414⟩ else ⟨11566,11391,11566,11391,1297385⟩))) else (if i < 157 then (if i < 156 then ⟨11617,11443,11617,11443,1143094⟩ else ⟨11667,11493,11667,11493,1006047⟩) else (if i < 158 then ⟨11718,11545,11718,11545,885099⟩ else (if i < 159 then ⟨11769,11597,11769,11597,778120⟩ else ⟨11820,11649,11820,11649,683570⟩)))))))) else (if i < 240 then (if i < 200 then (if i < 180 then (if i < 170 then (if i < 165 then (if i < 162 then (if i < 161 then ⟨11870,11699,11870,11699,599857⟩ else ⟨11921,11751,11921,11751,526198⟩) else (if i < 163 then ⟨11972,11803,11972,11803,461248⟩ else (if i < 164 then ⟨12023,11855,12023,11855,404020⟩ else ⟨12073,11905,12073,11905,353512⟩))) else (if i < 167 then (if i < 166 then ⟨12124,11957,12124,11957,309202⟩ else ⟨12175,12009,12175,12009,270250⟩) else (if i < 168 then ⟨12226,12061,12226,12061,236035⟩ else (if i < 169 then ⟨12276,12111,12276,12111,205932⟩ else ⟨12327,12163,12327,12163,179600⟩)))) else (if i < 175 then (if i < 172 then (if i < 171 then ⟨12378,12215,12378,12215,156523⟩ else ⟨12428,12265,12428,12265,136266⟩) else (if i < 173 then ⟨12479,12317,12479,12317,118587⟩ else (if i < 174 then ⟨12530,12369,12530,12369,103127⟩ else ⟨12581,12420,12581,12420,89603⟩))) else (if i < 177 then (if i < 176 then ⟨12631,12471,12631,12471,77798⟩ else ⟨12682,12523,12682,12523,67510⟩) else (if i < 178 then ⟨12733,12574,12733,12574,58532⟩ else (if i < 179 then ⟨12784,12626,12784,12626,50720⟩ else ⟨12834,12677,12834,12677,43913⟩))))) else (if i < 190 then (if i < 185 then (if i < 182 then (if i < 181 then ⟨12885,12728,12885,12728,37992⟩ else ⟨12936,12780,12936,12780,32851⟩) else (if i < 183 then ⟨12987,12832,12987,12832,28386⟩ else (if i < 184 then ⟨13037,12882,13037,12882,24503⟩ else ⟨13088,12934,13088,12934,21142⟩))) else (if i < 187 then (if i < 186 then ⟨13139,12985,13139,12985,18227⟩ else ⟨13190,13037,13190,13037,15705⟩) else (if i < 188 then ⟨13240,13088,13240,13088,13521⟩ else (if i < 189 then ⟨13291,13139,13291,13139,11632⟩ else ⟨13342,13191,13342,13191,10002⟩)))) else (if i < 195 then (if i < 192 then (if i < 191 then ⟨13392,13241,13392,13241,8591⟩ else ⟨13443,13293,13443,13293,7376⟩) else (if i < 193 then ⟨13494,13345,13494,13345,6329⟩ else (if i < 194 then ⟨13545,13396,13545,13396,5426⟩ else ⟨13595,13447,13595,13447,4649⟩))) else (if i < 197 then (if i < 196 then ⟨13646,13498,13646,13498,3980⟩ else ⟨13697,13550,13697,13550,3405⟩) else (if i < 198 then ⟨13748,13601,13748,13601,2911⟩ else (if i < 199 then ⟨13798,13652,13798,13652,2487⟩ else ⟨13849,13703,13849,13703,2123⟩)))))) else (if i < 220 then (if i < 210 then (if i < 205 then (if i < 202 then (if i < 201 then ⟨13900,13755,13900,13755,1812⟩ else ⟨13950,13806,13950,13806,1545⟩) else (if i < 203 then ⟨14001,13857,14001,13857,1316⟩ else (if i < 204 then ⟨14052,13909,14052,13909,1121⟩ else ⟨14103,13960,14103,13960,954⟩))) else (if i < 207 then (if i < 206 then ⟨14153,14011,14153,14011,811⟩ else ⟨14204,14062,14204,14062,689⟩) else (if i < 208 then ⟨14255,14114,14255,14114,585⟩ else (if i < 209 then ⟨14305,14164,14305,14164,496⟩ else ⟨14356,14216,14356,14216,421⟩)))) else (if i < 215 then (if i < 212 then (if i < 211 then ⟨14407,14267,14407,14267,357⟩ else ⟨14458,14319,14458,14319,302⟩) else (if i < 213 then ⟨14508,14369,14508,14369,256⟩ else (if i < 214 then ⟨14559,14421,14559,14421,216⟩ else ⟨14610,14472,14610,14472,183⟩))) else (if i < 217 then (if i < 216 then ⟨14660,14523,14660,14523,154⟩ else ⟨14711,14574,14711,14574,130⟩) else (if i < 218 then ⟨14762,14626,14762,14626,110⟩ else (if i < 219 then ⟨14813,14677,14813,14677,93⟩ else ⟨14863,14728,14863,14728,78⟩))))) else (if i < 230 then (if i < 225 then (if i < 222 then (if i < 221 then ⟨14914,14779,14914,14779,66⟩ else ⟨14965,14831,14965,14831,56⟩) else (if i < 223 then ⟨15015,14881,15015,14881,47⟩ else (if i < 224 then ⟨15066,14933,15066,14933,39⟩ else ⟨15117,14984,15117,14984,33⟩))) else (if i < 227 then (if i < 226 then ⟨15167,15034,15167,15034,28⟩ else ⟨15218,15086,15218,15086,23⟩) else (if i < 228 then ⟨15269,15137,15269,15137,20⟩ else (if i < 229 then ⟨15319,15188,15319,15188,17⟩ else ⟨15370,15239,15370,15239,14⟩)))) else (if i < 235 then (if i < 232 then (if i < 231 then ⟨15421,15291,15421,15291,12⟩ else ⟨15471,15341,15471,15341,10⟩) else (if i < 233 then ⟨15522,15393,15522,15393,8⟩ else (if i < 234 then ⟨15573,15444,15573,15444,7⟩ else ⟨15624,15495,15624,15495,6⟩))) else (if i < 237 then (if i < 236 then ⟨15674,15546,15674,15546,5⟩ else ⟨15725,15597,15725,15597,4⟩) else (if i < 238 then ⟨15776,15649,15776,15649,4⟩ else (if i < 239 then ⟨15826,15699,15826,15699,3⟩ else ⟨15877,15751,15877,15751,3⟩))))))) else (if i < 280 then (if i < 260 then (if i < 250 then (if i < 245 then (if i < 242 then (if i < 241 then ⟨15928,15802,15928,15802,2⟩ else ⟨15978,15852,15978,15852,2⟩) else (if i < 243 then ⟨16029,15904,16029,15904,2⟩ else (if i < 244 then ⟨16080,15955,16080,15955,2⟩ else ⟨16130,16006,16130,16006,1⟩))) else (if i < 247 then (if i < 246 then ⟨16181,16057,16181,16057,1⟩ else ⟨16232,16108,16232,16108,1⟩) else (if i < 248 then ⟨16282,16159,16282,16159,1⟩ else (if i < 249 then ⟨16333,16210,16333,16210,1⟩ else ⟨16383,16261,16383,16261,1⟩)))) else (if i < 255 then (if i < 252 then (if i < 251 then ⟨16434,16312,16434,16312,1⟩ else ⟨16485,16363,16485,16363,1⟩) else (if i < 253 then ⟨16535,16414,16535,16414,1⟩ else (if i < 254 then ⟨16586,16465,16586,16465,1⟩ else ⟨16637,16516,16637,16516,1⟩))) else (if i < 257 then (if i < 256 then ⟨16687,16567,16687,16567,1⟩ else ⟨16738,16618,16738,16618,1⟩) else (if i < 258 then ⟨16789,16670,16789,16670,1⟩ else (if i < 259 then ⟨16839,16720,16839,16720,1⟩ else ⟨16890,16771,16890,16771,1⟩))))) else (if i < 270 then (if i < 265 then (if i < 262 then (if i < 261 then ⟨16941,16823,16941,16823,1⟩ else ⟨16991,16873,16991,16873,1⟩) else (if i < 263 then ⟨17042,16924,17042,16924,1⟩ else (if i < 264 then ⟨17092,16975,17092,16975,1⟩ else ⟨17143,17026,17143,17026,1⟩))) else (if i < 267 then (if i < 266 then ⟨17194,17077,17194,17077,1⟩ else ⟨17244,17128,17244,17128,1⟩) else (if i < 268 then ⟨17295,17179,17295,17179,1⟩ else (if i < 269 then ⟨17346,17231,17346,17231,1⟩ else ⟨17396,17281,17396,17281,1⟩)))) else (if i < 275 then (if i < 272 then (if i < 271 then ⟨17447,17332,17447,17332,1⟩ else ⟨17497,17383,17497,17383,1⟩) else (if i < 273 then ⟨17548,17434,17548,17434,1⟩ else (if i < 274 then ⟨17599,17485,17599,17485,1⟩ else ⟨17649,17536,17649,17536,1⟩))) else (if i < 277 then (if i < 276 then ⟨17700,17587,17700,17587,1⟩ else ⟨17751,17638,17751,17638,1⟩) else (if i < 278 then ⟨17801,17689,17801,17689,1⟩ else (if i < 279 then ⟨17852,17740,17852,17740,1⟩ else ⟨17902,17790,17902,17790,1⟩)))))) else (if i < 300 then (if i < 290 then (if i < 285 then (if i < 282 then (if i < 281 then ⟨17953,17841,17953,17841,1⟩ else ⟨18004,17893,18004,17893,1⟩) else (if i < 283 then ⟨18054,17943,18054,17943,1⟩ else (if i < 284 then ⟨18105,17994,18105,17994,1⟩ else ⟨18155,18045,18155,18045,1⟩))) else (if i < 287 then (if i < 286 then ⟨18206,18096,18206,18096,1⟩ else ⟨18257,18147,18257,18147,1⟩) else (if i < 288 then ⟨18307,18198,18307,18198,1⟩ else (if i < 289 then ⟨18358,18249,18358,18249,1⟩ else ⟨18408,18299,18408,18299,1⟩)))) else (if i < 295 then (if i < 292 then (if i < 291 then ⟨18459,18351,18459,18351,1⟩ else ⟨18510,18402,18510,18402,1⟩) else (if i < 293 then ⟨18560,18452,18560,18452,1⟩ else (if i < 294 then ⟨18611,18504,18611,18504,1⟩ else ⟨18661,18554,18661,18554,1⟩))) else (if i < 297 then (if i < 296 then ⟨18712,18605,18712,18605,1⟩ else ⟨18762,18655,18762,18655,1⟩) else (if i < 298 then ⟨18813,18707,18813,18707,1⟩ else (if i < 299 then ⟨18864,18758,18864,18758,1⟩ else ⟨18914,18808,18914,18808,1⟩))))) else (if i < 310 then (if i < 305 then (if i < 302 then (if i < 301 then ⟨18965,18860,18965,18860,1⟩ else ⟨19015,18910,19015,18910,1⟩) else (if i < 303 then ⟨19066,18961,19066,18961,1⟩ else (if i < 304 then ⟨19117,19012,19117,19012,1⟩ else ⟨19167,19063,19167,19063,1⟩))) else (if i < 307 then (if i < 306 then ⟨19218,19114,19218,19114,1⟩ else ⟨19268,19164,19268,19164,1⟩) else (if i < 308 then ⟨19319,19216,19319,19216,1⟩ else (if i < 309 then ⟨19369,19266,19369,19266,1⟩ else ⟨19420,19317,19420,19317,1⟩)))) else (if i < 315 then (if i < 312 then (if i < 311 then ⟨19470,19367,19470,19367,1⟩ else ⟨19521,19419,19521,19419,1⟩) else (if i < 313 then ⟨19572,19470,19572,19470,1⟩ else (if i < 314 then ⟨19622,19520,19622,19520,1⟩ else ⟨19673,19571,19673,19571,1⟩))) else (if i < 317 then (if i < 316 then ⟨19723,19622,19723,19622,1⟩ else ⟨19774,19673,19774,19673,1⟩) else (if i < 318 then ⟨19824,19723,19824,19723,1⟩ else (if i < 319 then ⟨19875,19774,19875,19774,1⟩ else ⟨19925,19825,19925,19825,1⟩)))))))))

theorem centerGrid_valid :
    ∀ i : Fin 320, Offered 2600 2600 (knot i.val) (knot (i.val+1)) (centerGrid i.val) := by
  unfold Offered proposal
  decide +kernel

theorem centerGrid_sum :
    (∑ i ∈ Finset.range 320, (centerGrid i).price) ≤ 240000000000 := by decide +kernel

def firstGrid (i : ℕ) : Offer :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then ⟨4783,4421,3332,2567,1⟩ else ⟨4824,4464,3374,2619,1⟩) else (if i < 3 then ⟨4865,4507,3417,2672,1⟩ else (if i < 4 then ⟨4906,4550,3461,2727,1⟩ else ⟨4947,4593,3504,2779,1⟩))) else (if i < 7 then (if i < 6 then ⟨4989,4637,3548,2833,1⟩ else ⟨5030,4680,3593,2888,1⟩) else (if i < 8 then ⟨5072,4724,3638,2943,1⟩ else (if i < 9 then ⟨5114,4768,3683,2998,1⟩ else ⟨5155,4811,3728,3052,1⟩)))) else (if i < 15 then (if i < 12 then (if i < 11 then ⟨5198,4856,3774,3107,1⟩ else ⟨5240,4900,3820,3163,1⟩) else (if i < 13 then ⟨5282,4944,3867,3219,3984067⟩ else (if i < 14 then ⟨5324,4988,3914,3275,81890316⟩ else ⟨5367,5033,3961,3331,151725339⟩))) else (if i < 17 then (if i < 16 then ⟨5410,5078,4008,3387,213978116⟩ else ⟨5452,5122,4056,3443,269123284⟩) else (if i < 18 then ⟨5495,5167,4104,3500,317620540⟩ else (if i < 19 then ⟨5538,5212,4152,3556,359914171⟩ else ⟨5582,5258,4200,3612,396432624⟩))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then ⟨5625,5303,4249,3669,427588195⟩ else ⟨5668,5348,4298,3726,453776774⟩) else (if i < 23 then ⟨5712,5394,4347,3783,475377746⟩ else (if i < 24 then ⟨5755,5439,4396,3840,492753864⟩ else ⟨5799,5484,4446,3897,506251252⟩))) else (if i < 27 then (if i < 26 then ⟨5843,5530,4495,3953,584603510⟩ else ⟨5887,5576,4545,4011,1166902684⟩) else (if i < 28 then ⟨5931,5622,4595,4068,1695926043⟩ else (if i < 29 then ⟨5975,5668,4646,4126,2173980064⟩ else ⟨6019,5714,4696,4183,2603395027⟩)))) else (if i < 35 then (if i < 32 then (if i < 31 then ⟨6064,5760,4746,4239,2986513852⟩ else ⟨6108,5806,4797,4297,3325681786⟩) else (if i < 33 then ⟨6152,5852,4848,4354,3623236203⟩ else (if i < 34 then ⟨6197,5899,4899,4411,3883417981⟩ else ⟨6242,5945,4950,4469,4104709836⟩))) else (if i < 37 then (if i < 36 then ⟨6287,5992,5001,4526,4293220866⟩ else ⟨6331,6038,5052,4582,4447250467⟩) else (if i < 38 then ⟨6376,6085,5104,4640,4698201168⟩ else (if i < 39 then ⟨6421,6131,5155,4697,5018836201⟩ else ⟨6467,6179,5207,4754,5296070485⟩)))))) else (if i < 60 then (if i < 50 then (if i < 45 then (if i < 42 then (if i < 41 then ⟨6512,6226,5258,4811,5526912527⟩ else ⟨6557,6272,5310,4868,5714280582⟩) else (if i < 43 then ⟨6602,6319,5362,4925,5864793122⟩ else (if i < 44 then ⟨6648,6367,5414,4982,5981083985⟩ else ⟨6693,6413,5466,5039,6060349885⟩))) else (if i < 47 then (if i < 46 then ⟨6739,6461,5518,5096,6112380848⟩ else ⟨6785,6508,5570,5153,6134339586⟩) else (if i < 48 then ⟨6830,6555,5622,5210,6130423333⟩ else (if i < 49 then ⟨6876,6603,5674,5266,6103355057⟩ else ⟨6922,6650,5727,5324,6055702191⟩)))) else (if i < 55 then (if i < 52 then (if i < 51 then ⟨6968,6698,5779,5380,5988024475⟩ else ⟨7014,6745,5831,5436,5901719314⟩) else (if i < 53 then ⟨7060,6793,5884,5494,5803730627⟩ else (if i < 54 then ⟨7106,6840,5936,5550,5688803174⟩ else ⟨7152,6888,5989,5607,5564508642⟩))) else (if i < 57 then (if i < 56 then ⟨7199,6936,6041,5663,5429102062⟩ else ⟨7245,6984,6094,5720,5286030812⟩) else (if i < 58 then ⟨7291,7031,6146,5776,5133769253⟩ else (if i < 59 then ⟨7338,7080,6199,5832,4977886477⟩ else ⟨7384,7127,6251,5888,4815316817⟩))))) else (if i < 70 then (if i < 65 then (if i < 62 then (if i < 61 then ⟨7431,7175,6304,5945,4651099498⟩ else ⟨7478,7224,6357,6001,4484579785⟩) else (if i < 63 then ⟨7524,7271,6409,6057,4314815554⟩ else (if i < 64 then ⟨7571,7320,6462,6113,4146185362⟩ else ⟨7618,7368,6515,6169,3976928324⟩))) else (if i < 67 then (if i < 66 then ⟨7665,7416,6568,6226,3809202086⟩ else ⟨7711,7464,6620,6281,3641886168⟩) else (if i < 68 then ⟨7758,7512,6673,6337,3477318934⟩ else (if i < 69 then ⟨7805,7560,6726,6393,3315420043⟩ else ⟨7852,7609,6779,6449,3157200501⟩)))) else (if i < 75 then (if i < 72 then (if i < 71 then ⟨7899,7657,6832,6505,3001880633⟩ else ⟨7947,7706,6884,6560,2850476865⟩) else (if i < 73 then ⟨7994,7755,6937,6616,2703563717⟩ else (if i < 74 then ⟨8041,7803,6990,6672,2560499462⟩ else ⟨8088,7851,7043,6728,2421970388⟩))) else (if i < 77 then (if i < 76 then ⟨8136,7900,7096,6784,2288505370⟩ else ⟨8183,7949,7148,6838,2159178844⟩) else (if i < 78 then ⟨8230,7997,7201,6894,2034981730⟩ else (if i < 79 then ⟨8278,8046,7254,6950,1916005353⟩ else ⟨8325,8094,7307,7005,1801379959⟩))))))) else (if i < 120 then (if i < 100 then (if i < 90 then (if i < 85 then (if i < 82 then (if i < 81 then ⟨8373,8144,7360,7061,1692469641⟩ else ⟨8420,8192,7413,7116,1587657776⟩) else (if i < 83 then ⟨8468,8241,7465,7171,1487939729⟩ else (if i < 84 then ⟨8515,8289,7518,7226,1392763761⟩ else ⟨8563,8338,7571,7281,1302486844⟩))) else (if i < 87 then (if i < 86 then ⟨8611,8387,7624,7337,1216936762⟩ else ⟨8659,8436,7677,7392,1135674307⟩) else (if i < 88 then ⟨8706,8485,7729,7446,1058613169⟩ else (if i < 89 then ⟨8754,8534,7782,7501,985905066⟩ else ⟨8802,8583,7835,7557,917383287⟩)))) else (if i < 95 then (if i < 92 then (if i < 91 then ⟨8850,8632,7888,7612,852666364⟩ else ⟨8898,8681,7941,7667,791734500⟩) else (if i < 93 then ⟨8946,8730,7993,7721,734349321⟩ else (if i < 94 then ⟨8994,8779,8046,7776,680550182⟩ else ⟨9042,8828,8099,7831,630088804⟩))) else (if i < 97 then (if i < 96 then ⟨9090,8877,8152,7886,582815653⟩ else ⟨9138,8926,8204,7940,538517451⟩) else (if i < 98 then ⟨9186,8975,8257,7995,497182253⟩ else (if i < 99 then ⟨9234,9024,8310,8050,458595081⟩ else ⟨9282,9073,8363,8105,422614335⟩))))) else (if i < 110 then (if i < 105 then (if i < 102 then (if i < 101 then ⟨9330,9122,8415,8158,389010542⟩ else ⟨9378,9171,8468,8213,357839095⟩) else (if i < 103 then ⟨9427,9221,8521,8268,328912439⟩ else (if i < 104 then ⟨9475,9270,8573,8322,301980114⟩ else ⟨9523,9319,8626,8377,277039370⟩))) else (if i < 107 then (if i < 106 then ⟨9572,9369,8679,8431,253938087⟩ else ⟨9620,9418,8731,8485,232529983⟩) else (if i < 108 then ⟨9668,9467,8784,8540,212765575⟩ else (if i < 109 then ⟨9717,9517,8837,8594,194515205⟩ else ⟨9765,9566,8889,8648,177655381⟩)))) else (if i < 115 then (if i < 112 then (if i < 111 then ⟨9814,9616,8942,8703,162156047⟩ else ⟨9862,9665,8995,8757,147848630⟩) else (if i < 113 then ⟨9910,9714,9047,8811,134689698⟩ else (if i < 114 then ⟨9959,9764,9100,8865,122613497⟩ else ⟨10008,9814,9152,8919,111526492⟩))) else (if i < 117 then (if i < 116 then ⟨10056,9863,9205,8973,101345415⟩ else ⟨10105,9912,9257,9027,92017448⟩) else (if i < 118 then ⟨10153,9961,9310,9081,83479134⟩ else (if i < 119 then ⟨10202,10011,9362,9135,75679666⟩ else ⟨10250,10060,9415,9189,68544820⟩)))))) else (if i < 140 then (if i < 130 then (if i < 125 then (if i < 122 then (if i < 121 then ⟨10299,10110,9467,9242,62032722⟩ else ⟨10348,10160,9520,9297,56105366⟩) else (if i < 123 then ⟨10397,10210,9572,9350,50692846⟩ else (if i < 124 then ⟨10445,10258,9625,9405,45764718⟩ else ⟨10494,10308,9677,9458,41283381⟩))) else (if i < 127 then (if i < 126 then ⟨10543,10358,9730,9512,37214882⟩ else ⟨10591,10407,9782,9565,33513545⟩) else (if i < 128 then ⟨10640,10457,9835,9620,30165778⟩ else (if i < 129 then ⟨10689,10506,9887,9673,27122569⟩ else ⟨10738,10556,9939,9726,24369824⟩)))) else (if i < 135 then (if i < 132 then (if i < 131 then ⟨10787,10606,9992,9781,21883585⟩ else ⟨10836,10656,10044,9834,19631731⟩) else (if i < 133 then ⟨10884,10705,10097,9888,17597710⟩ else (if i < 134 then ⟨10933,10754,10149,9941,15760641⟩ else ⟨10982,10804,10201,9994,14105900⟩))) else (if i < 137 then (if i < 136 then ⟨11031,10854,10254,10048,12616346⟩ else ⟨11080,10904,10306,10102,11275378⟩) else (if i < 138 then ⟨11129,10953,10358,10155,10067192⟩ else (if i < 139 then ⟨11178,11003,10410,10208,8982506⟩ else ⟨11227,11053,10463,10262,8009316⟩))))) else (if i < 150 then (if i < 145 then (if i < 142 then (if i < 141 then ⟨11276,11103,10515,10315,7135446⟩ else ⟨11325,11152,10567,10368,6351447⟩) else (if i < 143 then ⟨11374,11202,10620,10422,5650397⟩ else (if i < 144 then ⟨11423,11252,10672,10475,5022455⟩ else ⟨11472,11301,10724,10528,4460487⟩))) else (if i < 147 then (if i < 146 then ⟨11521,11351,10776,10581,3958809⟩ else ⟨11570,11401,10828,10634,3510916⟩) else (if i < 148 then ⟨11620,11452,10881,10688,3111947⟩ else (if i < 149 then ⟨11669,11501,10933,10741,2755467⟩ else ⟨11718,11551,10985,10794,2438238⟩)))) else (if i < 155 then (if i < 152 then (if i < 151 then ⟨11767,11601,11037,10847,2155925⟩ else ⟨11816,11650,11089,10900,1904702⟩) else (if i < 153 then ⟨11865,11700,11141,10953,1681666⟩ else (if i < 154 then ⟨11914,11750,11194,11007,1483779⟩ else ⟨11964,11800,11246,11060,1308095⟩))) else (if i < 157 then (if i < 156 then ⟨12013,11850,11298,11113,1152363⟩ else ⟨12062,11900,11350,11166,1014425⟩) else (if i < 158 then ⟨12111,11949,11402,11219,892259⟩ else (if i < 159 then ⟨12160,11999,11454,11272,784304⟩ else ⟨12210,12049,11506,11325,688905⟩)))))))) else (if i < 240 then (if i < 200 then (if i < 180 then (if i < 170 then (if i < 165 then (if i < 162 then (if i < 161 then ⟨12259,12099,11558,11378,604669⟩ else ⟨12308,12149,11610,11431,530346⟩) else (if i < 163 then ⟨12357,12198,11662,11484,464777⟩ else (if i < 164 then ⟨12407,12249,11714,11536,407059⟩ else ⟨12456,12299,11766,11589,356247⟩))) else (if i < 167 then (if i < 166 then ⟨12505,12348,11818,11642,311525⟩ else ⟨12555,12399,11870,11695,272268⟩) else (if i < 168 then ⟨12604,12448,11922,11748,237745⟩ else (if i < 169 then ⟨12653,12498,11974,11801,207468⟩ else ⟨12703,12549,12026,11853,180917⟩)))) else (if i < 175 then (if i < 172 then (if i < 171 then ⟨12752,12598,12078,11906,157636⟩ else ⟨12801,12648,12130,11959,137265⟩) else (if i < 173 then ⟨12851,12698,12182,12012,119440⟩ else (if i < 174 then ⟨12900,12748,12234,12065,103856⟩ else ⟨12950,12798,12286,12117,90233⟩))) else (if i < 177 then (if i < 176 then ⟨12999,12848,12338,12170,78348⟩ else ⟨13048,12898,12390,12223,67980⟩) else (if i < 178 then ⟨13098,12948,12442,12276,58941⟩ else (if i < 179 then ⟨13147,12998,12494,12328,51065⟩ else ⟨13197,13048,12545,12380,44209⟩))))) else (if i < 190 then (if i < 185 then (if i < 182 then (if i < 181 then ⟨13246,13098,12597,12433,38250⟩ else ⟨13296,13148,12649,12486,33070⟩) else (if i < 183 then ⟨13345,13198,12701,12538,28570⟩ else (if i < 184 then ⟨13395,13248,12753,12591,24666⟩ else ⟨13444,13298,12805,12644,21281⟩))) else (if i < 187 then (if i < 186 then ⟨13493,13347,12857,12696,18345⟩ else ⟨13543,13398,12908,12748,15805⟩) else (if i < 188 then ⟨13592,13447,12960,12801,13606⟩ else (if i < 189 then ⟨13642,13498,13012,12853,11706⟩ else ⟨13692,13548,13064,12906,10064⟩)))) else (if i < 195 then (if i < 192 then (if i < 191 then ⟨13741,13598,13116,12959,8646⟩ else ⟨13791,13648,13167,13010,7422⟩) else (if i < 193 then ⟨13840,13698,13219,13063,6368⟩ else (if i < 194 then ⟨13890,13748,13271,13116,5459⟩ else ⟨13939,13798,13323,13168,4677⟩))) else (if i < 197 then (if i < 196 then ⟨13989,13848,13374,13220,4004⟩ else ⟨14038,13898,13426,13273,3425⟩) else (if i < 198 then ⟨14088,13948,13478,13325,2928⟩ else (if i < 199 then ⟨14137,13998,13529,13377,2502⟩ else ⟨14187,14048,13581,13430,2136⟩)))))) else (if i < 220 then (if i < 210 then (if i < 205 then (if i < 202 then (if i < 201 then ⟨14237,14099,13633,13482,1822⟩ else ⟨14286,14148,13685,13535,1554⟩) else (if i < 203 then ⟨14336,14199,13736,13586,1324⟩ else (if i < 204 then ⟨14385,14248,13788,13639,1127⟩ else ⟨14435,14299,13840,13692,959⟩))) else (if i < 207 then (if i < 206 then ⟨14485,14349,13891,13743,815⟩ else ⟨14534,14399,13943,13796,693⟩) else (if i < 208 then ⟨14584,14449,13994,13847,588⟩ else (if i < 209 then ⟨14634,14500,14046,13900,499⟩ else ⟨14683,14549,14098,13952,423⟩)))) else (if i < 215 then (if i < 212 then (if i < 211 then ⟨14733,14599,14149,14004,359⟩ else ⟨14782,14649,14201,14057,304⟩) else (if i < 213 then ⟨14832,14699,14253,14109,257⟩ else (if i < 214 then ⟨14882,14750,14304,14161,217⟩ else ⟨14931,14799,14356,14213,184⟩))) else (if i < 217 then (if i < 216 then ⟨14981,14850,14407,14265,155⟩ else ⟨15031,14900,14459,14317,131⟩) else (if i < 218 then ⟨15080,14949,14510,14369,111⟩ else (if i < 219 then ⟨15130,15000,14562,14421,93⟩ else ⟨15180,15050,14614,14474,79⟩))))) else (if i < 230 then (if i < 225 then (if i < 222 then (if i < 221 then ⟨15230,15101,14665,14525,66⟩ else ⟨15279,15150,14717,14578,56⟩) else (if i < 223 then ⟨15329,15201,14768,14629,47⟩ else (if i < 224 then ⟨15379,15251,14820,14682,40⟩ else ⟨15428,15300,14871,14733,33⟩))) else (if i < 227 then (if i < 226 then ⟨15478,15351,14923,14786,28⟩ else ⟨15528,15401,14974,14837,24⟩) else (if i < 228 then ⟨15578,15452,15026,14890,20⟩ else (if i < 229 then ⟨15627,15501,15077,14941,17⟩ else ⟨15677,15551,15129,14994,14⟩)))) else (if i < 235 then (if i < 232 then (if i < 231 then ⟨15727,15602,15180,15045,12⟩ else ⟨15776,15651,15232,15098,10⟩) else (if i < 233 then ⟨15826,15702,15283,15149,8⟩ else (if i < 234 then ⟨15876,15752,15335,15202,7⟩ else ⟨15926,15802,15386,15253,6⟩))) else (if i < 237 then (if i < 236 then ⟨15975,15852,15437,15305,5⟩ else ⟨16025,15902,15489,15357,4⟩) else (if i < 238 then ⟨16075,15952,15540,15409,4⟩ else (if i < 239 then ⟨16125,16003,15592,15461,3⟩ else ⟨16175,16053,15643,15513,3⟩))))))) else (if i < 280 then (if i < 260 then (if i < 250 then (if i < 245 then (if i < 242 then (if i < 241 then ⟨16224,16103,15695,15565,2⟩ else ⟨16274,16153,15746,15617,2⟩) else (if i < 243 then ⟨16324,16203,15797,15668,2⟩ else (if i < 244 then ⟨16374,16254,15849,15720,2⟩ else ⟨16423,16303,15900,15772,1⟩))) else (if i < 247 then (if i < 246 then ⟨16473,16353,15952,15824,1⟩ else ⟨16523,16404,16003,15876,1⟩) else (if i < 248 then ⟨16573,16454,16054,15927,1⟩ else (if i < 249 then ⟨16623,16504,16106,15980,1⟩ else ⟨16673,16555,16157,16031,1⟩)))) else (if i < 255 then (if i < 252 then (if i < 251 then ⟨16722,16604,16208,16082,1⟩ else ⟨16772,16654,16260,16135,1⟩) else (if i < 253 then ⟨16822,16705,16311,16186,1⟩ else (if i < 254 then ⟨16872,16755,16362,16238,1⟩ else ⟨16922,16805,16414,16290,1⟩))) else (if i < 257 then (if i < 256 then ⟨16971,16855,16465,16342,1⟩ else ⟨17021,16905,16516,16393,1⟩) else (if i < 258 then ⟨17071,16956,16568,16445,1⟩ else (if i < 259 then ⟨17121,17006,16619,16497,1⟩ else ⟨17171,17056,16670,16548,1⟩))))) else (if i < 270 then (if i < 265 then (if i < 262 then (if i < 261 then ⟨17221,17107,16722,16601,1⟩ else ⟨17270,17156,16773,16652,1⟩) else (if i < 263 then ⟨17320,17206,16824,16703,1⟩ else (if i < 264 then ⟨17370,17256,16875,16755,1⟩ else ⟨17420,17307,16927,16807,1⟩))) else (if i < 267 then (if i < 266 then ⟨17470,17357,16978,16858,1⟩ else ⟨17520,17407,17029,16910,1⟩) else (if i < 268 then ⟨17570,17458,17080,16961,1⟩ else (if i < 269 then ⟨17619,17507,17132,17014,1⟩ else ⟨17669,17557,17183,17065,1⟩)))) else (if i < 275 then (if i < 272 then (if i < 271 then ⟨17719,17608,17234,17116,1⟩ else ⟨17769,17658,17285,17168,1⟩) else (if i < 273 then ⟨17819,17708,17337,17220,1⟩ else (if i < 274 then ⟨17869,17759,17388,17271,1⟩ else ⟨17919,17809,17439,17323,1⟩))) else (if i < 277 then (if i < 276 then ⟨17969,17859,17490,17374,1⟩ else ⟨18018,17909,17542,17426,1⟩) else (if i < 278 then ⟨18068,17959,17593,17478,1⟩ else (if i < 279 then ⟨18118,18009,17644,17529,1⟩ else ⟨18168,18059,17695,17580,1⟩)))))) else (if i < 300 then (if i < 290 then (if i < 285 then (if i < 282 then (if i < 281 then ⟨18218,18110,17746,17632,1⟩ else ⟨18268,18160,17797,17683,1⟩) else (if i < 283 then ⟨18318,18210,17849,17736,1⟩ else (if i < 284 then ⟨18368,18261,17900,17787,1⟩ else ⟨18418,18311,17951,17838,1⟩))) else (if i < 287 then (if i < 286 then ⟨18468,18361,18002,17890,1⟩ else ⟨18517,18410,18053,17941,1⟩) else (if i < 288 then ⟨18567,18461,18105,17993,1⟩ else (if i < 289 then ⟨18617,18511,18156,18045,1⟩ else ⟨18667,18561,18207,18096,1⟩)))) else (if i < 295 then (if i < 292 then (if i < 291 then ⟨18717,18612,18258,18147,1⟩ else ⟨18767,18662,18309,18198,1⟩) else (if i < 293 then ⟨18817,18712,18360,18250,1⟩ else (if i < 294 then ⟨18867,18762,18411,18301,1⟩ else ⟨18917,18813,18462,18352,1⟩))) else (if i < 297 then (if i < 296 then ⟨18967,18863,18514,18405,1⟩ else ⟨19017,18913,18565,18456,1⟩) else (if i < 298 then ⟨19067,18964,18616,18507,1⟩ else (if i < 299 then ⟨19116,19013,18667,18559,1⟩ else ⟨19166,19063,18718,18610,1⟩))))) else (if i < 310 then (if i < 305 then (if i < 302 then (if i < 301 then ⟨19216,19113,18769,18661,1⟩ else ⟨19266,19164,18820,18713,1⟩) else (if i < 303 then ⟨19316,19214,18871,18764,1⟩ else (if i < 304 then ⟨19366,19264,18922,18815,1⟩ else ⟨19416,19314,18974,18868,1⟩))) else (if i < 307 then (if i < 306 then ⟨19466,19365,19025,18919,1⟩ else ⟨19516,19415,19076,18970,1⟩) else (if i < 308 then ⟨19566,19465,19127,19021,1⟩ else (if i < 309 then ⟨19616,19515,19178,19073,1⟩ else ⟨19666,19566,19229,19124,1⟩)))) else (if i < 315 then (if i < 312 then (if i < 311 then ⟨19716,19616,19280,19175,1⟩ else ⟨19766,19666,19331,19227,1⟩) else (if i < 313 then ⟨19816,19716,19382,19278,1⟩ else (if i < 314 then ⟨19866,19767,19433,19329,1⟩ else ⟨19916,19817,19484,19380,1⟩))) else (if i < 317 then (if i < 316 then ⟨19966,19867,19535,19432,1⟩ else ⟨20015,19916,19586,19483,1⟩) else (if i < 318 then ⟨20065,19967,19637,19534,1⟩ else (if i < 319 then ⟨20115,20017,19688,19586,1⟩ else ⟨20165,20067,19739,19637,1⟩)))))))))

theorem firstGrid_valid :
    ∀ i : Fin 320, Offered 30000 405 (knot i.val) (knot (i.val+1)) (firstGrid i.val) := by
  unfold Offered proposal
  decide +kernel

theorem firstGrid_sum :
    (∑ i ∈ Finset.range 320, (firstGrid i).price) ≤ 260000000000 := by decide +kernel

end Wits.Gaussian.V14.Inward.Reach.Joint.Initial

end
end
