/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracInPoly

@[expose] public section

/-! ### PracInChord -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def blend (r a b : ℝ) := (1-r)*a+r*b

theorem blend_le (hr : r ∈ Icc (0:ℝ) 1) (hx : x ≤ a) (hy : y ≤ b) :
    blend r x y ≤ blend r a b :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr.2)) (mul_le_mul_of_nonneg_left hy hr.1)

theorem blend_high (hr : r ∈ Icc (0:ℝ) 1) (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ blend r a b := by
  have ht := blend_le hr ha hb
  rwa [show blend r x x = x by unfold blend;ring] at ht

theorem blend_pos (hr : r ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ blend r a b := blend_high hr ha hb

theorem part_unit (hx : x ∈ Icc a (a+0.025)) : 40*(x-a) ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

theorem chord (h1 : ∀ x, HasDerivAt F (G x) x)
    (h2 : ∀ x, HasDerivAt G (H x) x)
    (hM : 0 ≤ B) (hp : ∀ x ∈ Icc a (a+0.025), H x ≤ B)
    (hx : x ∈ Icc a (a+0.025)) :
    blend (40*(x-a)) (F a) (F (a+0.025)) - B/12800 ≤ F x := by
  let f := fun y => F y - B*y^2/2
  let g := fun y => G y - B*y
  have h3 (y : ℝ) : HasDerivAt f (g y) y := by
    unfold f g
    convert (h1 y).fun_sub ((((hasDerivAt_id' y).pow 2).const_mul B).div_const 2) using 1
    ring
  have h4 (y : ℝ) : HasDerivAt g (H y-B) y := by
    simpa only [g,mul_one] using (h2 y).fun_sub ((hasDerivAt_id' y).const_mul B)
  have hc : ConcaveOn ℝ (Icc a (a+0.025)) f :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun y _ => (h3 y).continuousAt.continuousWithinAt)
      (fun y _ => (h3 y).hasDerivWithinAt) (fun y _ => (h4 y).hasDerivWithinAt)
      (fun y hy => sub_nonpos.mpr (hp y (interior_subset hy)))
  have hr := part_unit hx
  have hab : a ≤ a+0.025 := by linarith
  have ht := hc.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (sub_nonneg.mpr hr.2)
    hr.1 (sub_add_cancel 1 (40*(x-a)))
  simp only [smul_eq_mul,show (1-40*(x-a))*a+40*(x-a)*(a+0.025) = x by ring,f] at ht
  unfold blend
  linarith only [ht,mul_nonneg hM (sq_nonneg (x-a-0.0125))]

theorem chord_paid (h1 : ∀ x, HasDerivAt F (G x) x)
    (h2 : ∀ x, HasDerivAt G (H x) x)
    (h0 : 0 ≤ K) (h3 : 0 ≤ L) (hp : ∀ x ∈ Icc a (a+0.025), H x ≤ K ∧ H x ≤ L)
    (hx : x ∈ Icc a (a+0.025)) :
    blend (40*(x-a)) (F a-K/12800) (F (a+0.025)-L/12800) ≤ F x := by
  have h := chord h1 h2 (blend_pos (part_unit hx) h0 h3)
    (fun y hy => blend_high (part_unit hx) (hp y hy).1 (hp y hy).2) hx
  refine le_trans (le_of_eq ?_) h
  unfold blend;ring

end Wits.Gaussian.Local.Low.Incoming
end
end

/-! ### PracInEnclose -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem triangle_sum (ha : |x| ≤ a) (hb : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add ha hb)

theorem triangle_sub (ha : |x| ≤ a) (hb : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add ha hb)

theorem box_mul (ha : |x| ≤ a) (hb : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem box_pos (ha : 0 ≤ a) : |a| ≤ a := (abs_of_nonneg ha).le

theorem box_pow (ha : |x| ≤ a) (n : ℕ) : |x^n| ≤ a^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ha _

theorem box_h2 (ha : |x| ≤ a) : |h2 x| ≤ u2 a :=
  triangle_sub (box_pow ha 2) (by norm_num)

theorem box_h3 (ha : |x| ≤ a) : |h3 x| ≤ u3 a :=
  triangle_sub (box_pow ha 3) (box_mul (by norm_num) ha)

theorem box_h4 (ha : |x| ≤ a) : |h4 x| ≤ u4 a := by
  have he := (le_abs_self (x^4)).trans (box_pow ha 4)
  unfold h4 u4
  rw [abs_le]
  constructor
  · linarith only [he,sq_nonneg (x^2-1.5)]
  linarith only [he,sq_nonneg x]

def allowed (k u z : ℝ) := z ∈ Icc (-5:ℝ) 0 ∨ (k=0 ∧ u=0)

theorem box_weight (hk : 0 ≤ k) (hu : 0 ≤ u) (hz : |z| ≤ a) (ha : allowed k u z) :
    |weight k u z| ≤ w0 k u a ∧ |wd k u z| ≤ w1 k u a ∧ |wdd k u z| ≤ w2 k u := by
  rcases ha with ⟨hl,hr⟩|⟨rfl,rfl⟩
  · have h0 : |1+z/5| ≤ 1 := abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
    have h1 : |1+0.4*z| ≤ 1 := abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
    have h2 : |2+0.6*z| ≤ 3 := abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
    have h3 : |2+1.2*z| ≤ 4 := abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
    refine ⟨?_,?_,?_⟩
    · rw [weight,mul_comm _ (k-u*z)]
      apply box_mul (triangle_sub (box_pos hk) (box_mul (box_pos hu) hz))
      simpa only [abs_neg,mul_one] using box_mul (show |-z| ≤ a by rwa [abs_neg]) h0
    · rw [show wd k u z = u*z*(2+0.6*z)-k*(1+0.4*z) by unfold wd;ring]
      refine le_trans (triangle_sub (box_mul (box_mul (box_pos hu) hz) h2) (box_mul (box_pos hk) h1)) ?_
      unfold w1;exact le_of_eq (by ring)
    · rw [show wdd k u z = u*(2+1.2*z)-0.4*k by unfold wdd;ring]
      refine le_trans (triangle_sub (box_mul (box_pos hu) h3) (box_mul (box_pos (by norm_num : (0:ℝ)≤0.4)) (box_pos hk))) ?_
      unfold w2;exact le_of_eq (by ring)
  simp [weight,wd,wdd,w0,w1,w2]

end Wits.Gaussian.Local.Low.Incoming
end
end

/-! ### PracInVertex -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {N M : ℤ}

def proxy (t z e k u η g v : ℝ) :=
  let s := z-t
  (bell s*aPoly s k u z + bell z*aBase η z)*v^2 +
    (bell s*bPoly s t e k u z g + bell z*bBase e η z)*v

theorem code_eq (i : ℤ) : size (i*25) = coord i := by
  unfold size coord
  push_cast;ring

theorem coord_sub (i j : ℤ) : coord (i-j)=coord i-coord j := by
  unfold coord
  rw [Int.cast_sub,sub_div]

theorem add_coeff (i j : ℤ) : coeff (i+j) = coeff i+coeff j := by
  unfold coeff;rw [Int.cast_add,add_div]

theorem bound_point (c : Tune) (g i j e k u l : ℤ)
    (hi : |coord i| ≤ 8) (hj : |coord (i-j)| ≤ 8) (hv : v ∈ Icc (0:ℝ) (Rise.read l)) :
    money (bound c g i j e k u l) ≤
      proxy (coord j) (coord i) (e:ℝ) (size k) (size u) (size c.eta) (size g) v := by
  unfold bound
  refine (paid hv).trans ?_
  dsimp only [proxy]
  rw [add_coeff,add_coeff]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine le_trans (add_le_add (estimated hj) (estimated hi)) ?_
    rw [poly_a,base_a,code_eq,code_eq,coord_sub]
  apply mul_le_mul_of_nonneg_right _ hv.1
  refine le_trans (add_le_add (estimated hj) (estimated hi)) ?_
  rw [poly_b,base_b,code_eq,code_eq,code_eq,coord_sub]

theorem knot_bound (b : Region) (c : Tune) (i j a h w : ℤ)
    (hi : |coord a| ≤ 8) (hj : |coord (a-j)| ≤ 8)
    (hv : v ∈ Icc (-Rise.read w) (Rise.read h)) :
    money (knotCost b c i j a h w) ≤
      if 0 ≤ v then proxy (coord j) (coord a) 1 0 0 (size c.eta) (size b.jump) v
      else proxy (coord j) (coord a) (-1) (if patch i then size c.k else 0)
        (if patch i then size c.u else 0) (size c.eta) (size b.jump) (-v) := by
  have hm (x y : ℤ) : money (min x y) = min (money x) (money y) := by
    unfold money
    rw [Int.cast_min,min_div_div_right (by norm_num [total,amp])]
  rw [knotCost,hm]
  by_cases h' : 0 ≤ v
  · rw [if_pos h']
    apply min_le_of_left_le
    simpa only [Int.cast_one,show size 0=0 by norm_num [size]] using
      bound_point c b.jump a j 1 0 0 h hi hj (v:=v) ⟨h',hv.2⟩
  · rw [if_neg h']
    apply min_le_of_right_le
    have hh := bound_point c b.jump a j (-1) (if patch i then c.k else 0) (if patch i then c.u else 0)
      w hi hj (v:=-v) ⟨by linarith only [h'],by linarith only [hv.1]⟩
    by_cases hp : patch i <;> simpa [hp,show size 0=0 by norm_num [size]] using hh

end Wits.Gaussian.Local.Low.Incoming
end
end
