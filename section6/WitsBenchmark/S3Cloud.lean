/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.S3Total
public import WitsBenchmark.E18Mesh_M

@[expose] public section

/-! Layer 'outputs', part 6: the nodes of a family satisfy the hypotheses of the strip estimate, so that the mesh sum
with the receiver `g.grid` is the integral. -/
set_option autoImplicit false
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open Real V13.FixedPath V13.Flow Finset Phase.Ellipse.Motion
open Outer.Debit.Moving.Matrix.Translate (crossing)
variable {m n : ℕ} {x D B X T A R W : ℝ}

theorem node_inside' {l r : ℝ} (hl : l < r) (k : Fin 48) : blend l r (ruleNode k) ∈ Set.Icc l r := by
  have h := abs_lt.mp (nodes k).2
  have h₁ : 0 < r-l := sub_pos.mpr hl
  unfold blend
  constructor <;> nlinarith only [h.1,h.2,h₁]

theorem nearest' {l r y : ℝ} (hl : l < r) (hu : r-l < 13.1) (hy : y ∈ Set.Icc l r) :
    ∃ k, |blend l r (ruleNode k)-y| < 13.1/52 := by
  have hh : 0 < (r-l)/2 := half_pos (sub_pos.mpr hl)
  have ht := mul_lt_mul_of_pos_left Phase.Ellipse.Motion.endpoints.1 hh
  have hs := mul_lt_mul_of_pos_left Phase.Ellipse.Motion.endpoints.2 hh
  have e (k : Fin 48) : blend l r (ruleNode k) = (r-l)/2*ruleNode k+(l+r)/2 := by unfold blend; ring
  simp only [e]
  by_cases h : (r-l)/2*ruleNode 0+(l+r)/2 < y
  · by_cases h' : y ≤ (r-l)/2*ruleNode 47+(l+r)/2
    · obtain ⟨k,hu₁,hu₂⟩ := crossing (B:=fun i : Fin (47+1) => (r-l)/2*ruleNode i+(l+r)/2) h h'
      have hw := mul_lt_mul_of_pos_left (rule_steps k).2 hh
      by_cases hb : y-((r-l)/2*ruleNode k.castSucc+(l+r)/2) < 13.1/52
      · refine ⟨k.castSucc,?_⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hu₁)]
        linarith only [hb]
      refine ⟨k.succ,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hu₂)]
      linarith only [hw,hb,hu]
    exact ⟨47,abs_lt.mpr ⟨by linarith only [hs,hy.2,hu],by linarith only [h']⟩⟩
  exact ⟨0,abs_lt.mpr ⟨by linarith only [h],by linarith only [ht,hy.1,hu]⟩⟩

theorem small_exp : exp (-9) < 0.003*(3.48/10*0.39)*0.39 := by
  rw [Real.exp_neg,←one_div,div_lt_iff₀ (exp_pos _)]
  have h : (2.7:ℝ)^9 ≤ exp 9 := by
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (exp_one_gt_d9.le.trans' (by norm_num : (2.7:ℝ) ≤ _)) 9
    rwa [←Real.exp_nat_mul,show ((9:ℕ):ℝ)*1 = 9 by norm_num] at h₁
  norm_num at h ⊢
  linarith only [h]

/-- A node that is close to `y` in the signal and not too far out in the input. -/
theorem ok.near_witness {g : Family m} (hg : g.ok n D B) (i : Fin m) (j : Fin 48) {y a d : ℝ}
    (ha : |g.input i (ruleNode j)| ≤ a) (hd : |y-g.r i (ruleNode j)| ≤ d) (h : a^2/50+d^2/2 ≤ 71) :
    exp (-80) < g.nodeMass i j*gauss (y-g.r i (ruleNode j)) := by
  have h₁ := (nodes j).1
  have h₂ := (hg i).facts.length
  have ha' := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at ha' hd'
  have hu : unitFactor = Arithmetic.unit := by unfold unitFactor Arithmetic.unit; rw [one_div]
  have hl := unit_low
  have e : g.nodeMass i j*gauss (y-g.r i (ruleNode j)) =
      ruleCoeff j*((cutPos g.phase (g.cuts i.succ)-cutPos g.phase (g.cuts i.castSucc))/10*Arithmetic.unit)*
        Arithmetic.unit*exp (-((g.input i (ruleNode j))^2/50+(y-g.r i (ruleNode j))^2/2)) := by
    unfold nodeMass density gauss Arithmetic.normal input
    rw [hu,neg_add,Real.exp_add]
    generalize blend (cutPos g.phase (g.cuts i.castSucc)) (cutPos g.phase (g.cuts i.succ)) (ruleNode j) = t
    rw [show -(t/5)*(t/5)/2 = -(t^2/50) by ring]
    ring
  rw [e,show (-80:ℝ) = -9+ -71 by norm_num,Real.exp_add]
  have h₃ : exp (-71) ≤ exp (-((g.input i (ruleNode j))^2/50+(y-g.r i (ruleNode j))^2/2)) :=
    Real.exp_le_exp.mpr (by linarith only [ha',hd',h])
  have h₄ : 0.003*(3.48/10*0.39)*0.39 ≤
      ruleCoeff j*((cutPos g.phase (g.cuts i.succ)-cutPos g.phase (g.cuts i.castSucc))/10*Arithmetic.unit)*
        Arithmetic.unit := by
    have k₁ := mul_le_mul (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 10)) hl (by norm_num)
      (by linarith only [h₂])
    have k₂ := mul_le_mul h₁.le k₁ (by norm_num) (by linarith only [h₁])
    exact mul_le_mul k₂ hl (by norm_num) (le_trans (by norm_num) k₂)
  exact (mul_lt_mul_of_pos_right small_exp (exp_pos _)).trans_le
    (mul_le_mul h₄ h₃ (exp_pos _).le (le_trans (by norm_num) h₄))

/-- Every point of `[-44,44]` sees a node. -/
theorem ok.witness {g : Family (m+1)} (hg : g.ok n D B) (he : g.Edges X T)
    (hR : ∀ (i : Fin (m+1)) (z : ℝ), |z| ≤ 1 → |g.r i z| ≤ R)
    (hA : A+|g.shift| < X) (hX : 12.2 ≤ X) (h₁ : (A+|g.shift|+0.253)^2/50+8.31^2/2 ≤ 71)
    (hd : 44-T ≤ W ∧ R-A ≤ W) (h₂ : (X-3.47)^2/50+W^2/2 ≤ 71) {y : ℝ} (hy : |y| ≤ 44) :
    ∃ p : Fin (m+1) × Fin 48, exp (-80) < g.nodeMass p.1 p.2*gauss (y-g.r p.1 (ruleNode p.2)) := by
  have hs := abs_le.mp (le_refl |g.shift|)
  have hy' := abs_le.mp hy
  by_cases h : |y| ≤ A
  · have ha := abs_le.mp h
    obtain ⟨i,hi⟩ := crossing (B := fun i : Fin (m+1+1) => cutPos g.phase (g.cuts i)) (x := y+g.shift)
      (by have := he.min; (try dsimp only); linarith only [hA,ha.1,hs.1,this])
      (by have := he.max; (try dsimp only); linarith only [hA,ha.2,hs.2,this])
    have hl := (hg i).facts.length
    obtain ⟨j,hj⟩ := nearest' (by linarith only [hl]) ((hg i).length.trans_lt (by norm_num)) hi
    have hf := (hg i).facts.effort _ (nodes j).2.le
    refine ⟨(i,j),hg.near_witness i j (a := A+|g.shift|+0.253) (d := 8.31) ?_ ?_ h₁⟩
    · unfold input
      rw [abs_lt] at hj
      rw [abs_le]
      constructor <;> linarith only [hj.1,hj.2,ha.1,ha.2,hs.1,hs.2]
    · unfold r
      rw [abs_lt] at hj hf
      rw [abs_le]
      constructor <;> linarith only [hj.1,hj.2,hf.1,hf.2]
  have hz (j : Fin 48) := (nodes j).2.le
  rcases lt_abs.mp (lt_of_not_ge h) with h'|h'
  · have hl := (hg (Fin.last m)).facts.length
    have hu := (hg (Fin.last m)).length
    have hm := he.max
    rw [←Fin.succ_last] at hm
    have k₁ := he.pos _ (hz 0)
    have k₂ := (abs_le.mp (hR (Fin.last m) _ (hz 0))).2
    refine ⟨(Fin.last m,0),hg.near_witness _ _ (a := X-3.47) (d := W) ?_ ?_ h₂⟩
    · unfold input blend
      rw [hm] at hl hu ⊢
      have ht := Phase.Ellipse.Motion.endpoints.1
      have ht' := (abs_lt.mp (nodes 0).2).1
      generalize cutPos g.phase (g.cuts (Fin.last m).castSucc) = c at *
      rw [abs_le]
      constructor <;> nlinarith only [hl,hu,ht,ht',hX]
    · rw [abs_le]
      constructor <;> linarith only [k₁,k₂,h',hd.1,hd.2,hy'.2]
  · have hl := (hg 0).facts.length
    have hu := (hg 0).length
    have hm := he.min
    rw [←Fin.castSucc_zero] at hm
    have k₁ := he.neg _ (hz 47)
    have k₂ := (abs_le.mp (hR 0 _ (hz 47))).1
    refine ⟨(0,47),hg.near_witness _ _ (a := X-3.47) (d := W) ?_ ?_ h₂⟩
    · unfold input blend
      rw [hm] at hl hu ⊢
      have ht := Phase.Ellipse.Motion.endpoints.2
      have ht' := (abs_lt.mp (nodes 47).2).2
      generalize cutPos g.phase (g.cuts (Fin.succ 0)) = c at *
      rw [abs_le]
      constructor <;> nlinarith only [hl,hu,ht,ht',hX]
    · rw [abs_le]
      constructor <;> linarith only [k₁,k₂,h',hd.1,hd.2,hy'.1]

theorem ok.cloud {g : Family (m+1)} (hg : g.ok n D B) (hc : g.centerRange)
    (ht : ∑ i, ∑ j, g.nodeMass i j ≤ 1.01)
    (hw : ∀ y : ℝ, |y| ≤ 44 → ∃ p : Fin (m+1) × Fin 48,
      exp (-80) < g.nodeMass p.1 p.2*gauss (y-g.r p.1 (ruleNode p.2))) :
    StripData (fun p : Fin (m+1) × Fin 48 => g.nodeMass p.1 p.2) (fun p => g.r p.1 (ruleNode p.2)) :=
  ⟨fun p => (hg.mass_bound p.1 p.2).1,by rw [Fintype.sum_prod_type]; linarith only [ht],
    fun p => (hc p.1 _ (nodes p.2).2.le).trans (by norm_num),hw⟩

theorem arc_cloud (hx : |x| ≤ 1.05) :
    StripData (fun p : Fin 12 × Fin 48 => (arcFamily x).nodeMass p.1 p.2) (fun p => (arcFamily x).r p.1 (ruleNode p.2)) := by
  have hs : |(arcFamily x).shift| ≤ 3.4 := (arc hx 0).shift
  have h0 := abs_nonneg (arcFamily x).shift
  refine (arc hx).cloud (arc_center hx) (arc_total hx) fun y hy =>
    (arc hx).witness (arc_edges hx) (R := 41.52) (A := 35) (W := 6.6)
      (fun i z hz => ((arc_controls hx i).signal z hz).le) (by linarith only [hs]) (by norm_num) ?_ (by norm_num) (by norm_num) hy
  nlinarith only [hs,h0]

theorem wide_cloud (hx : |x| ≤ 1.05) :
    StripData (fun p : Fin 13 × Fin 48 => (wideFamily x).nodeMass p.1 p.2) (fun p => (wideFamily x).r p.1 (ruleNode p.2)) := by
  have hs : |(wideFamily x).shift| ≤ 0.2 := by
    change |0.16*x| ≤ _
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.16)]
    linarith only [hx]
  have h0 := abs_nonneg (wideFamily x).shift
  refine (wide hx).cloud (wide_center hx) (wide_total hx) fun y hy =>
    (wide hx).witness (wide_edges hx) (R := 44.95) (A := 40) (W := 5)
      (wide_center hx) (by linarith only [hs]) (by norm_num) ?_ (by norm_num) (by norm_num) hy
  nlinarith only [hs,h0]

theorem grid_cloud (g : Family m) : g.grid = cloudFit (fun p : Fin m × Fin 48 => g.nodeMass p.1 p.2)
    (fun p => g.r p.1 (ruleNode p.2)) := by
  funext y
  unfold grid cloudFit gridMoment gridTotal discreteW joint nodeMass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [mul_assoc]

/-- The mesh sum with the receiver `g.grid`. -/
theorem grid_mesh {g : Family (m+1)} (h : StripData (fun p : Fin (m+1) × Fin 48 => g.nodeMass p.1 p.2)
    (fun p => g.r p.1 (ruleNode p.2))) {u : ℝ} (hu : |u| ≤ 45) (q : Bool) :
    |(∑ k ∈ retained135, rowPart q g.grid u (grid135 k))/135-∫ y, rowPart q g.grid u y| < 3.1/10^26 := by
  rw [grid_cloud]
  exact cloud_mesh h hu q

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end
