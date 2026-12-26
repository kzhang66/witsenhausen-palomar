/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTangent

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem checked_price {a q m w y z : ℕ} (hw : w ≤ 1600)
    (hc : tangentCheck a q m w y z)
    (hd : 0 < d) (ha : (a:ℝ)/mesh ≤ d)
    (ht : 0 ≤ t) (hu : t ≤ 3.45/d) :
    price d (w/10000) t ≤ 1-(m:ℝ)/10000000-0.00014+((q:ℝ)/100)*(w/10000) := by
  obtain ⟨hlin,hbudget⟩ := hc
  have h1 : (w:ℝ)/10000 ≤ 0.16 := by
    have h : (w:ℝ) ≤ 1600 := by exact_mod_cast hw
    linarith
  have h2 : (positive a w y:ℝ)*factor*t ≤ (positive a w y:ℝ)*z := by
    rcases hlin with h|h
    · rw [h,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    have hp : 0 < a := Nat.pos_of_ne_zero (by intro he;rw [he] at h;norm_num [mesh,factor] at h)
    have hp' : 0 < (a:ℝ) := by exact_mod_cast hp
    have he : (345:ℝ)*mesh*factor ≤ 100*a*z := by exact_mod_cast h
    rw [le_div_iff₀ hd] at hu
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply le_of_mul_le_mul_left _ hp'
    have hq := (mul_le_mul_of_nonneg_left ha ht).trans hu
    norm_num [mesh,factor] at he hq ⊢
    linarith only [he,hq]
  have hs := (mul_le_mul_of_nonneg_right (slope_cast a w y hw) ht).trans h2
  have h3 : (initial a w y:ℝ)+positive a w y*z+(m:ℝ)*mesh^2*factor^4 ≤
      (10398600+10*(q:ℝ)*w)*mesh^2*factor^4 := by exact_mod_cast hbudget
  rw [intercept_cast _ _ _ hw] at h3
  refine le_trans (tangent h1 (div_nonneg (Nat.cast_nonneg _) mesh_pos.le) ha
    ((y:ℝ)/factor) t) ?_
  apply le_of_mul_le_mul_left _ denR_pos
  unfold denR at *
  linarith only [hs,h3]

def Window (a b l u : ℕ) : Prop :=
  ∀ d w : ℝ, 0 < d → (a:ℝ)/mesh ≤ d → d ≤ (b:ℝ)/mesh →
    (l:ℝ)/10000 ≤ w → w ≤ (u:ℝ)/10000 → scalar d w

theorem check_window {a b q h n m l u : ℕ} (y z y' z' : ℕ)
    (hc : checkGrid a b q h n m = true)
    (ht : b ≤ 115200 ∧ h ∣ 6000 ∧ n*h = 720000 ∧ m < 10000000 ∧ q ≤ 320 ∧
      l ≤ 1600 ∧ u ≤ 1600 ∧ tangentCheck a q m l y z ∧ tangentCheck a q m u y' z') :
    Window a b l u := by
  obtain ⟨hb,hh,hn,hm,hq,hl,hu,h1,h2⟩ := ht
  intro d w hd ha he hw hw'
  have hj := coverage hd ha he hb hh hn hm hc
  have h3 : d ≤ 1 := by
    have h : (b:ℝ) ≤ 115200 := by exact_mod_cast hb
    norm_num [mesh] at he;linarith
  have h4 : (q:ℝ)/100 ≤ 3.2 := by
    have h : (q:ℝ) ≤ 320 := by exact_mod_cast hq
    linarith
  obtain ⟨hp,hi,hk⟩ := whole hd h3 h4 hj
  refine ⟨(q:ℝ)/100,by positivity,hp,hi,?_⟩
  intro t ht ht'
  exact (endpoints hw hw' (checked_price hl h1 hd ha ht ht')
    (checked_price hu h2 hd ha ht ht')).trans (add_le_add hk (le_refl _))

theorem Window.risk {a b l m u : ℕ} (h1 : Window a b l m) (h2 : Window a b m u) :
    Window a b l u := by
  intro d w hd ha hb hl hu
  rcases le_total w ((m:ℝ)/10000) with h|h
  · exact h1 d w hd ha hb hl h
  exact h2 d w hd ha hb h hu

theorem Window.distance {a b c l u : ℕ} (h1 : Window a b l u) (h2 : Window b c l u) :
    Window a c l u := by
  intro d w hd ha hc hl hu
  rcases le_total d ((b:ℝ)/mesh) with h|h
  · exact h1 d w hd ha h hl hu
  exact h2 d w hd h hc hl hu

end Wits.Gaussian.Local.Low.GridBound
