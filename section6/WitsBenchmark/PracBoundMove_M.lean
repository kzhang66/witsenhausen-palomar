/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracBoundArith

@[expose] public section

/-! ### PracBoundMove -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem shifted (f : B) (p : P) (s : ℕ) :
    be x z (translate p (s+1) f) =
      (s+1:ℝ)^(f.length-1)*be x (pe x p/(s+1:ℝ)+z) f := by
  induction f with
  | nil => simp [be,translate]
  | cons a f ih =>
    rw [translate,be_plus,be_plus,be,be,pe_scale,be,pe,be_lift,be_stretch,ih,be]
    simp only [List.length_cons,Nat.add_sub_cancel,Int.ofNat_eq_natCast,
      Int.cast_natCast,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    cases f with
    | nil => simp [be]
    | cons b f =>
      simp only [List.length_cons,Nat.add_sub_cancel]
      push_cast
      have hs : (s:ℝ)+1 ≠ 0 := by positivity
      rw [pow_succ]
      generalize be x (pe x p/((s:ℝ)+1)+z) (b::f) = E
      field_simp
      ring

theorem gm_mean : ∀ n : ℕ, Avg (fun z => z^n) (gm n : ℝ)
  | 0 => by simpa [gm] using avg_base
  | 1 => by simpa [gm] using avg_one
  | n+2 => by
    rw [gm,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact (gm_mean n).rec_power

theorem normal_mean (x : ℝ) (f : B) (n : ℕ) :
    Avg (fun z => z^n * be x z f) (pe x (normal f n)) := by
  induction f generalizing n with
  | nil => simpa [be,pe,normal] using avg_const 0
  | cons p f ih =>
    rw [normal,pe_plus,pe_scale,Int.ofNat_eq_natCast,Int.cast_natCast]
    apply (((gm_mean n).scale (pe x p)).plus (ih (n+1))).congr
    · intro z
      rw [be,pow_succ]
      ring
    ring

theorem moment_mean (F : Q) (p : P) (s : ℕ) (x z₀ : ℝ) :
    Avg (fun z => ev x (pe x p/(s+1:ℝ)+z) F) (ev x z₀ (moment F p s)) := by
  have he := normal_mean x (translate p (s+1) F.num) 0
  let c : ℝ := (den F:ℝ)*(s+1:ℝ)^(F.num.length-1)
  have h : 0 < (den F:ℝ) := by exact_mod_cast den_pos F
  have hk := he.scale c⁻¹
  apply hk.congr
  · intro z
    rw [pow_zero,one_mul,shifted,ev]
    unfold c
    field_simp
  have hd : den (moment F p s) = den F*(s+1)^(F.num.length-1) :=
    Nat.sub_add_cancel (Nat.mul_pos (den_pos F) (by positivity))
  rw [ev,hd,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  simp only [moment,be,mul_zero,add_zero]
  rw [div_eq_inv_mul]

end Wits.Gaussian.Local.Low.Probe
end
end

/-! ### PracBoundSign -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem ev_var : ev x z varZ = z := by simp [ev,varZ,den,be,pe]
theorem ev_const (v : ℤ) : ev x z (constQ v) = v := by simp [ev,constQ,den,be,pe]
theorem ev_p (p : P) : ev x z (polyQ p) = pe x p := by simp [ev,polyQ,den,be]
theorem ev_div (F : Q) (s : ℕ) : ev x z (divideQ F s) = ev x z F / (s+1:ℝ) := by
  have hd : den (divideQ F s) = den F*(s+1) := Nat.sub_add_cancel (Nat.mul_pos (den_pos F) (Nat.succ_pos _))
  rw [ev,hd,ev,Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_div]
  rfl
theorem ev_proxy (p : P) : ev x z (proxy p) = pe z p := by
  have h (l : P) : be x z (l.map fun i => [i]) = pe z l := by
    induction l with
    | nil => simp [be,pe]
    | cons a l ih => simp [be,pe,ih]
  simp [ev,proxy,h,den]
theorem pe_abs (hx : |x| ≤ 1) (p : P) : |pe x p| ≤ absMass p := by
  induction p with
  | nil => simp [pe,absMass]
  | cons v p ih =>
    rw [pe,absMass,Nat.cast_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (by rw [Nat.cast_natAbs,Int.cast_abs]) (le_trans (mul_le_of_le_one_left (abs_nonneg _) hx) ih)

theorem pos_eval (hs : pos F = true) (hx : |x| ≤ 1) (z : ℝ) : 0 < ev x z F := by
  apply div_pos _ (by exact_mod_cast den_pos F)
  unfold pos at hs
  split at hs
  · rename_i v p he
    rw [he,be,be,pe,mul_zero,add_zero]
    have h1 : (absMass p:ℝ) < (v:ℝ) := by exact_mod_cast (of_decide_eq_true hs)
    have h2 := pe_abs hx p
    have h3 := (mul_le_of_le_one_left (abs_nonneg _) hx).trans h2
    rw [← abs_mul] at h3
    linarith only [(abs_le.mp h3).1,h1]
  contradiction

end Wits.Gaussian.Local.Low.Probe
end
end
