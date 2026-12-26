/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundMean

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem raw_mean (D : P) (s : ℕ) (hs : 0 < (s:ℝ)) (f : B) (n : ℕ) (u v : P)
    (hu : pe x u = (s:ℝ)^n * mixN (pe x D/s) n 0)
    (hv : pe x v = (s:ℝ)^(n+1) * mixN (pe x D/s) (n+1) 0) :
    Avg (fun z => (pe x D/s+z)^n*be x (pe x D/s+z) f)
      (pe x (raw D s f n u v) / (s:ℝ)^(n+f.length-1)) := by
  induction f generalizing n u v with
  | nil => simpa [be,pe,raw] using avg_const 0
  | cons p f ih =>
    have hw : pe x (plus (times D v) (scale (Int.ofNat ((n+1)*s*s)) u)) =
        (s:ℝ)^(n+2) * mixN (pe x D/s) (n+2) 0 := by
      rw [pe_plus,pe_times,pe_scale,hu,hv,mix_next]
      rw [pow_succ,pow_succ _ (n+1),pow_succ]
      simp only [Int.ofNat_eq_natCast]
      push_cast
      field_simp
    apply (((mix_mean (pe x D/s) n 0).scale (pe x p)).plus (ih (n+1) v _ hv hw)).congr
    · intro z
      rw [pow_zero,one_mul,be,pow_succ]
      ring
    rw [raw,pe_plus,pe_scale,pe_times,hu]
    simp only [List.length_cons,show n+1+f.length-1=n+f.length by omega,
      show n+(f.length+1)-1=n+f.length by omega,Int.ofNat_eq_natCast,
      Int.cast_natCast,Nat.cast_pow,pow_add]
    try push_cast
    field_simp

theorem fast_mean (F : Q) (p : P) (s : ℕ) (x z₀ : ℝ) :
    Avg (fun z => ev x (pe x p/(s+1:ℝ)+z) F) (ev x z₀ (fastMoment F p s)) := by
  have h := raw_mean (x:=x) p (s+1) (by positivity) F.num 0 [1] p
    (by simp [pe,mixN,gm]) (by simp [mixN,gm];field_simp)
  simp only [pow_zero,one_mul,zero_add,Nat.cast_add,Nat.cast_one] at h
  apply (h.scale (den F:ℝ)⁻¹).congr
  · intro z
    rw [ev,← div_eq_inv_mul]
  have hd : den (fastMoment F p s) = den F*(s+1)^(F.num.length-1) :=
    Nat.sub_add_cancel (Nat.mul_pos (den_pos F) (by positivity))
  rw [ev,hd,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  simp only [fastMoment,be,mul_zero,add_zero,div_eq_mul_inv,mul_inv]
  ring

end Wits.Gaussian.Local.Low.Probe
