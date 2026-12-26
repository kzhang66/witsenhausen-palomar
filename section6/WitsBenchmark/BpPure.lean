/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpFamN

@[expose] public section

/-! The energy, jump and strip tests of a nominal phase. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp.N
open Finset
open Wits.Gaussian.V13.FixedPath (phaseCut pointW cellSeries val430 row430 sf430 d430 d430_pos g430 jump430 weight430 source430)
open Wits.Gaussian.V14.Outer.Debit.Common (leftCell rightCell)
open Wits.Gaussian.V14.Outer.Debit.Common.Shell (weightedEnergy weightedJumps strip430 edge430 boundary430 roundedCell)
open Wits.Gaussian.V14.Outer.Rows.Thirteen (free)
open Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
def EN (Zs : List (List ℕ)) (c : List ℕ) (g : List (List ℕ)) : ℤ := sumZ 13 fun i => sumZ 48 fun j => ((Wn Zs qs48 c i j:ℤ)+100000000)*(|gZ g i j|+200000)^2
def ED (c : List ℕ) (e : List (List ℕ)) : ℤ := sumZ 12 fun k => if k = 6 then 0 else ((Sn c (k+1):ℤ)+100000000)*(|eZ e k|+200000)^2
def PTest (c : List ℕ) (g e : List (List ℕ)) : Prop := EN zs75 c g*10^32 ≤ 299*2^416 ∧ ED c e*10^33 ≤ 147*2^416 ∧
  ∀ i : Fin 13, ∀ k : Fin 25, |gZ g i (50+k)| * 10^15 ≤ 1139*2^96
instance (c : List ℕ) (g e : List (List ℕ)) : Decidable (PTest c g e) := by unfold PTest;infer_instance
theorem strip_nodes : ∀ k : Fin 25, zN.getD (50+k) 0 = nominal_pos k ∧ zD.getD (50+k) 1 = nominal_div := by decide +kernel
theorem zr_strip (k : Fin 25) : zr (50+k) = roundedCell k := by rw [zr,zv,(strip_nodes k).1,(strip_nodes k).2,nominal_pos_eq]
theorem γ_eq (g : List (List ℕ)) (i j : ℕ) : γ g i j = (gZ g i j:ℝ)/2^96 := by
  rw [gZ,γ,Int.cast_sub,sub_div,Int.cast_natCast]
  norm_num
theorem big : (1e-60:ℝ)+10261/(d430:ℝ) ≤ 100000000/2^224 := by
  rw [d430,Nat.cast_pow,Nat.cast_ofNat]
  norm_num
/-- product of a weight and a square -/
theorem term {W : ℕ} {Y : ℤ} {w y : ℤ} {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 10261) (hw : |(W:ℝ)/2^224-val430 w| ≤ 1e-60) (hy : |(Y:ℝ)/2^96-val430 y| ≤ 2.5e-24) :
    ((w:ℝ)+b)*(y:ℝ)^2/(d430:ℝ)^3 ≤ ((((W:ℤ)+100000000)*(|Y|+200000)^2:ℤ):ℝ)/2^416 := by
  have hd := d430_pos
  have e1 : ((w:ℝ)+b)*(y:ℝ)^2/(d430:ℝ)^3 = (val430 w+b/d430)*val430 y^2 := by
    rw [val430,val430,div_pow,←add_div,div_mul_div_comm,←pow_succ']
  have e2 : ((((W:ℤ)+100000000)*(|Y|+200000)^2:ℤ):ℝ)/2^416 = ((W:ℝ)/2^224+100000000/2^224)*((|(Y:ℝ)|+200000)/2^96)^2 := by
    push_cast
    rw [div_pow,←pow_mul,←add_div,div_mul_div_comm,←pow_add]
  rw [e1,e2]
  have h1 := (abs_le.mp hw).1
  have h2 : b/d430 ≤ 10261/d430 := by gcongr
  have h3 := big
  have h4 := abs_sub_abs_le_abs_sub (val430 y) ((Y:ℝ)/2^96)
  rw [abs_sub_comm (val430 y),abs_div (Y:ℝ),abs_of_pos (by positivity : (0:ℝ) < 2^96)] at h4
  have h5 : |val430 y| ≤ (|(Y:ℝ)|+200000)/2^96 := by
    rw [add_div]
    have : (2.5e-24:ℝ) ≤ 200000/2^96 := by norm_num
    linarith
  rw [←sq_abs (val430 y)]
  have p : (0:ℝ) ≤ (W:ℝ)/2^224+100000000/2^224 := by positivity
  exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h5 2) p)
/-- the free cut `k` is the cut `mk k` in the numbering of the seams -/
def mk (k : Fin 11) : Fin 12 := if k.val < 6 then ⟨k,by omega⟩ else ⟨k.val+1,by omega⟩
theorem mk_eq (k : Fin 11) : free k = (mk k).succ.castSucc ∧ leftCell k = (mk k).castSucc ∧ rightCell k = (mk k).succ := by
  revert k;decide +kernel
theorem edge_eq (θ : ℝ) (k : Fin 11) : edge430 θ k = jump430 θ (mk k) := by
  rw [edge430,boundary430,boundary430,(mk_eq k).1,(mk_eq k).2.1,(mk_eq k).2.2]
  rfl
theorem case_of {n : Fin 11} {c : List ℕ} {g e : List (List ℕ)} (G : Got (roundedPhase n) qs48 zs75 c zr g e) (h : PTest c g e) : NominalCase n := by
  obtain ⟨h1,h2,h3⟩ := h
  have hd3 : (0:ℝ) < (d430:ℝ)^3 := pow_pos d430_pos 3
  have hT : (0:ℝ) < 2^416 := by positivity
  refine ⟨?_,?_,fun i k => ?_⟩
  · rw [←nominal_energy_eq]
    have hs : (weightedEnergy (roundedPhase n):ℝ)/(d430:ℝ)^3 ≤ (EN zs75 c g:ℝ)/2^416 := by
      rw [weightedEnergy,EN,sumZ_eq,Int.cast_sum,Int.cast_sum,sum_div,sum_div,←Fin.sum_univ_eq_sum_range (fun i => (((sumZ 48 fun j => ((Wn zs75 qs48 c i j:ℤ)+100000000)*(|gZ g i j|+200000)^2:ℤ):ℝ))/2^416) 13]
      refine sum_le_sum fun i _ => ?_
      rw [sumZ_eq,Int.cast_sum,Int.cast_sum,sum_div,sum_div,←Fin.sum_univ_eq_sum_range (fun j => ((((Wn zs75 qs48 c i j:ℤ)+100000000)*(|gZ g i j|+200000)^2:ℤ):ℝ)/2^416) 48]
      refine sum_le_sum fun j _ => ?_
      have hy := G.node i j
      rw [γ_eq] at hy
      have := term (b:=10261) (by norm_num) le_rfl (G.wt i j) (hy.trans (by norm_num))
      push_cast at this ⊢
      exact this
    have q1 : (EN zs75 c g:ℝ)*10^32 ≤ 299*2^416 := by exact_mod_cast h1
    have q2 : (EN zs75 c g:ℝ)/2^416 ≤ 299/10^32 := by
      rw [div_le_div_iff₀ hT (by positivity)]
      exact q1
    have q3 := hs.trans q2
    rw [div_le_div_iff₀ hd3 (by positivity)] at q3
    have : (10:ℝ)^32*(weightedEnergy (roundedPhase n):ℝ) ≤ 299*(d430:ℝ)^3 := by linarith
    exact_mod_cast this
  · rw [←nominal_jumps_eq]
    have hs : (weightedJumps (roundedPhase n):ℝ)/(d430:ℝ)^3 ≤ (ED c e:ℝ)/2^416 := by
      have hm : ∀ f : ℕ → ℝ, ∑ k : Fin 11, f (mk k) = ∑ k : Fin 12, if (k:ℕ) = 6 then 0 else f k := by
        intro f
        have e : ∀ k : Fin 11, ((mk k:Fin 12):ℕ) = if (k:ℕ) < 6 then (k:ℕ) else (k:ℕ)+1 := by intro k;rw [mk];split <;> rfl
        simp only [e]
        rw [Fin.sum_univ_eq_sum_range (fun k => f (if k < 6 then k else k+1)) 11,Fin.sum_univ_eq_sum_range (fun k => if k = 6 then (0:ℝ) else f k) 12]
        simp [sum_range_succ]
      rw [weightedJumps,ED,sumZ_eq,Int.cast_sum,Int.cast_sum,sum_div,sum_div,←Fin.sum_univ_eq_sum_range (fun k => (((if k = 6 then 0 else ((Sn c (k+1):ℤ)+100000000)*(|eZ e k|+200000)^2:ℤ):ℝ))/2^416) 12]
      refine (sum_le_sum (g:=fun k : Fin 11 => ((((Sn c ((mk k:ℕ)+1):ℤ)+100000000)*(|eZ e (mk k)|+200000)^2:ℤ):ℝ)/2^416) fun k _ => ?_).trans (le_of_eq ?_)
      · have hy := G.jump (mk k)
        rw [←edge_eq] at hy
        have hw := G.src (free k)
        have es : ((free k:Fin 14):ℕ) = (mk k:ℕ)+1 := by rw [(mk_eq k).1];rfl
        rw [es] at hw
        have := term (b:=1026) (by norm_num) (by norm_num) hw (hy.trans (by norm_num))
        push_cast at this ⊢
        exact this
      · rw [hm (fun k => ((((Sn c (k+1):ℤ)+100000000)*(|eZ e k|+200000)^2:ℤ):ℝ)/2^416)]
        refine sum_congr rfl fun k _ => ?_
        split <;> simp
    have q1 : (ED c e:ℝ)*10^33 ≤ 147*2^416 := by exact_mod_cast h2
    have q2 : (ED c e:ℝ)/2^416 ≤ 147/10^33 := by
      rw [div_le_div_iff₀ hT (by positivity)]
      exact q1
    have q3 := hs.trans q2
    rw [div_le_div_iff₀ hd3 (by positivity)] at q3
    have : (10:ℝ)^33*(weightedJumps (roundedPhase n):ℝ) ≤ 147*(d430:ℝ)^3 := by linarith
    exact_mod_cast this
  · rw [←nominal_strip_eq]
    have hs := G.strip i (50+k) (by rw [len75];omega)
    rw [γ_eq,zr_strip] at hs
    have q1 : |(gZ g i (50+k):ℝ)| * 10^15 ≤ 1139*2^96 := by exact_mod_cast h3 i k
    have q2 : |(gZ g i (50+k):ℝ)/2^96| ≤ 1.139e-12 := by
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^96),div_le_iff₀ (by positivity)]
      linarith
    have hf : |val430 (sf430 (0.04*pointW (phaseCut (roundedPhase n)) i (roundedCell k)))-0.04*pointW (phaseCut (roundedPhase n)) i (roundedCell k)| ≤ 1e-60 := by
      generalize 0.04*pointW (phaseCut (roundedPhase n)) i (roundedCell k) = x
      have hd := d430_pos
      have h1 := Int.floor_le (x*(d430:ℝ))
      have h2 := Int.lt_floor_add_one (x*(d430:ℝ))
      rw [val430,sf430,show ((⌊x*(d430:ℝ)⌋:ℤ):ℝ)/d430-x = ((⌊x*(d430:ℝ)⌋:ℤ)-x*d430)/d430 by rw [eq_div_iff hd.ne',sub_mul,div_mul_cancel₀ _ hd.ne'],abs_div,abs_of_pos hd,div_le_iff₀ hd]
      have h3 : (1:ℝ) ≤ 1e-60*d430 := by
        rw [d430,Nat.cast_pow,Nat.cast_ofNat]
        norm_num
      refine le_trans ?_ h3
      rw [abs_le]
      constructor <;> linarith
    have hv : |val430 (strip430 (roundedPhase n) i (roundedCell k))| ≤ 1.14e-12 := by
      rw [strip430,Wits.Gaussian.V13.FixedPath.phase_sub]
      have a := abs_le.mp hs
      have b := abs_le.mp q2
      have d := abs_le.mp hf
      rw [abs_le]
      constructor <;> norm_num at a b d ⊢ <;> linarith [a.1,a.2,b.1,b.2,d.1,d.2]
    rw [val430,abs_div,abs_of_pos d430_pos,div_le_iff₀ d430_pos] at hv
    have : (10:ℝ)^14*|(strip430 (roundedPhase n) i (roundedCell k):ℝ)| ≤ 114*(d430:ℝ) := by linarith
    exact_mod_cast this
end Bp.N
