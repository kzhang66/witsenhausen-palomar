/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.LEConst

@[expose] public section

/-! Lane E, part 4: reduction of `Fits` and `SegFits` to statements on integers. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace PanPlan.Static
open Pan (Nd Gd Pd Sg St Cd Cr)
variable {m : ℕ}
def stT (N : ℕ) : St → Prop
  | .ok e _ _ [] => N ≤ e
  | _ => False
instance (N : ℕ) (s : St) : Decidable (stT N s) := by
  cases s with
  | bad => exact .isFalse id
  | ok e q b l => cases l with
    | nil => exact Nat.decLe _ _
    | cons _ _ => exact .isFalse id
def segT (D : Desc m) (j : ℕ) (s : Sg) : Prop :=
  s.j = j ∧ s.b.k0 = D.K j ∧ (s.b'.n = 0 ∨ s.b'.k0 = s.b.k0+s.b.n) ∧ s.b.k0+s.b.n+s.b'.n = D.K (j+1) ∧ (j = 0 ∨ j = m+1 → s.b'.n = 0) ∧
  (1 ≤ j → j ≤ m → 2*s.b.n ≤ D.c j-D.c (j-1) ∧ D.c j-D.c (j-1) ≤ 2*s.b.n+1) ∧
  (∀ l < m+1, j ≤ l+2 → l ≤ j+1 → D.ex l ≤ s.b.hm ∧ D.ex l ≤ s.b'.hm) ∧ (s.b.hm ≤ 48 ∧ s.b'.hm ≤ 48) ∧ (j = 0 → s.b.t0+D.ex 0 ≤ s.b.hm+D.tE) ∧
  (j = m+1 → s.b.t0+D.ex m ≤ s.b.hm+D.tE) ∧ (1 ≤ j → j ≤ m → s.b.t0+D.ex (j-1) ≤ s.b.hm+D.tM ∧ s.b'.t0+D.ex j ≤ s.b'.hm+D.tM) ∧
  stT (if j = 0 then D.ex 0+112 else D.ex (j-1)+36) s.st ∧ (if j = 0 then 1361 ≤ s.rn else s.rn = 0) ∧
  (if j ≤ 1 then 1361 ≤ s.rf else s.rf+1 = D.c (j-1)-D.c (j-2)) ∧ (if j ≤ m then s.ln = 0 else 1361 ≤ s.ln) ∧
  (if j+1 ≤ m then s.lf = D.c (j+1)-D.c j else 1361 ≤ s.lf)
instance (D : Desc m) (j : ℕ) (s : Sg) : Decidable (segT D j s) := by unfold segT; infer_instance
theorem seg_of {D : Desc m} {j : ℕ} {s : Sg} (h : segT D j s) : SegFits D j s := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := h
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,fun l hl => h₇ l (by omega),h₈,h₉,h₁₀,h₁₁,?_,h₁₃,h₁₄,h₁₅,h₁₆⟩
  generalize s.st = t at *
  match t,h₁₂ with
  | .ok e q b [],h => exact ⟨e,q,b,rfl,h⟩

/-- the part of `Fits` on natural numbers; `eN, eS, eJ` are integer bounds of the tolerances, `tr` marks the tracked cells -/
def fitT (D : Desc m) (p : Pd) (tr : Fin (m+1) → Bool) (eN : Fin (m+1) → ℕ) (eS eJ : ℕ) (a h : ℤ) : Prop :=
  (p.x:ℤ) = Pan.N0+a+h*2^256 ∧ p.x1 = p.x+D.e*2^104 ∧ p.cuts = List.ofFn D.cuts ∧ p.cells = List.ofFn D.cells ∧
  ((∀ i, (D.cuts i).length ≤ 21) ∧ ∀ i, 1 ≤ (D.cells i).length ∧ (D.cells i).length ≤ 11 ∧ ∀ l ∈ D.cells i, l.length ≤ 21) ∧
  (p.cd.length = m+1 ∧ ∀ i : Fin (m+1), (p.cd.getD i ⟨0,0,0⟩).c = D.C i ∧ (p.cd.getD i ⟨0,0,0⟩).sh = D.sh i ∧
    |(((p.cd.getD i ⟨0,0,0⟩).L:ℤ)*2^91-(D.sh i:ℤ)*L2:ℤ)| +(D.sh i:ℤ)*2^10 ≤ 2^91) ∧
  2000 ≤ D.c 0 ∧ D.c m ≤ 14200 ∧ (∀ j < m, D.c j+850 ≤ D.c (j+1) ∧ D.c (j+1) ≤ D.c j+1200) ∧ (∀ i, D.sh i ≤ 48) ∧
  (∀ j < m, D.ex j ≤ D.ex (j+1)+20 ∧ D.ex (j+1) ≤ D.ex j+20) ∧
  (p.cr.length = m+1 ∧ ∀ i : Fin (m+1), (p.cr.getD i ⟨0,0,0,0,false,0⟩).c = D.C i ∧ (p.cr.getD i ⟨0,0,0,0,false,0⟩).eN ≤ eN i ∧
    (tr i = true → (p.cr.getD i ⟨0,0,0,0,false,0⟩).st = true ∧ (p.cr.getD i ⟨0,0,0,0,false,0⟩).eS ≤ eS) ∧
    ∀ k : Fin m, i = k.succ → (p.cr.getD i ⟨0,0,0,0,false,0⟩).eJ ≤ eJ ∧ ((p.cr.getD i ⟨0,0,0,0,false,0⟩).eJ = 0 ↔ k = D.k)) ∧
  p.fi = D.k.val+1 ∧ p.free = D.cuts D.k.castSucc.succ ∧
  D.G < 2^6144 ∧ ∀ n < 24, D.G/2^(256*n)%2^256 ≤ 2^124+20282409603651670423947251 ∧ 2^124 ≤ D.G/2^(256*n)%2^256+20282409603651670423947251
instance (D : Desc m) (p : Pd) (tr : Fin (m+1) → Bool) (eN : Fin (m+1) → ℕ) (eS eJ : ℕ) (a h : ℤ) : Decidable (fitT D p tr eN eS eJ a h) := by
  unfold fitT; infer_instance

noncomputable section
open Real
theorem fits_of {D : Desc m} {g : Gd} {p : Pd} {tr : Fin (m+1) → Bool} {eN : Fin (m+1) → ℕ} {eS eJ : ℕ} {a h : ℤ} (hg : Common D.q g)
    (hx : |(a:ℝ)/2^104-D.x₀| ≤ 1/2^104 ∧ |(h:ℝ)/2^104-D.h| ≤ 1/2^104) (hs : |(p.pin:ℝ)/2^104-D.s| ≤ 1/2^104) (ht : ∀ i, D.track i → tr i = true)
    (h₁ : ∀ i, (eN i:ℝ)/2^104 ≤ D.eN i) (h₂ : (eS:ℝ)/2^104 ≤ D.eS) (h₃ : ∀ k, (eJ:ℝ)/2^104 ≤ D.eJ k)
    (hk : |(p.kr:ℝ)/2^104-D.rate/5/√(2*π)| ≤ 1/2^104) (hF : (p.eF:ℝ)/2^104 ≤ D.eF) (H : fitT D p tr eN eS eJ a h) : Fits D g p := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,⟨b₁,b₂⟩,c₁,c₂,c₃,c₄,c₅,⟨d₁,d₂⟩,e₁,e₂,f₁,f₂⟩ := H
  have cast {x y : ℕ} (h : x ≤ y) : (x:ℝ)/2^104 ≤ y/2^104 := div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  refine ⟨hg,⟨a,h,a₁,hx⟩,a₂,hs,a₃,a₄,a₅,forall₂_fin ⟨0,0,0⟩ b₁ fun i => ?_,c₁,c₂,c₃,c₄,c₅,forall₂_fin ⟨0,0,0,0,false,0⟩ d₁ fun i => ?_,e₁,e₂,hk,hF,f₁,
    fun n hn => ?_⟩
  · obtain ⟨q₁,q₂,q₃⟩ := b₂ i
    refine ⟨q₁,q₂,?_⟩
    generalize (p.cd.getD i ⟨0,0,0⟩).L = L at *
    have q : |((L:ℝ)*2^91-D.sh i*L2:ℝ)| +(D.sh i:ℝ)*2^10 ≤ 2^91 := by
      have := (Int.cast_le (R := ℝ)).mpr q₃
      push_cast at this; norm_num at this ⊢; exact this
    have l := log2
    have hS : (0:ℝ) ≤ D.sh i := Nat.cast_nonneg _
    have l' := mul_le_mul_of_nonneg_left l hS
    rw [←abs_of_nonneg hS,←abs_mul,abs_of_nonneg hS] at l'
    have e₁ : (L:ℝ)/2^209-D.sh i*Real.log 2 = (L*2^91-D.sh i*L2)/2^300-D.sh i*(Real.log 2-L2/2^300) := by field_simp; (try ring)
    have q' : |(((L:ℝ)*2^91-D.sh i*L2)/2^300:ℝ)| ≤ ((2:ℝ)^91-(D.sh i:ℝ)*2^10)/2^300 := by
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^300)]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [e₁]
    refine (abs_sub _ _).trans ((add_le_add q' l').trans_eq ?_)
    field_simp; (try ring)
  · obtain ⟨q₁,q₂,q₃,q₄⟩ := d₂ i
    refine ⟨q₁,(cast q₂).trans (h₁ i),fun hi => ⟨(q₃ (ht i hi)).1,(cast (q₃ (ht i hi)).2).trans h₂⟩,fun k hk => ⟨(cast (q₄ k hk).1).trans (h₃ k),(q₄ k hk).2⟩⟩
  · obtain ⟨q₁,q₂⟩ := f₂ n hn
    rw [dig]
    generalize D.G/2^(256*n)%2^256 = y at *
    have r₁ : (y:ℝ) ≤ 2^124+20282409603651670423947251 := by exact_mod_cast q₁
    have r₂ : (2:ℝ)^124 ≤ y+20282409603651670423947251 := by exact_mod_cast q₂
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104),div_le_iff₀ (by positivity),abs_le]
    clear * - r₁ r₂
    constructor
    · rw [neg_le_sub_iff_le_add]; refine r₂.trans ?_; gcongr; norm_num
    · rw [sub_le_iff_le_add']; refine r₁.trans ?_; gcongr; norm_num

/-- the factor of the free cut -/
theorem rate_of {x : ℕ} {R : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 6.25) {n d : ℕ} (hd : 0 < d) (hr : R = n/d)
    (h : |((x:ℤ)*(5*(d:ℤ))*2^56-(n:ℤ)*(Wits.Gaussian.V14.FitRule.C160:ℤ):ℤ)| +(n:ℤ) ≤ 5*(d:ℤ)*2^56) : |(x:ℝ)/2^104-R/5/√(2*π)| ≤ 1/2^104 := by
  obtain ⟨p₁,p₂⟩ := unit160
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h' : |((x:ℝ)*(5*d)*2^56-n*Wits.Gaussian.V14.FitRule.C160:ℝ)| +(n:ℝ) ≤ 5*(d:ℝ)*2^56 := by
    have := (Int.cast_le (R := ℝ)).mpr h
    push_cast at this; norm_num at this ⊢; exact this
  have hs : 0 < √(2*π) := by positivity
  set c : ℝ := (Wits.Gaussian.V14.FitRule.C160:ℝ)
  set u := 1/√(2*π) with hu
  have e : (x:ℝ)/2^104-R/5/√(2*π) = ((x*(5*d)*2^56-n*c)/2^160-n*(u-c/2^160))/(5*d) := by
    rw [hr,div_eq_mul_one_div _ √(2*π),←hu]; field_simp; (try ring)
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 5*d),div_le_iff₀ (by positivity)]
  have a₁ : |(((x:ℝ)*(5*d)*2^56-n*c)/2^160:ℝ)| ≤ (5*(d:ℝ)*2^56-(n:ℝ))/2^160 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^160)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have a₂ : |((n:ℝ)*(u-c/2^160):ℝ)| ≤ (n:ℝ)*(1/2^160) := by
    rw [abs_mul,abs_of_nonneg hn]
    refine mul_le_mul_of_nonneg_left ?_ hn
    rw [add_div] at p₂
    rw [abs_le]; constructor <;> linarith [show (0:ℝ) < 1/2^160 by positivity]
  refine (abs_sub _ _).trans ((add_le_add a₁ a₂).trans_eq ?_)
  field_simp; (try ring)
end
end PanPlan.Static
