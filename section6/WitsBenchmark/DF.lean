/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DE

@[expose] public section

/-! Lane D, part F: Horner's rule, the exponential, forces and prices, the tests of the norm. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq gd gd_eq Has T4 M4 B4 X1 K25 K125 KC25 CF K5 KC5 CV CP Nd)

theorem PN.has {U : ℕ} (h : PN U) : Has U (fun v => val U v) 0 := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp,fun v _ => by show |val U v-_| ≤ 0; rw [hp.valD]; simp⟩
theorem _root_.Pan.Has.at {U : ℕ} {f : ℝ → ℝ} {r : ℝ} (h : Has U f r) : At U f r := has_val h
theorem At.mono {U : ℕ} {f : ℝ → ℝ} {r r' : ℝ} (h : At U f r) (hr : r ≤ r') : At U f r' := ⟨h.1,fun v hv => (h.2 v hv).trans hr⟩

theorem ep_w : ep 102 136 ≤ 1/2^65 := by unfold ep; norm_num
theorem ep_v : ep 104 136 ≤ 1/2^67 := by unfold ep; norm_num
theorem ep_n : ep 104 120 ≤ 1/2^83 := by unfold ep; norm_num
theorem ep_pos (s t : ℕ) : 0 ≤ ep s t := by unfold ep; positivity

/-! ### The exponential in `bell` -/
noncomputable def expV : List ℝ := [1/10321920,1/645120,1/46080,1/3840,1/384,1/48,1/8,1/2,1]
theorem expH_ok : List.Forall₂ (Pan.EC (1/2^104)) Pan.expH expV := by
  have H : ∀ (c n : ℕ) , 0 < n → c + N0*N0 = B4 + (2^104/n)*2^104 → Pan.EC (1/2^104) c (1/(n:ℝ)) := by
    intro c n hn h
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨2^104/n, h, Nat.div_le_self _ _, ?_, ?_⟩
    · have := fl_err (k:=2^104/n) (a:=2^104) (b:=n) (A:=2^104) (B:=n) (by norm_num) rfl rfl hn
      generalize ((2^104/n : ℕ):ℝ) = d at *
      rw [show 1/(n:ℝ)-d/2^104 = -((d-2^104/n)/2^104) by field_simp; (try ring),abs_neg,abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
      exact div_le_div_of_nonneg_right this (by positivity)
    · rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by linarith)).mpr hn'
  unfold Pan.expH expV
  refine .cons (by simpa using H _ 10321920 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 645120 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 46080 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 3840 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 384 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 48 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 8 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 2 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 1 (by norm_num) (by decide +kernel)) .nil))))))))
theorem exp9_ok : Has Pan.exp9 (fun _ => 1/185794560) (1/2^104) := by
  refine ⟨C (2^104/185794560), ⟨fun k hk => ?_, fun k => ?_, fun k => ?_, ?_⟩, fun v _ => ?_⟩
  · rw [coeff_C, if_neg (by omega)]
  · rw [coeff_C]; split_ifs <;> norm_num
  · rw [coeff_C]; split_ifs <;> norm_num
  · rw [pkz, eval_C]; exact_mod_cast (show Pan.exp9 = 2^104/185794560 + N0 by decide +kernel)
  · rw [aeval_C, algebraMap_int_eq, eq_intCast]
    norm_num [abs_le]
theorem hr_half {a : ℝ} (ha : |a| ≤ 0.08) : |Real.exp (-(a/2)) - Pan.hr a expV (1/185794560)| ≤ 1/2^67 := by
  have h := Real.exp_bound (x := -(a/2)) (n := 10) (by rw [abs_neg,abs_div,abs_two]; linarith) (by norm_num)
  have e : Pan.hr a expV (1/185794560) = ∑ m ∈ range 10, (-(a/2))^m / (Nat.factorial m) := by
    simp [Pan.hr, expV, sum_range_succ, Nat.factorial]; ring
  rw [e]; refine h.trans ?_
  have h2 : |(-(a/2))|^10 ≤ (0.04)^10 := pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_neg,abs_div,abs_two]; linarith) 10
  calc _ ≤ (0.04:ℝ)^10 * ((Nat.succ 10:ℕ) / ((Nat.factorial 10 : ℕ) * (10:ℕ))) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by norm_num [Nat.factorial]
/-- `exp (-s²/2)` -/
theorem bexp_ok {s : ℕ} (hs : PN s) (hs' : ∀ v : ℝ, |v| ≤ 1 → |val s v| ≤ 0.28) (k : ℕ → Bool) :
    (Pan.mr false s s fun a => Pan.hexp false a Pan.expH Pan.exp9 k) = false ∨
    ∃ e, (Pan.mr false s s fun a => Pan.hexp false a Pan.expH Pan.exp9 k) = k e ∧ At e (fun v => Real.exp (-(val s v^2/2))) (1/2^66) := by
  have u := ep_n
  have u0 := ep_pos 104 120
  have h₁ : Pan.Step false (Pan.mr false s s) fun Y => Has Y (fun v => val s v*val s v) (0.28*0+0.28*0+0*0+ep 104 120) := fun k => Pan.mr_ok hs.has hs.has hs' hs'
  refine h₁.bind (Q:=fun b => b = false ∨ ∃ e, b = k e ∧ At e (fun v => Real.exp (-(val s v^2/2))) (1/2^66)) (Or.inl rfl) fun a ha => ?_
  have hq : ∀ v : ℝ, |v| ≤ 1 → |val s v*val s v| ≤ 0.08 := fun v hv => by
    rw [abs_mul]; exact (mul_le_mul (hs' v hv) (hs' v hv) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine Pan.hexp_ok false (Q:=fun b => b = false ∨ ∃ e, b = k e ∧ At e (fun v => Real.exp (-(val s v^2/2))) (1/2^66)) (Or.inl rfl) (ρ:=1/2^79) (δ:=1/2^104)
    (ha.mono (by linarith : _ ≤ (1:ℝ)/2^83)) (by positivity) (by norm_num) (fun v hv => (hq v hv).trans (by norm_num)) (by norm_num at u ⊢; linarith) (by positivity) expH_ok
    (exp9_ok.mono (by norm_num)) (fun v _ => by rw [abs_of_nonneg] <;> norm_num) fun Y hY _ => ?_
  obtain ⟨a₁,a₂⟩ := hY.at
  refine Or.inr ⟨Y,rfl,a₁,fun v hv => ?_⟩
  have h3 := hr_half (hq v hv)
  have h4 := a₂ v hv
  show |val Y v-Real.exp (-(val s v^2/2))| ≤ _
  rw [show val s v^2/2 = val s v*val s v/2 by ring]
  rw [abs_sub_comm] at h3
  refine (abs_sub_le _ _ _).trans ((add_le_add h4 h3).trans (by norm_num))

/-! ### Horner's rule -/
theorem horn_step {s h p : ℕ} (hs : PN s) (hh : PN h) (hp : PN p) (k : ℕ → Bool) :
    red Pan.T2w Pan.M2 102 false (Nat.sub (Nat.add (Nat.add (Nat.mul h s) Pan.CH) (Nat.shiftLeft p 102)) (Nat.mul N0 (Nat.add h s))) k = false ∨
    ∃ U, red Pan.T2w Pan.M2 102 false (Nat.sub (Nat.add (Nat.add (Nat.mul h s) Pan.CH) (Nat.shiftLeft p 102)) (Nat.mul N0 (Nat.add h s))) k = k U ∧
      At U (fun v => val h v*(4*val s v)+val p v) (1/2^65) := by
  rw [show Nat.shiftLeft p 102 = p*2^102 from Nat.shiftLeft_eq _ _]
  have e₁ : ((Pan.CH:ℕ):ℤ) = N0*N0+Pan.B2w-N0*2^102 := by decide +kernel
  rcases red_mul Pan.rc2w false k ((((Lin.of hh).mul (Lin.of hs)).add ((Lin.of hp).smul (2^102)).up).mono (by norm_num))
    (a:=h*s+Pan.CH+p*2^102) (b:=N0*(h+s)) (by rw [Nat.cast_add,Nat.cast_add,e₁]; push_cast; ring) with h | ⟨U,h,h',h₀⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h,h',fun v hv => ?_⟩
  refine le_of_eq_of_le (congrArg abs ?_) ((h₀ v hv).trans ep_w)
  push_cast; field_simp; (try ring)
theorem horn_ok {s : ℕ} (hs : PN s) (hs' : ∀ v : ℝ, |v| ≤ 1 → |val s v| ≤ 0.2702) {p : ℕ → ℕ} : ∀ (N : ℕ) (h : ℕ) (k : ℕ → Bool), N ≤ 20 →
    (∀ i < N, PN (p i)) → PN h → Pan.horn s (desc 0 N p) h k = false ∨ ∃ U, Pan.horn s (desc 0 N p) h k = k U ∧
      At U (fun v => val h v*(4*val s v)^N+∑ i ∈ range N, val (p i) v*(4*val s v)^i) (N*(6/2^65))
  | 0, h, k, _, _, hh => Or.inr ⟨h,rfl,hh,fun v _ => by simp⟩
  | N+1, h, k, hN, hp, hh => by
    have E : ∀ (a : ℕ) (l : List ℕ), Pan.horn s (a::l) h k = red Pan.T2w Pan.M2 102 false (Nat.sub (Nat.add (Nat.add (Nat.mul h s) Pan.CH) (Nat.shiftLeft a 102))
      (Nat.mul N0 (Nat.add h s))) fun h => Pan.horn s l h k := fun _ _ => rfl
    rw [desc_succ,zero_add,E]
    rcases horn_step hs hh (hp N (Nat.lt_succ_self N)) (fun h => Pan.horn s (desc 0 N p) h k) with h₁ | ⟨U,h₁,hU,hU'⟩
    · exact Or.inl h₁
    rcases horn_ok hs hs' N U k (by omega) (fun i hi => hp i (by omega)) hU with h₂ | ⟨W,h₂,hW,hW'⟩
    · exact Or.inl (h₁.trans h₂)
    refine Or.inr ⟨W,h₁.trans h₂,hW,fun v hv => ?_⟩
    have a₁ := hW' v hv
    have a₂ := hU' v hv
    have a₃ : |(4*val s v)^N| ≤ 6 := by
      rw [abs_pow]
      have : |4*val s v| ≤ 1.0808 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith [hs' v hv]
      refine (pow_le_pow_left₀ (abs_nonneg _) this N).trans ((pow_le_pow_right₀ (by norm_num) (show N ≤ 20 by omega)).trans (by norm_num))
    have e : val W v-(val h v*(4*val s v)^(N+1)+∑ i ∈ range (N+1), val (p i) v*(4*val s v)^i) =
        (val W v-(val U v*(4*val s v)^N+∑ i ∈ range N, val (p i) v*(4*val s v)^i))+(val U v-(val h v*(4*val s v)+val (p N) v))*(4*val s v)^N := by
      rw [sum_range_succ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add a₁ (b:=_) (d:=1/2^65*6) ?_).trans (le_of_eq ?_))
    · rw [abs_mul]; exact mul_le_mul a₂ a₃ (abs_nonneg _) (by positivity)
    · push_cast; ring

/-- the row polynomial with its density -/
noncomputable def rowV (p : ℕ → ℕ) (s : ℕ) (v : ℝ) : ℝ := Real.exp (-(val s v^2/2))*∑ i ∈ range 20, val (p i) v*(4*val s v)^i
/-- the size of the polynomial, for a good error of the product -/
theorem bell_ok {s : ℕ} (hs : PN s) (hs' : ∀ v : ℝ, |v| ≤ 1 → |val s v| ≤ 0.2702) {p : ℕ → ℕ} (hp : ∀ i < 20, PN (p i))
    (hB : ∀ v : ℝ, |v| ≤ 1 → |∑ i ∈ range 20, val (p i) v*(4*val s v)^i| ≤ 2^15) (k : ℕ → ℕ → Bool) :
    Pan.bell (desc 0 20 p) s k = false ∨ ∃ h e, Pan.bell (desc 0 20 p) s k = k h e ∧ PN h ∧ PN e ∧ ∀ v : ℝ, |v| ≤ 1 → |val h v*val e v-rowV p s v| ≤ 1/2^51+1/2^57 := by
  unfold Pan.bell
  rcases bexp_ok hs (fun v hv => (hs' v hv).trans (by norm_num)) (fun e => Pan.horn s (desc 0 20 p) N0 fun h => k h e) with h₁ | ⟨e,h₁,he,he'⟩
  · exact Or.inl h₁
  rcases horn_ok hs hs' 20 N0 (fun h => k h e) le_rfl hp pn_N0 with h₂ | ⟨h,h₂,hh,hh'⟩
  · exact Or.inl (h₁.trans h₂)
  refine Or.inr ⟨h,e,h₁.trans h₂,hh,he,fun v hv => ?_⟩
  have a₁ := he' v hv
  have a₂ := hh' v hv
  (try dsimp only at a₁ a₂)
  rw [val_N0,zero_mul,zero_add] at a₂
  have hH := hB v hv
  unfold rowV
  set S := ∑ i ∈ range 20, val (p i) v*(4*val s v)^i
  set E := Real.exp (-(val s v^2/2))
  have hE : |E| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (val s v)])
  have e₁ : val h v*val e v-E*S = val h v*(val e v-E)+E*(val h v-S) := by ring
  have hh1 : |val h v| ≤ 2^15+1 := by
    have := abs_sub_abs_le_abs_sub (val h v) S
    have := a₂.trans (show ((20:ℕ):ℝ)*(6/2^65) ≤ 1 by norm_num)
    linarith
  rw [e₁]
  refine (abs_add_le _ _).trans ((add_le_add (b:=(2^15+1)*(1/2^66)) (d:=1*(((20:ℕ):ℝ)*(6/2^65))) ?_ ?_).trans (by norm_num))
  · rw [abs_mul]; exact mul_le_mul hh1 a₁ (abs_nonneg _) (by norm_num)
  · rw [abs_mul]; exact mul_le_mul hE a₂ (abs_nonneg _) (by norm_num)
end PanD
