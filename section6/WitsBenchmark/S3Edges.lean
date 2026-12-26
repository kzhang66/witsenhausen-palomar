/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Grid

@[expose] public section

/-! The two end cells of the arc and wide families, from the modules
V14NewGramBernstein{TerminalData, TerminalValues, TerminalCells}.lean (without the local family). -/

section ModTerminalData
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxHeartbeats 24000000
set_option maxRecDepth 27000
set_option Elab.async false

def signedMargin (k : ℕ) (l : List ℤ) (p : Outer.Polynomial) :=
  decide (((k*cutDen+100*(magnitude l+bulk units 1 p):ℕ):ℤ) < 200*l.headD 0*(200:ℤ)^20)

def terminalCheck (k : ℕ) (left : Bool) (χ : List ℤ) : Outer.Polynomial → Bool
  | [] => false
  | l::p => signedMargin k (if left then difference l χ else difference χ l) p

def terminalChecks {m : ℕ} (W : ℤ) (T : ℕ) (χ : List ℤ)
    (c : Fin (m+2) → List ℤ) (v : Fin (m+1) → Outer.Polynomial) :=
  (c 0 = [-W,0] ++ List.replicate 19 (0:ℤ)) ∧
  (c (Fin.last (m+1)) = [W,0] ++ List.replicate 19 (0:ℤ)) ∧
  terminalCheck T true χ (v 0) = true ∧ terminalCheck T false χ (v (Fin.last m)) = true

theorem terminal_arc : terminalChecks (m:=11) 35200000000000000000000 3900 offset12
    Outer.Arc.cuts Outer.Arc.cells := by unfold terminalChecks;decide +kernel

theorem terminal_wide : terminalChecks (m:=12) 39520000000000000000000 4450 offsetWide
    Outer.Wide13.cuts Outer.Wide13.cells := by unfold terminalChecks;decide +kernel

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables
end
end ModTerminalData

section ModTerminalValues
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}


theorem signed_margin (hl : l.length=21) (hx : |x| ≤ 1.05)
    (ht : signedMargin k l p = true) :
    (k:ℝ)/100+(bulk units 1 p:ℝ)/cutDen < cutPos x l := by
  simp only [signedMargin,decide_eq_true_eq] at ht
  have hs : (k:ℝ)*cutDen+100*((magnitude l:ℝ)+(bulk units 1 p:ℝ)) <
      200*(l.headD 0:ℝ)*200^20 := by exact_mod_cast ht
  have hd : 0 < (cutDen:ℝ) := by norm_num [cutDen,Outer.scale]
  have he : (l.headD 0:ℝ)*200^20 = Outer.ordinate (l.headD 0)*cutDen := by
    unfold Outer.ordinate cutDen
    norm_num [Outer.scale]
    ring
  have hg : ((magnitude l:ℝ)+(bulk units 1 p:ℝ))/cutDen < 2*Outer.ordinate (l.headD 0)-(k:ℝ)/100 := by
    rw [div_lt_iff₀ hd]
    linarith only [he,hs]
  rw [add_div] at hg
  unfold magnitude at hg
  rw [←cut_value]
  linarith only [hg,charge_lower hl hx (hx.trans (by norm_num : (1.05:ℝ) ≤ ((210:ℕ):ℝ)/200))]

theorem terminal_value {left : Bool} (hχ : χ.length=21) (hx : |x| ≤ 1.05)
    (hz : |z| ≤ 1) (hf : profile n p = true)
    (ht : terminalCheck k left χ p = true) :
    (k:ℝ)/100 < if left then cutPos x χ-Outer.trial p x z else Outer.trial p x z-cutPos x χ := by
  obtain ⟨_,hp,_⟩ := cell_clean hf
  match p with
  | [] => simp [terminalCheck] at ht
  | l::p =>
    have hl := (hp l (by simp)).1
    have h₁ (w) (hw : w ∈ p) := (hp w (by simp [hw])).1
    have h₂ := abs_le.mp (bulk_values hx hz h₁ 1)
    unfold Outer.trial
    rw [←total_trial,total,productValue,cut_value]
    rw [show valuesAt z 0=1 by rfl,one_mul]
    cases left
    · have hg := signed_margin ((difference_size (hχ.trans hl.symm)).trans hχ) hx
        (p:=p) (k:=k) ht
      rw [difference_value hχ hl] at hg
      simp only [Bool.false_eq_true,if_false]
      linarith only [hg,h₂.1]
    · have hg := signed_margin ((difference_size (hl.trans hχ.symm)).trans hl) hx
        (p:=p) (k:=k) ht
      rw [difference_value hl hχ] at hg
      simp only [if_true]
      linarith only [hg,h₂.2]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables
end
end ModTerminalValues

section ModTerminalCells
open Real Finset MeasureTheory
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}

variable {g₀ : Family (m+1)} {X T : ℝ}
structure Edges (g₀ : Family (m+1)) (X T : ℝ) : Prop where
  min : cutPos g₀.phase (g₀.cuts 0) = -X
  max : cutPos g₀.phase (g₀.cuts (Fin.last (m+1))) = X
  neg : ∀ z : ℝ, |z| ≤ 1 → g₀.r 0 z ≤ -T
  pos : ∀ z : ℝ, |z| ≤ 1 → T ≤ g₀.r (Fin.last m) z

theorem ok.edges {W : ℤ} {k : ℕ} {χ : List ℤ}
    (hg : g₀.ok n D B) (hx : |g₀.phase| ≤ 1.05)
    (ht : terminalChecks W k χ g₀.cuts g₀.cells)
    (hχ : χ.length=21) (hs : cutPos g₀.phase χ=g₀.shift)
    (hw : Outer.ordinate W=X) (hk : T ≤ (k:ℝ)/100) :
    g₀.Edges X T := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [ht.1,offset_value,←hw]
    simp [Outer.ordinate,neg_div]
  · rw [ht.2.1,offset_value,←hw]
    simp [Outer.ordinate]
  · intro z hz
    have h := terminal_value hχ hx hz (hg 0).facts.cell ht.2.2.1
    simp only [if_true,hs] at h
    unfold r
    linarith only [h,hk]
  · intro z hz
    have h := terminal_value hχ hx hz (hg (Fin.last m)).facts.cell ht.2.2.2
    simp only [Bool.false_eq_true,if_false,hs] at h
    exact hk.trans h.le

theorem arc_edges (hx : |x| ≤ 1.05) : (arcFamily x).Edges 44 38.9 := by
  refine (arc hx).edges hx terminal_arc (by decide +kernel) ?_
    (by norm_num [Outer.ordinate,Outer.scale]) (by norm_num)
  rw [offset12,offset_value]
  norm_num [arcFamily,Outer.ordinate,Outer.scale,pin]
  ring

theorem wide_edges (hx : |x| ≤ 1.05) : (wideFamily x).Edges 49.4 44 := by
  refine (wide hx).edges hx terminal_wide (by decide +kernel) ?_
    (by norm_num [Outer.ordinate,Outer.scale]) (by norm_num)
  rw [offsetWide,offset_value]
  norm_num [wideFamily,Outer.ordinate,Outer.scale]
  ring

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end
end ModTerminalCells
