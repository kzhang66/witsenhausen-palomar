/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EO
public import WitsBenchmark.EK2

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 200000
/-! Endpoint matrix, part 26: the evaluated blocks (generated). -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
variable {m u : Fin 13 → Fin 48 → ℝ} {UL UR : Fin 13 → ℝ}
theorem blk2 (h : Mot m u UL UR) : Blk2 m u UL UR 3 0 1 kb2 wb2.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb2) (l:=0) (r:=1) (b:=3) (n₀:=545) (g:=1090) (K:=kb2) (by norm_num) (by decide) cdok0p cdok1n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 3 = 545 from by decide +kernel]; exact run_b2) (by decide +kernel)
theorem supb2 (h : Mot m u UL UR) : SupB m u UL UR 3 := sup_of (w:=wb2) (l:=0) (r:=1) (by decide +kernel) (by decide +kernel) (blk2 h).2.2
theorem blk6 (h : Mot m u UL UR) : Blk2 m u UL UR 7 2 3 kb6 wb6.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb6) (l:=2) (r:=3) (b:=7) (n₀:=470) (g:=941) (K:=kb6) (by norm_num) (by decide) cdok2p cdok3n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 7 = 471 from by decide +kernel]; exact run_b6) (by decide +kernel)
theorem supb6 (h : Mot m u UL UR) : SupB m u UL UR 7 := sup_of (w:=wb6) (l:=2) (r:=3) (by decide +kernel) (by decide +kernel) (blk6 h).2.2
theorem blk10 (h : Mot m u UL UR) : Blk2 m u UL UR 11 4 5 kb10 wb10.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb10) (l:=4) (r:=5) (b:=11) (n₀:=422) (g:=843) (K:=kb10) (by norm_num) (by decide) cdok4p cdok5n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 11 = 421 from by decide +kernel]; exact run_b10) (by decide +kernel)
theorem supb10 (h : Mot m u UL UR) : SupB m u UL UR 11 := sup_of (w:=wb10) (l:=4) (r:=5) (by decide +kernel) (by decide +kernel) (blk10 h).2.2
theorem blk14 (h : Mot m u UL UR) : Blk2 m u UL UR 15 6 7 kb14 wb14.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb14) (l:=6) (r:=7) (b:=15) (n₀:=410) (g:=821) (K:=kb14) (by norm_num) (by decide) cdok6p cdok7n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 15 = 411 from by decide +kernel]; exact run_b14) (by decide +kernel)
theorem supb14 (h : Mot m u UL UR) : SupB m u UL UR 15 := sup_of (w:=wb14) (l:=6) (r:=7) (by decide +kernel) (by decide +kernel) (blk14 h).2.2
theorem blk18 (h : Mot m u UL UR) : Blk2 m u UL UR 19 8 9 kb18 wb18.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb18) (l:=8) (r:=9) (b:=19) (n₀:=442) (g:=885) (K:=kb18) (by norm_num) (by decide) cdok8p cdok9n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 19 = 443 from by decide +kernel]; exact run_b18) (by decide +kernel)
theorem supb18 (h : Mot m u UL UR) : SupB m u UL UR 19 := sup_of (w:=wb18) (l:=8) (r:=9) (by decide +kernel) (by decide +kernel) (blk18 h).2.2
theorem blk22 (h : Mot m u UL UR) : Blk2 m u UL UR 23 10 11 kb22 wb22.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb22) (l:=10) (r:=11) (b:=23) (n₀:=506) (g:=1011) (K:=kb22) (by norm_num) (by decide) cdok10p cdok11n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 23 = 505 from by decide +kernel]; exact run_b22) (by decide +kernel)
theorem supb22 (h : Mot m u UL UR) : SupB m u UL UR 23 := sup_of (w:=wb22) (l:=10) (r:=11) (by decide +kernel) (by decide +kernel) (blk22 h).2.2
end Wits.Gaussian.V14.Red.EP
