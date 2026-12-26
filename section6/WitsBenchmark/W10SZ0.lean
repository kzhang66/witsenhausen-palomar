/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10Asm
public import WitsBenchmark.W10SZ0_0_M
public import WitsBenchmark.W10SZ0_16_M
public import WitsBenchmark.W10SZ0_29_M
public import WitsBenchmark.W10SZ0_43_M
public import WitsBenchmark.W10SZ0_56_M
public import WitsBenchmark.W10SZ0_72_M

@[expose] public section

namespace W21.Z0
open W19 W19.Cube
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable def segs : List Seg := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87]
noncomputable def tots : List Total := [t0.tot pkW PZ0,t1.tot pkW PZ0,t2.tot pkW PZ0,t3.tot pkW PZ0,t4.tot pkW PZ0,t5.tot pkW PZ0,t6.tot pkW PZ0,t7.tot pkW PZ0,t8.tot pkW PZ0,t9.tot pkW PZ0,t10.tot pkW PZ0,t11.tot pkW PZ0,t12.tot pkW PZ0,t13.tot pkW PZ0,t14.tot pkW PZ0,t15.tot pkW PZ0,t16.tot pkW PZ0,t17.tot pkW PZ0,t18.tot pkW PZ0,t19.tot pkW PZ0,t20.tot pkW PZ0,t21.tot pkW PZ0,t22.tot pkW PZ0,t23.tot pkW PZ0,t24.tot pkW PZ0,t25.tot pkW PZ0,t26.tot pkW PZ0,t27.tot pkW PZ0,t28.tot pkW PZ0,t29.tot pkW PZ0,t30.tot pkW PZ0,t31.tot pkW PZ0,t32.tot pkW PZ0,t33.tot pkW PZ0,t34.tot pkW PZ0,t35.tot pkW PZ0,t36.tot pkW PZ0,t37.tot pkW PZ0,t38.tot pkW PZ0,t39.tot pkW PZ0,t40.tot pkW PZ0,t41.tot pkW PZ0,t42.tot pkW PZ0,t43.tot pkW PZ0,t44.tot pkW PZ0,t45.tot pkW PZ0,t46.tot pkW PZ0,t47.tot pkW PZ0,t48.tot pkW PZ0,t49.tot pkW PZ0,t50.tot pkW PZ0,t51.tot pkW PZ0,t52.tot pkW PZ0,t53.tot pkW PZ0,t54.tot pkW PZ0,t55.tot pkW PZ0,t56.tot pkW PZ0,t57.tot pkW PZ0,t58.tot pkW PZ0,t59.tot pkW PZ0,t60.tot pkW PZ0,t61.tot pkW PZ0,t62.tot pkW PZ0,t63.tot pkW PZ0,t64.tot pkW PZ0,t65.tot pkW PZ0,t66.tot pkW PZ0,t67.tot pkW PZ0,t68.tot pkW PZ0,t69.tot pkW PZ0,t70.tot pkW PZ0,t71.tot pkW PZ0,t72.tot pkW PZ0,t73.tot pkW PZ0,t74.tot pkW PZ0,t75.tot pkW PZ0,t76.tot pkW PZ0,t77.tot pkW PZ0,t78.tot pkW PZ0,t79.tot pkW PZ0,t80.tot pkW PZ0,t81.tot pkW PZ0,t82.tot pkW PZ0,t83.tot pkW PZ0,t84.tot pkW PZ0,t85.tot pkW PZ0,t86.tot pkW PZ0,t87.tot pkW PZ0]
/-- All rows of the window, by packed blocks. -/
theorem segs_ok : W21.SegsGood PZ0 segs tots := ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80,h81,h82,h83,h84,h85,h86,h87,trivial⟩
theorem chain : chainOK (-(57*PZ0.H)) segs (57*PZ0.H+1) = true := by decide +kernel
end W21.Z0
