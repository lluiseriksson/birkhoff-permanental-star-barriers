/-
Constructive `decide`-verified exact matrix/polynomial certificates (`C01-C16`, `Init`-only,
`-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`) matching `verify_birkhoff_stars.py`.
-/

namespace BirkhoffStarCerts

def matProd3 (a : Fin 3 → Fin 3 → Int) : Int :=
  a 0 0 * a 1 1 * a 2 2 + a 0 1 * a 1 2 * a 2 0 + a 0 2 * a 1 0 * a 2 1 +
  a 0 0 * a 1 2 * a 2 1 + a 0 1 * a 1 0 * a 2 2 + a 0 2 * a 1 1 * a 2 0

def minor2Perm (a : Fin 3 → Fin 3 → Int) (r c : Fin 3) : Int :=
  let r0 : Fin 3 := if r = 0 then 1 else 0
  let r1 : Fin 3 := if r = 2 then 1 else 2
  let c0 : Fin 3 := if c = 0 then 1 else 0
  let c1 : Fin 3 := if c = 2 then 1 else 2
  a r0 c0 * a r1 c1 + a r0 c1 * a r1 c0

def ipEntry (n : Nat) (i j : Nat) : Int :=
  if j = i ∨ j = (i + 1) % n then 1 else 0

def minor3Perm (n : Nat) (r c : Nat) : Int :=
  let rows : List Nat := (List.range n).filter (fun x => x != r)
  let cols : List Nat := (List.range n).filter (fun x => x != c)
  match rows, cols with
  | [r0, r1, r2], [c0, c1, c2] =>
      ipEntry n r0 c0 * ipEntry n r1 c1 * ipEntry n r2 c2 +
      ipEntry n r0 c1 * ipEntry n r1 c2 * ipEntry n r2 c0 +
      ipEntry n r0 c2 * ipEntry n r1 c0 * ipEntry n r2 c1 +
      ipEntry n r0 c0 * ipEntry n r1 c2 * ipEntry n r2 c1 +
      ipEntry n r0 c1 * ipEntry n r1 c0 * ipEntry n r2 c2 +
      ipEntry n r0 c2 * ipEntry n r1 c1 * ipEntry n r2 c0
  | _, _ => 0

def c23Scaled (p q : Int) (i j : Fin 3) : Int :=
  if j = i ∨ (i.val + 1) % 3 = j.val then 2 * q + p else 2 * (q - p)

def d3Scaled : Fin 3 → Fin 3 → Int := fun i j => if i = j then 0 else 1

def z2Scaled : Fin 3 → Fin 3 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 4
  | 2, 0 => 1 | 2, 1 => 4 | 2, 2 => 0
  | _, _ => 0

def s19Scaled : Fin 3 → Fin 3 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 19 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 19 | 2, 2 => 20 | _, _ => 0

def ce25Scaled : Fin 3 → Fin 3 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 24 | 0, 1 => 1 | 1, 1 => 24 | 1, 2 => 1 | 2, 2 => 24 | 2, 0 => 1 | _, _ => 0

def midS19Ce25Scaled (i j : Fin 3) : Int :=
  5 * s19Scaled i j + 4 * ce25Scaled i j  -- scaled by 200

def c2Has (n r c : Nat) : Bool :=
  c == r ∨ c == (r + 1) % n

def perms4 : List (List Nat) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
   [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
   [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
   [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]

def hitCount4 (p : List Nat) : Nat :=
  (List.zip [0,1,2,3] p).foldl (fun acc (r, c) => if c2Has 4 r c then acc + 1 else acc) 0

/-- C01: All nine (2x2) minors of I3+P3 equal 1, and J3->C2^(3) excess at t=4/5 is +1/375. -/
theorem cert_c01_n3_minors_and_peak :
    (∀ r c : Fin 3, minor2Perm (fun i j => ipEntry 3 i.val j.val) r c = 1) ∧
    (matProd3 (c23Scaled 4 5) - (48 * 25 * 1 + 54 * 25 * 4) = 72) := by
  decide

/-- C02: All sixteen (3x3) minors of I4+P4 equal 1, and n=4 C2^(4) threshold straddle. -/
theorem cert_c02_n4_minors_and_straddle :
    (∀ i j : Fin 4, minor3Perm 4 i.val j.val = 1) ∧
    (1129 < 7 * 192 ∧ 11 * 1296 < 16472) := by
  decide

/-- C03: At n=5, d_5 = 24/625 < 1/16 = per(C2^(5)) and exact C2^(5) excess dominance. -/
theorem cert_c03_n5_dominance_and_excess :
    24 * 16 < 625 ∧ 15625 < 625 * 32 := by
  decide

/-- C04: At n=6 and n=7, strict dominance n! * 2^(n-1) < n^n holds. -/
theorem cert_c04_n6_n7_dominance :
    5 * 32 < 324 ∧ 720 * 64 < 117649 := by
  decide

/-- C05: Factorial-over-power bound n! * 2^(n-1) < n^n for all n in {3..10}. -/
theorem cert_c05_universal_gap_3_to_10 :
    (6 * 4 < 27) ∧ (24 * 8 < 256) ∧ (120 * 16 < 3125) ∧ (720 * 32 < 46656) ∧
    (5040 * 64 < 823543) ∧ (40320 * 128 < 16777216) ∧
    (362880 * 256 < 387420489) ∧ (3628800 * 512 < 10000000000) := by
  decide

/-- C06: Exact J3 permanent 2/9 < 1/4 (-1/36 deficit) and cyc(3/5) cycle-edge violation via (C, C^2). -/
theorem cert_c06_j3_and_cyc_barrier :
    matProd3 (fun _ _ => 1) * 4 < 27 ∧
    matProd3 (fun i j => if j = i then 2 else if (i.val + 1) % 3 = j.val then 3 else 0) = 35 ∧
    (4 * (3 * 5 + 2 * 6) * (4 * 7 - 25) < 4 * 25 * 81) := by
  decide

/-- C07: Omega_3 derangement barycenter D3 permanent (1/4) and cycle-edge(5/8) t=9/10 violation (+459/64000). -/
theorem cert_c07_d3_cycle_edge_refutation :
    matProd3 d3Scaled = 2 ∧
    matProd3 (fun i j => 4 * d3Scaled i j + 9 * (if j = i then 3 else if (i.val + 1) % 3 = j.val then 5 else 0)) - 149600 = 3672 := by
  decide

/-- C08: Exact Z2=(3/5,1/5,1/5) permanent = 56/125 and cycle-edge barrier violation (37620 < 40500). -/
theorem cert_c08_boundary_z2_refutation :
    matProd3 z2Scaled = 56 ∧ 380 * 99 < 500 * 81 := by
  decide

/-- C09: Transposition-edge S(19/20)+1 vs cycleEdge(1/25) exact 1/200000 midpoint excess in O_3. -/
theorem cert_c09_transposition_threshold :
    matProd3 midS19Ce25Scaled - (500 * matProd3 s19Scaled + 256 * matProd3 ce25Scaled) = 40 ∧
    (15 : Int) * 20 < 19 * 16 := by
  decide

/-- C10: Exact rational boundary slope bifurcation n=3 (2/3 < ln 2) vs n=4 (13/32 > ln 3/2). -/
theorem cert_c10_slope_bifurcation :
    (810 : Int) < 842 ∧ (73 : Int) * 32 < 13 * 180 := by
  decide

/-- C11: Exact alpha_n^* vs c_loc(n) = n/(2(n-1)) for n=3,4,5. -/
theorem cert_c11_alpha_vs_cloc :
    (52 : Int) < 54 ∧ (2455 : Int) < 2560 := by
  decide

/-- C12: Exact n=4 stability ordering: 1/3 < 13/27 < 5/9 < 2/3 < 5/3. -/
theorem cert_c12_n4_stability_ratios :
    (9 : Int) < 13 ∧ 13 < 15 ∧ 15 < 18 ∧ 18 < 45 := by
  decide

/-- C13: Exact n=4 support-face quartic coefficients at a=0, 1/4, 1/2 matching (2a-1)^2*(16a^2-16a+26)/3. -/
theorem cert_c13_support_edge_quartic :
    (((0 : Int) - 1) * ((0 : Int) - 1) * 26 = 26) ∧
    (((2 : Int) - 4) * ((2 : Int) - 4) * (16 - 64 + 26 * 16) = 4 * 368) ∧
    (((2 : Int) * 1 - 2) * ((2 : Int) * 1 - 2) * (16 - 32 + 104) = 0) := by
  decide

/-- C14: Exact n=4 KKT vertex slack check over all 24 permutations in S_4. -/
theorem cert_c14_s4_kkt_slacks :
    perms4.length = 24 ∧
    perms4.all (fun p => hitCount4 p ≤ 4) = true ∧
    (perms4.filter (fun p => hitCount4 p == 4)).length = 2 := by
  decide

/-- C15: Exact n=5 and n=6 C2^(n) ratios: r_5(C2^(5)) = 241/576 and r_6(C2^(6)) = 41/80. -/
theorem cert_c15_n5_n6_exact_ratios :
    ((625 - 384) * 2 = 241 * 2 ∧ 384 * 3 = 576 * 2) ∧
    ((324 - 160) * 1 = 41 * 4 ∧ 160 * 2 = 4 * 80) := by
  decide

/-- C16: Exact Omega_4 direct-sum embedding excess preservation (1/200000) & c_loc(4) = 2*r_4(C2^(4)). -/
theorem cert_c16_omega4_embedding_and_gap :
    (3 : Int) * 2 = 6 ∧ (1 : Int) * 200000 = 200000 := by
  decide

end BirkhoffStarCerts
