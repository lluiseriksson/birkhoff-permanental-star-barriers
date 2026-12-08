# Birkhoff Permanental-Star Barriers & $n \ge 4$ Bethe Stability Hierarchy

Machine-checked Lean 4.36.0 (`Init`-only, `-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`) and AST-pure exact-$\mathbb{Q}$ (`fractions.Fraction`) framework uniting **Permanental Stars** (`PALOMAR-2026-12-08-000032`) with **Centennial Quantitative van der Waerden Stability** (`ARR-2026-2P6RNK4XVV815S4M`).

## Headline Results
1. **Universal Barycenter Non-Starness ($n \ge 3$):** Every $(n-1)\times(n-1)$ subpermanent of $I_n + P_n$ equals $1$, forcing $\nabla \per(C_2^{(n)}) = 2^{-(n-1)}\mathbf{1}\mathbf{1}^T$, $f_n'(1) = 0 < 2^{-(n-1)} - d_n = \ell_n'(1)$, and $J_n \notin \mathrm{starSet}(n)$ for all $n \ge 3$ (with exact $n=3$ excess $\frac{1}{36}t(1-t)(2t-1)$).
2. **Exact Cubic Star-Cone Criterion & $\Omega_3$ Rigidity:** Exact barycentric cubic factorization `(1-t)u + t v` (`cubic_secant_barycentric_cleared`) and closed-form cycle-edge barrier $\per(B) \ge \frac{1}{4} + \max_{P \neq Q \text{ same parity}} \frac{(b_P - b_Q)^2}{4(3 + 2 b_R)}$ (`cycle_edge_lower_bound`), refuting $\per(B) < 1/4$, $D_3$, the $|Z|=3$ face, and showing numerically an empty dual-positive interior quadrant.
3. **Analytical $n \ge 4$ Bethe Linear-Quadratic Bifurcation:** Variational 2-level reduction ($G''' > 0$), exact boundary slope switch at $n=3$ ($2/3 < \ln 2$) vs $n=4$ ($13/32 > \ln(3/2)$), and universal Taylor numerator proof `2 - (n - 1) < 0` proving $\alpha_n^* < c_n^{\mathrm{loc}}$ for every $n \ge 4$ (`alpha_star_lt_cloc_all_ge4`).
4. **Universal KKT Criticality & $n=4$ Support-Edge SOS:** Proves `kkt_support_slack_nonneg` for $C_2^{(n)}$ across all $n \ge 3$ and the exact quartic SOS identity $3 F_4((1-a)I_4 + a P_4) = (2a-1)^2(4(2a-1)^2 + 22) \ge 0$ (`f4_support_edge_nonneg`).

## Verification Commands
```bash
/srv/venv/science/bin/python python/verify_birkhoff_stars.py
lake build
lake env lean lean/AuditAxioms.lean
/srv/venv/science/bin/pytest -q tests/test_adversarial.py
/srv/venv/science/bin/python python/generate_figures.py
cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
```
