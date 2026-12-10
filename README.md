# The $2^d$-Granular Parseval Theorem and Sub-$\frac{1}{2} d^2$ Block-Sensitivity Bounds

Dual-layer formal verification package (standalone pure-`Init` **Lean 4.36.0** + AST-audited zero-float exact-$\mathbb{Q}$ Python) for:

> **The $2^d$-Granular Parseval Theorem, Sparse $(d+1)$-Node Lagrange–Farkas Duality, and Exact Block-Sensitivity Bounds Below $\frac{1}{2} d^2$ for Degree-$d$ Boolean Functions**

## Headline Results

For every Boolean function $f : \{0,1\}^N \to \{0,1\}$ of multilinear polynomial degree $\deg(f) \le d$, every Fourier coefficient satisfies $2^d \hat{f}(S) \in \mathbb{Z}$. Combining this $2^d$-granularity with Parseval's identity yields the **$2^d$-Granular Parseval Inequality**:
$$\sum_{j=0}^{d} \Psi\!\left(\left|2^d F_j\right|, \binom{n}{j}\right) \le 4^d F_0, \qquad \sum_{j=1}^{d} |F_j| \le 2^d F_0 (1 - F_0) \le 2^{d-2},$$
which is attained with **exact zero margin** by both $\mathrm{NAE}_3$ ($n=3, d=2$) and Kushilevitz's function $h$ ($n=6, d=3$).

Dualizing against the Nisan–Szegedy symmetrization polynomial on $\{0, 1, \dots, n\}$ yields **zero-branching sparse $(d+1)$-node exact rational certificates** establishing:
- **$d = 4$:** $\mathrm{bs}(f) \le 9$ (sharp, 5 nodes $\{0,1,2,8,10\}$, exact margin $+5/128$; replaces 479-leaf branch-and-bound MILP).
- **$d = 5$:** $\mathrm{bs}(f) \le 14$ (6 nodes $\{0,1,2,5,13,15\}$, exact margin $+8737/225280$).
- **$d = 6\text{--}24$:** **19 consecutive new exact upper bounds**, strictly outperforming the Nisan–Szegedy symmetrization LP ($\approx 0.583\,d^2$) at every degree, hitting exact $\frac{1}{2}d^2$ at $d = 18$ ($\mathrm{bs}(f) \le 162$), and **strictly breaking the $\frac{1}{2}d^2$ barrier across six consecutive certified degrees $d = 19..24$** down to $\mathrm{bs}(f) \le 283 = 0.49132\,d^2$ at $d = 24$.

## Verification Layers

### Layer 1: AST-Audited Zero-Float Exact-$\mathbb{Q}$ Python (`verify_zero_float.py`)
```bash
python3 verify_zero_float.py
pytest -v test_verify.py
```
- Self-audits its own AST (`(0, 0, [])`: zero float literals, zero `float()` calls, zero floating-point imports).
- Independently verifies exact zero-margin sharpness of $\mathrm{NAE}_3$ and Kushilevitz $h$, all **21/21** exact-$\mathbb{Q}$ Lagrange–Farkas certificates ($d = 4..24$), exact integer Newton-profile pruning for $(10,4)$, $(15,5)$, and $(14,5)$ ($247 \to 29$ survivors), plus a negative control rejecting corrupted certificates.

### Layer 2: Standalone Pure-`Init` Lean 4.36.0 (`GranularParseval.lean`)
```bash
lean -DwarningAsError=true -o GranularParseval.olean GranularParseval.lean
LEAN_PATH=. lean AuditAxioms.lean
```
- **Zero Mathlib**, **zero `sorryAx`**, **zero `Lean.ofReduceBool`**, **zero `Lean.trustCompiler`** (no `native_decide`).
- **106 theorems** proving from scratch on $\{0, 1\}^n$: Walsh–Fourier orthogonality, Boolean Parseval, $2^d$-Granularity of multilinear degree-$\le d$ polynomials, exact Hamming-layer and Fourier level-sum identities, piecewise-linear integer Cauchy–Schwarz (`list_sum_sq_ge_psi`), the Master Sparse Lagrange–Farkas Duality Theorem (`lagrange_farkas_contradiction`), all **21 kernel-verified degree bounds** (`bs_deg4_le_9` .. `bs_deg24_le_283`), and exact zero-margin sharpness (`nae3_exact_zero_margin`, `kushilevitz_exact_zero_margin`).

## Repository Contents
- `GranularParseval.lean` — Complete pure-`Init` Lean 4.36.0 formalization (106 theorems).
- `AuditAxioms.lean` — Axiom audit confirming zero `sorryAx` / `ofReduceBool` / `trustCompiler`.
- `verify_zero_float.py` — Pure-stdlib AST-audited exact-$\mathbb{Q}$ verifier.
- `test_verify.py` — `pytest` verification suite (5 tests including negative control).
- `c37_exact_q_certs_d4_d24.json` — All 21 exact-$\mathbb{Q}$ sparse $(d+1)$-node certificates ($d = 4..24$).
- `.github/workflows/ci.yml` — Automated CI running Lean 4.36.0 (`-DwarningAsError=true`), axiom audit, and `pytest`.
