# Crofton Tensor Geometry: Hyperbolic Phase Shifts, Cut-Capacity Cones, and Modulo-$p^q$ Slice-Rank Rigidity in Lean 4

[![Verify Lean 4 Proofs & Audits](https://github.com/smithian/atg/actions/workflows/verify.yml/badge.svg)](https://github.com/smithian/atg/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25312794.svg)](https://doi.org/10.5281/zenodo.25312794)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.37.0-blue)](https://github.com/leanprover/lean4)
[![Sorry-Free](https://img.shields.io/badge/proof%20sorrys-0%20across%2018%20modules-brightgreen)](#verification--zero-trust-audit)

A standalone, zero-`sorry`, `leanchecker`-verified **Lean 4 / Mathlib** library formalizing multi-terminal tensor routing capacity, hyperbolic vs. Euclidean Crofton wire-length thresholds, polyhedral graph cut-capacity cones, and unconditional prime-power ($\bmod\, p^q$) slice-rank and two-error stability bounds.

---

## AI Provenance & Authorship Statement

In the interest of full methodological transparency:

* **Human Direction & Workflow (`Ian W. Smith`):** Originated the structural hypothesis linking placed-tensor Crofton bounds to negatively curved ($\mathbb{H}^2$) routing, graph cut cones, and $p$-adic / modular valuation stability; designed the **"Lean-first CI/CD for mathematics"** verification architecture (strict anti-vacuity inhabitant checks, cheat-token scanning, independent `.olean` kernel replay, and dual RFC 3161 timestamping); and directed the mathematical scope and framing via iterative collaborative prompting.
* **AI Collaborative Execution:** The overwhelming majority of the Lean 4 proof engineering, algebraic manipulations, Python numerical cross-checks, and technical prose drafting were executed collaboratively by **Google Gemini (Carbon)** and a local **`agy` agentic harness running Neon**.
* **Why You Do Not Need to Trust the AI (The de Bruijn Criterion):** No theorem in this repository relies on trusting an LLM. Every proof is checked from scratch by the **Lean 4 kernel** and independently replayed by **`leanchecker`** against standard Mathlib foundations, with **0 `sorry`s**, **0 custom axioms**, and **0 metaprogramming bypasses** across all 18 `ATG/` modules and `Solution.lean` (`6,355` cold build jobs; `186` `#print axioms`-audited theorems in `ATG/`, `189` total `#print axioms` checks across `ATG` and `Solution`, plus `lake comparator` verification against [`Challenge.lean`](Challenge.lean)). An external reviewer only needs to audit the human-readable theorem *statements* in [`Challenge.lean`](Challenge.lean) and run `./scripts/audit_axioms.sh`.

> **Scope & Epistemic Neutrality:** While originally motivated by auditing the unformalized placed-tensor geometric setup in OpenAI's December 2026 *Arithmetic tensor geometry* preprints, this repository has **zero code or deductive dependency** on `openai/math` and neither endorses nor verifies any downstream number-theoretic claims (`abc`, ERH, Beal, Schanuel). All 186 audited library theorems and 4 `Challenge`/`Solution` bridge theorems stand independently on classical mathematics (Santaló, Strassen, Chevalley, Smith, Tao, Cayley, Buneman, Bao et al.) and Lean 4's foundational axioms. Network-routing and AdS/CFT holographic cut-cone interpretations serve solely as external motivation; Lean formalizes the exact mathematical statements over `UpperHalfPlane`, `PlacedTensor`, `SharedIndexDiagram`, and integer matrices.

---

## Plain-English Overview: Multi-Terminal Routing Capacity & Arithmetic Noise

Every result in this library can be understood through a single engineering model: **routing synchronized signals across a $k$-terminal network under geometric wiring costs and finite-precision arithmetic noise**.

### 1. Shared Broadcast Bus vs. Overlapping Sub-Link Decoys
Suppose $k$ terminals need to share a synchronized $d$-state signal—an ideal **$k$-way shared bus** ($D_{\mathrm{Fin}\,k}(d)$) where all $k$ terminals read the same state $j \in \{0, \dots, d-1\}$ simultaneously. Now compare that shared bus against a **decoy network** built purely out of overlapping $(k-1)$-way sub-links: the order-$k$ **Coppersmith–Winograd (CW) tensor** ($U_{k,d}$).

If you test the network using standard matrix rank—splitting the $k$ terminals into *any* two groups $A \mid A^c$ and measuring the 2-way bandwidth crossing the partition—the decoy completely fools the test. Across every single $1 \mid (k-1)$ and $2 \mid 2$ cut, the decoy matches or *exceeds* the 2-way cut rank of the true $k$-way bus.

### 2. Geometric Routing Overhead: Flat Plane ($\mathbb{R}^2$) vs. Hyperbolic / Tree Topologies ($\mathbb{H}^2$)
Placing the terminals in a metric space equipped with a **Crofton cut measure** (a measure over separating walls calibrated so **half** the measure of walls separating two terminals equals their distance) exposes the difference between a $k$-way bus and $(k-1)$-way sub-links via convex-hull half-perimeter $\Delta(I)\log_2 d$ under a compatible spectral potential (`CroftonSpectralSystem`). However, **the curvature of the routing space dramatically changes the signal alphabet size $d^*$ at which this Crofton upper bound certifies separation**:

* **Flat Euclidean Plane ($\mathbb{R}^2$):** On a regular convex $k$-gon in flat 2D space, $(k-1)$-terminal sub-hulls hug almost the entire perimeter of the full $k$-gon ($\Delta_k / \Delta_{k-1} - 1 = \Theta(k^{-3})$). Because flat planar crossings crowd the interior, the stated CW Crofton upper bound first falls below the GHZ benchmark only at a super-exponential threshold: **$d^*_{\mathbb{E}}(4) = 12{,}911$** for 4 terminals, **$d^*_{\mathbb{E}}(5) = 1{,}411{,}354{,}586$** for 5 terminals, and $\exp(\Omega(k^3 \ln k))$ asymptotically (below these crossover values the flat CW upper bound sits above GHZ, leaving the actual flat CW `softRank` undetermined).
* **Negatively Curved Hyperbolic Space ($\mathbb{H}^2$):** Routing through hyperbolic space (the continuous analogue of a hierarchical tree interconnect) lets interior geodesic shortcuts dive inward away from boundary crowding ($\Delta_k / \Delta_{k-1} \to \frac{k}{k-1}$). On explicit finite hyperbolic polygons, the unconditional Crofton inequality reverses cleanly (certifying `softRank` separation whenever a compatible `CroftonSpectralSystem` exists): at **$d = 356$** for $k = 4$ (certified at $d = 360$), **$d = 4{,}827$** for $k = 5$ (a $>282{,}000\times$ upper-bound crossover reduction, certified at $d = 5{,}000$), and **$d = k^{k+1}$ for every $k \ge 4$**—converging in the ideal boundary limit to the sharp geometric `iff` cutoff:
  $$d^*(k) = k^k - k + 1 \qquad (25,\; 253,\; 3{,}121,\; 46{,}651,\; 823{,}537,\; \dots \text{ for all } k \ge 3).$$

### 3. Unconditional Algebraic Rigidity Under Modular Wraparound ($\bmod\, p^q$) & Rounding Drift ($L$)
Single-copy Crofton `softRank` bounds quantify conditionally over compatible Strassen spectral potentials (`CroftonSpectralSystem`). To ensure our core bounds do not depend on unformalized spectral witnesses, we prove **unconditional algebraic counterparts** directly from valuation theory and integer linear algebra:

* **Universal Characteristic-$0 \to \mathbb{F}_p$ Slice-Rank Reduction & Multi-Copy $k^k - k + 1$ Bound:** Using Chevalley's valuation extension theorem on valuation subrings of $\mathbb{C}$, we prove $\operatorname{sliceRank}_K(T) \ge \operatorname{sliceRank}_{\mathbb{F}_p}(T \bmod p)$ for arbitrary order-$k$ integer arrays, all primes $p$, and any $\operatorname{char}(K) = 0$ field (`ChevalleySliceRank.lean`). On $k t$-fold tensor powers, this proves **unconditionally** over $\mathbb{C}$ that $U_{k,d}^{\otimes k t}$ cannot linearly simulate $D_{\mathrm{Fin}\,k}(d)^{\otimes k t} + p^q G_{\mathrm{int}}$ for any $d \ge k^k - k + 1$ and every $t \ge 1$, regardless of how large the Euclidean norm $\Vert{}G_{\mathrm{int}}\Vert{}_F$ of the prime-power modular wraparound is (`AsymptoticSliceRank.lean`). Here $k^k - k + 1$ acts as a **uniform sufficient dimension** across all positive multiples $k t$ (whereas for fixed $k = 3, m = 3$ copies, `AsymptoticSliceRank.lean` also proves algebraic non-restriction down to $d \ge 7 < 25$).
* **Simultaneous Modular Overflow + Continuous Rounding Noise ("Two-Error" Stability):** Combining PID Smith Normal Form unimodular row elimination over $\mathbb{Z}$ with Hermitian $B^\dagger B$ eigenvalue AM-GM bounds yields unconditional lower bounds when *both* unbounded prime-power wraparound ($p^q G_{\mathrm{int}} \neq 0$, $q \ge 1$, prime $p$) and small continuous floating-point drift ($L \neq 0$, $\Vert{}L\Vert{}_F < 1$) act simultaneously on fixed-point quantized $p^{-b}\mathbb{Z}$ tensors (`TwoErrorMatrix.lean`, `TwoErrorDiagram.lean`, `Mod2CutRigidity.lean`). For any diagram $Y = p^{-b}Z_{\mathrm{int}} + p^q G_{\mathrm{int}} + L$ with leakage ratio $\beta = b/(b+q)$ and stability margin $0 < \eta \le 1$ satisfying $\beta + \frac{\log_2(1 + \Vert{}L\Vert{}_F)}{(b+q)\log_2 p} \le 1 - \eta$, we bound every cut rank and global hyperbolic Crofton cut energy from below; an explicit `Fin 2` witness shows that removing fixed-point quantization (allowing unrestricted complex $Z$) permits rank collapse from $2$ to $1$ with arbitrarily small drift.

### 4. Graph Cut-Capacity Cones, Internal $\mathrm{GL}(d)$ Gauge Freedom, & Inverse Tree Tomography
* **Polyhedral Cut-Capacity Cones (`HolographicEntropyCone.lean`):** Every hypergraph wire network with edge arity $\le 3$ satisfies all **8 facet symmetry orbits (all 372 facets)** of the 5-terminal pairwise graph cut cone $\mathcal{C}_5$, plus the **infinite family of all odd $(2m+1)$-terminal cyclic cut inequalities** ($m \ge 1$). A 4-way shared bus ($k = 4$) strictly violates Orbits 2–8 and every odd cyclic facet—pinpointing $k = 4$ as the exact structural boundary where both pairwise graph cut cones fail and hyperbolic curvature phase shifts turn on.
* **Internal Bond Gauge & Inverse Tree Reconstruction (`TreeGaugeRigidity.lean`):** Inserting invertible $\mathrm{GL}(d)$ transformations on contracted internal virtual links leaves the boundary tensor and all cut/slice/spectral capacities invariant. Conversely, on laminar edge-weighted trees (where `croftonWidth` equals exact Steiner subtree length and satisfies Buneman's 4-point condition), boundary terminal-to-terminal `croftonDist` measurements uniquely reconstruct all internal link weights in closed form. *(In quantum information and AdS/CFT models, $\mathcal{C}_5$ corresponds to the 5-region Holographic Entropy Cone and internal/tree results correspond to virtual-bond gauge invariance and discrete bulk metric reconstruction.)*

---

## Verification & Zero-Trust Audit

| Metric | Verified `v1.0.5` Status |
| :--- | :--- |
| **Lean Toolchain** | `leanprover/lean4:v4.37.0` + pinned Mathlib4 (`module` system enabled) |
| **Verified Lean Modules** | **18 / 18** under `ATG/` plus `Challenge.lean` & `Solution.lean` (`ATG.lean` imports every module in `ATG/`) |
| **Cold Build Jobs** | **`6,355` jobs** (`ATG` + `Solution`), **0 errors**, **0 warnings** |
| **Proof `sorry` Count** | **`0`** proof `sorry`s across all 18 `ATG/` modules, `ATG.lean`, and `Solution.lean` |
| **Cheat / Bypass Tokens** | **`0`** (`axiom`, `opaque`, `admit`, `native_decide`, `skipKernelTC`, `implemented_by`, `extern`) |
| **External Kernel & Comparator** | **`lake env leanchecker ATG`**, **`lake env leanchecker Solution`**, & **`lake comparator`** PASS |
| **Axiom Footprint (`189` checks)** | Strictly subsets of Lean's standard `[propext, Classical.choice, Quot.sound]` (`186` in `ATG/`, `3` in `Solution.lean`) |

> **Transparent Handling of Open Multi-Crossing Conjectures:** OpenAI's multi-crossing `spectralSup` box-tiling statement in $\mathbb{R}^D$ ($D \ge 2$) requires cross-embedding spatial gluing hypotheses deliberately omitted from `CroftonSpectralSystem`. Rather than hiding a `sorry` or adding an unverified axiom, `ATG/Tier3/BoxBoundaryContraction.lean` records both open `spectralSup` statements transparently as explicit `: Prop` definitions (`Theorem81SeparatedTwoErrorConjecture : Prop` and `Mod2TriangleSpectralConjecture : Prop`, Mathlib `RiemannHypothesis` style)—excluded from all proved theorem counts and absent from [`Challenge.lean`](Challenge.lean)—while we prove the 2-site `spectralSup` matrix bound (`TwoErrorMatrix.lean`), concrete $N \times N$ planar grid boundary-contraction witness (`LatticeBox2D.lean`), and arbitrary-$\mathbb{R}^D$ / $\mathbb{H}^2$ `croftonCutEnergy` theorems (`TwoErrorDiagram.lean`) unconditionally with `0 sorry`s. See **Section 3 of [`docs/paper.md`](docs/paper.md)** for 5 concrete open problems extending this work.

### Run the Full Cold Audit Locally (One Command)

```bash
git clone https://github.com/smithian/atg.git
cd atg
./scripts/audit_axioms.sh
lake comparator --inadvisably-no-sandbox --config comparator.json --json
python3 scripts/atg_verify_predictions.py
```

`./scripts/audit_axioms.sh` wipes `.lake/build`, scans all `.lean` files for banned tokens and proof `sorry`s, runs a cold `lake build ATG Solution`, replays both compiled environments with `leanchecker`, and verifies `#print axioms` across all 189 audited theorem checks (`186` in `ATG/` plus `3` in `Solution.lean`).

---

## Repository Architecture (18 Modules)

* **`ATG/Geometry/` — Calibrated Crofton Integral Geometry & Tree Rigidity**
  * `EuclideanCrofton.lean` — 1D Lebesgue wall space (`instCalibratedEuclideanCrofton1`) & concrete 2D Cauchy–Crofton `(θ, p)` space on $\mathbb{R}^2$, plus triangle/rectangle widths.
  * `EuclideanCroftonD.lean` — All-dimension ($D \in \mathbb{N}$) Gaussian kinematic hyperplane Crofton calibration on $\mathbb{R}^D$ & box perimeter bounds.
  * `HyperbolicCrofton.lean` — Geodesic semicircle measure $2(v-u)^{-2}du\,dv$ on `UpperHalfPlane` ($\mathbb{H}^2$), exact Riemannian distance calibration `croftonDist = dist`, and full $\mathrm{SL}_2(\mathbb{R})$ Möbius invariance.
  * `HyperbolicQuad.lean` — Universal 4-point convex quad law, `littleCW4` cut-rank bounds, and explicit rational witness `hypRegularSquare 600` in $\mathbb{H}^2$, collapsing the CW-vs.-GHZ upper-bound crossover from $12{,}911$ ($\mathbb{R}^2$) to $356$ (certified `softRank` separation at $d=360$ given `CroftonSpectralSystem`, ideal geometric limit $253$).
  * `HyperbolicPolygon.lean` — Cayley disk-to-$\mathbb{H}^2$ regular $k$-gons, $>282{,}000\times$ $k=5$ upper-bound crossover collapse ($1.41\times 10^9 \to 4{,}827 \to 3{,}121$), all-$k \ge 4$ finite-$\mathbb{H}^2$ Crofton inequality at $d = k^{k+1}$ where the flat $\mathbb{R}^2$ CW upper bound still exceeds GHZ (leaving actual flat `softRank` undetermined), and the sharp ideal geometric `iff` cutoff `idealCWThreshold k := k^k - k + 1` for all $k \ge 3$.
  * `TreeGaugeRigidity.lean` — Internal $\mathrm{GL}(d)$ virtual-bond contraction invariance, laminar `TreeSplitSystem` Crofton spaces (`croftonWidth` = Steiner subtree weight), Buneman's 4-point hyperbolic tree inequality, and closed-form quartet inverse reconstruction of internal link weights.
* **`ATG/Tier1/` — Integer Matrix Valuations**
  * `SmithBruhatTits.lean` — Local prime-power Smith invariant-factor scores $L_p(M)$ and the global integer matrix product inequality across active primes.
* **`ATG/Tier2/` — Placed Tensors & Spectral Systems**
  * `CroftonPlacedTensors.lean` — Abstract `CroftonSpace` & `croftonWidth` ($\Delta(I)$), `PlacedTensor`, `littleCW` ($d=25$), sitewise restrictions, Kronecker flattenings, $\Delta(S) > 0$-guarded `CroftonSpectralSystem` (preventing single-site restriction vacuity), unconditional non-negativity, the constructive 2-site matrix-rank inhabitant `twoPointSpectralSystem`, and `no_cutRank_only_croftonSpectralSystem_fin3`.
* **`ATG/Tier3/` — Complexity Separations, Cut Cones, & Two-Error Arithmetic Rigidity**
  * `Mod2CutRigidity.lean` — Unconditional $\bmod\, 2$ / prime-$p$ bipartite cut-rank rigidity, Cayley's $2\times 2\times 2$ hyperdeterminant $\mathrm{GL}_2^{\times 3}$ invariance, and simultaneous two-error ($3b < q$) 3-qubit stability.
  * `CroftonCutEnergy.lean` — Unconditional `croftonCutEnergy` rigidity on $\mathbb{R}^2/\mathbb{H}^2$, intersected submodularity, anchor SSA/co-MMI, and exact tensor-product/direct-sum cut-energy algebra.
  * `Mod2SliceRank.lean` — Characteristic-$0$ modulo-$2$ slice-rank rigidity via valuation subrings (`mod2_rational_sliceRank_ge`, `mod2_complex_sliceRank_ge`).
  * `ChevalleySliceRank.lean` — Tao's `KSliceRank`, Krull/Chevalley valuation-echelon subspace reduction (`chevalley_sliceRank_reduction` for all $k \ge 2$, all primes $p$, any $\operatorname{char}(K)=0$ field), and `mod_prime_cw4_not_restrict_ghz4`.
  * `AsymptoticSliceRank.lean` — Recursive tensor powers `tprodPow`, pigeonhole CW power upper bounds, and unconditional complex $\bmod\, p^q$ non-restriction theorems discharging `CroftonSpectralSystem` for all $k \ge 3$ at the uniform sufficient dimension $d \ge k^k - k + 1$ ($25, 253, 3{,}121, \dots$), alongside $d \ge 7$ at $k=3, m=3$ and MPS rings.
  * `TwoErrorMatrix.lean` — PID Smith-Normal-Form row elimination + Hermitian $B^\dagger B$ AM-GM two-error matrix rank lower bounds, `twoPoint_two_error_spectralSup_bound`, and the unquantized rank collapse counterexample (`rank = 1` over $\mathrm{Fin}\ 2$ when fixed-point quantization is removed).
  * `TwoErrorDiagram.lean` — Unconditional simultaneous two-error `croftonCutEnergy` lower bounds for arbitrary multi-hyperedge wire diagrams on $\mathbb{R}^D$ and $\mathbb{H}^2$, plus `mod2_triangle_croftonCutEnergy_rigidity`.
  * `LatticeBox2D.lean` — Concrete 2D $N \times N$ grid tile networks, interior wire contraction (`d^N` cut / $N\log_2 d$ flux vs. $O(N)$ boundary perimeter), and `nonempty_planarBoxBoundaryContraction`.
  * `HolographicEntropyCone.lean` — Subadditivity, MMI, all 8 facet symmetry orbits ($372$ facets) of the 5-terminal cut cone $\mathcal{C}_5$, the infinite all-odd $(2m+1)$ cyclic facet family for arity-$\le 3$ hypergraphs, and sharp arity-$4$ violation witnesses.
  * `BoxBoundaryContraction.lean` — `BoxBoundaryContraction` abstraction and explicit `Prop` specifications (`Theorem81SeparatedTwoErrorConjecture`, `Mod2TriangleSpectralConjecture`) with conditional reduction bridges.

---

## Archival Provenance & Cryptographic Timestamps

* **Zenodo Archive (DOI):** [`10.5281/zenodo.25312794`](https://doi.org/10.5281/zenodo.25312794)
* **Software Heritage:** Archival snapshots queued under `https://github.com/smithian/atg` (save request IDs `2771091`, `2773489`, `2776748`).
* **Offline RFC 3161 Verification (DigiCert & FreeTSA):**
  ```bash
  shasum -a 256 -c timestamps/MANIFEST.sha256
  openssl ts -verify \
    -data timestamps/MANIFEST.sha256 \
    -in timestamps/MANIFEST.freetsa.tsr \
    -CAfile timestamps/freetsa_cacert.pem \
    -untrusted timestamps/freetsa_tsa.crt
  ```

---

## Classical Foundations, Prior Work, & Acknowledgements

This formalization builds on classical literature across integral geometry, algebraic complexity, commutative algebra, and network cut theory, alongside the Lean 4 and Mathlib4 ecosystems:

* **Integral & Hyperbolic Geometry:** L. A. Santaló, *Integral Geometry and Geometric Probability* (1976).
* **Tensor Complexity, Slice Rank, & CW Tensors:** D. Coppersmith & S. Winograd, *J. Symbolic Comput.* 9(3):251–280 (1990); V. Strassen, *J. Reine Angew. Math.* 384:102–152 (1988); T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound* (2016); M. Christandl, P. Vrana, & J. Zuiddam, *J. Amer. Math. Soc.* 36:31–79 (2023).
* **Commutative Algebra, Invariants, & Valuations:** H. J. S. Smith, *Philos. Trans. R. Soc. London* 151:293–326 (1861); C. Chevalley, *Introduction to the Theory of Algebraic Functions of One Variable*, Amer. Math. Soc. Math. Surveys 6 (1951); A. Cayley, *Cambridge Math. J.* 4:193–209 (1845); F. Bruhat & J. Tits, *Publ. Math. IHÉS* 41:5–251 (1972).
* **Tree Metrics & Polyhedral Cut / Holographic Cones:** P. Buneman, *A note on the metric properties of trees*, *J. Combin. Theory Ser. B* 17(1):48–50 (1974); N. Bao, S. Nezami, H. Ooguri, B. Stoica, J. Sully, & M. Walter, *The holographic entropy cone*, *JHEP* 2015(9):130 (2015); S. Hernández Cuenca, *Holographic entropy cone for five regions*, *Phys. Rev. D* 100(2):026004 (2019); C. Akers & P. Rath, *JHEP* 04:208 (2020).
* **Motivating Preprint Context:** OpenAI (`openai/math`), *Arithmetic tensor geometry* and companion preprints (December 9–14, 2026) — credited for introducing the placed-tensor Crofton half-perimeter setup and two-error decomposition specification audited and extended here.
* **Tooling & AI Collaboration:** Built on **Lean 4** (Leonardo de Moura, Sebastian Ullrich, et al.), **Mathlib4** (the Mathlib Community), **`leanchecker`**, **Google Gemini (Carbon)**, and **`agy` with Neon**.

## License

Released under the [Apache 2.0 License](LICENSE). See [`CITATION.cff`](CITATION.cff) for citation metadata.
