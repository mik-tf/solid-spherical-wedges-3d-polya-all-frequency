# All-Frequency Dirichlet and Neumann Pólya Conjecture for All Three-Dimensional Solid Spherical Wedges

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25774934.svg)](https://doi.org/10.5281/zenodo.25774934)

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

*Version 1.0.1, 2026-12-30. DOI: [10.5281/zenodo.25774934](https://doi.org/10.5281/zenodo.25774934). Preprint. CC BY 4.0.*

Purely analytical proof of both the Dirichlet and strict Neumann Pólya eigenvalue-counting inequalities across all opening angles $\alpha \in (0, 2\pi]$ and all spectral thresholds $\Lambda > 0$ on three-dimensional solid spherical wedges $W_{3,\alpha} = \{(r, \theta, \phi) \in B^3 : 0 < r < 1,\, 0 < \theta < \pi,\, 0 < \phi < \alpha\}$.

## Main results

- **All-frequency Dirichlet Pólya (Theorem 1):** For every $\alpha \in (0, 2\pi]$ and every $\Lambda > 0$,
  $$N_D(W_{3,\alpha}; \Lambda) \le \frac{\mathrm{Vol}(W_{3,\alpha})}{6\pi^2} \Lambda^{3/2} = \frac{\alpha}{9\pi^2} \Lambda^{3/2}.$$
- **All-frequency strict Neumann Pólya (Theorem 2):** For every $\alpha \in (0, 2\pi]$ (including the slit ball $\alpha = 2\pi$ with independent face conditions) and every $\Lambda > 0$,
  $$N_{N,<}(W_{3,\alpha}; \Lambda) \ge \frac{\mathrm{Vol}(W_{3,\alpha})}{6\pi^2} \Lambda^{3/2} = \frac{\alpha}{9\pi^2} \Lambda^{3/2}.$$

## Contents

- `solid-spherical-wedges-3d-polya-all-frequency.pdf` and `paper.md`: the research paper.
- `intro/`: plain-language companion introduction (`intro.md`, `intro.pdf`) and figure (`intro/figures/fig1_wedge_geometry_and_ratios.pdf`).
- `figures/`: manuscript figures and `figures/make_figures.py`.
- `code/`: pure-Python exact rational verifier, 50-digit `mpmath` cross-check, 1,629-probe spherical Bessel scan, and 6-target sabotage suite (`code/verify_wedges.py`).
- `lean/`: standalone zero-`sorry` Lean 4.36.0 library (`lean/SphericalWedges/`, `lean/AxiomsCheck.lean`, 28 audited declarations).
- `results/`: verification outputs (`verify_wedges.txt`, `mpmath_crosscheck.txt`, `verify_sabotage.txt`, `lean_check.txt`, `boundary_scan.txt`) and `results/SHA256SUMS`.
- `PROVENANCE.md`: timeline, model-family provenance, unformalized-prose inventory, and authorship record.

## Verification

```bash
make check      # exact rational certificates (--exact -> results/verify_wedges.txt)
make mpmath     # 50-digit mpmath cross-checks (--mpmath -> results/mpmath_crosscheck.txt)
make scan       # 1,629-probe Bessel boundary scan (--scan -> results/boundary_scan.txt)
make sabotage   # paired controls and 6/6 sabotage suite (--sabotage -> results/verify_sabotage.txt)
make figures    # redraws vector PDF figures
make pdf        # builds both PDFs via mdtexpdf
make lean       # runs lake build, AxiomsCheck.lean, and leanchecker
```

## Licenses

The manuscripts and figures are under CC BY 4.0 (`LICENSE-paper.md`). The code and Lean formalization are under the MIT License (`LICENSE`).
