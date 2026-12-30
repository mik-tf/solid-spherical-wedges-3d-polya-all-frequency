---
title: "Orange-Slice Balls in 3D: Why Every Solid Spherical Wedge Obeys Pólya's Rule"
author: "Michaël Perreault"
description: "A plain-English companion to the all-frequency Dirichlet and strict Neumann Pólya theorems for three-dimensional solid spherical wedges of any opening angle from a thin sliver to a slit ball."
date: "2026-12-30"
format: "article"
toc: false
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Orange-slice balls in 3D"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Slice a solid orange-shaped wedge of opening angle $\alpha$ out of a solid three-dimensional ball $B^3$. In 1954 George Pólya conjectured a clean volume rule for the vibrational frequencies of planar domains: clamped (Dirichlet) tones should stay above a smooth area benchmark, while free-edge (Neumann) tones should stay below it, later extended to higher dimensions. This plain-English companion introduces a purely analytical proof showing that Pólya's rule holds for every three-dimensional solid spherical wedge $W_{3,\alpha}$ at every pitch and every opening angle $\alpha \in (0, 2\pi]$, from a razor-thin sliver all the way to a solid ball slit open along a half-disk ($\alpha = 2\pi$, with polar axis removed).

**Keywords.** Pólya's conjecture, spherical wedge, Weyl law, vibrating cavities, Robin comparison.

**MSC 2020.** 35P15 (primary); 35P20, 58J50, 35J05 (secondary).

*Version 1.0.1, 2026-12-30. DOI: [10.5281/zenodo.25774934](https://doi.org/10.5281/zenodo.25774934). Preprint. CC BY 4.0.*

# Slicing a solid ball {#sec.slicing}

Imagine a solid rubber ball $B^3$ in three-dimensional space. Make two straight cuts from its center out to a vertical axis running from the North Pole to the South Pole, meeting at an opening angle $\alpha \in (0, 2\pi]$. That orange-slice solid is a *solid spherical wedge*, denoted $W_{3,\alpha}$. Its volume is $\frac{2}{3}\alpha$, ranging from an arbitrarily thin sliver ($\alpha \to 0^+$) through a hemisphere ($\alpha = \pi$) to a solid ball slit open along one meridian half-disk ($\alpha = 2\pi$, with two separate faces along the cut).

Suppose sound waves vibrate inside this wedge-shaped cavity. There are two classic boundary rules along the outer spherical skin and the two flat cut faces:

- **Clamped walls (Dirichlet):** the wave amplitude is pinned to zero on every boundary face.
- **Free walls (Neumann):** the normal slope vanishes on every boundary face (even along the two separate sides of the slit at $\alpha = 2\pi$), permitting a zero-energy constant pressure mode.

In 1911 Hermann Weyl proved that at very high energies $\Lambda$, the number of vibrational modes up to $\Lambda$ grows asymptotically like $N_{\mathrm{Weyl}}(W_{3,\alpha}; \Lambda) = \frac{\alpha}{9\pi^2} \Lambda^{3/2}$. In 1954 George Pólya conjectured for planar domains [Pol54] (and in 1961 proved for plane-covering shapes [Pol61], with supplementary Neumann geometric restrictions removed by Kellner in 1966) that the leading Weyl term is not merely an asymptotic limit: in higher dimensions too, for every $\Lambda > 0$, clamped counts should never exceed $N_{\mathrm{Weyl}}$, and free-wall counts strictly below $\Lambda$ should never fall short of $N_{\mathrm{Weyl}}$. Recent advances resolved this conjecture for Dirichlet Euclidean balls in all dimensions and planar circular sectors [FLPS23], planar annuli [FLPS26; DS26], spherical shells [Li26a; Li26b], and higher-dimensional Neumann Euclidean balls [Li26c; FLPS26b], while quantum eigenstates on Dirichlet spherical wedges were derived in [BA25] without Pólya inequalities. When $\alpha = 2\pi/p$ divides $2\pi$ cleanly into $p \ge 2$ congruent slices, tiling the ball settles the wedge immediately via [FLPS23; Li26c; FLPS26b], and at the slit ball $p = 1$ ($\alpha = 2\pi$) zero-volume cut-face form bracketing transfers both bounds from the full ball (while independent cut faces still govern the exact separated spectrum); the challenge is proving the exact bound for *every* continuous angle $\alpha \in (0, 2\pi]$ and *every* energy $\Lambda > 0$.

![Geometry of a three-dimensional solid spherical wedge and extremal Weyl ratios. Panel (a) sketches $W_{3,\alpha} \subset B^3$ bounded by two flat meridian half-disks meeting along the polar axis at opening angle $\alpha$. Panel (b) plots extremal normalized eigenvalue counts across ten sampled apertures up to $\Lambda = 5000$ ($W := N_{\mathrm{Weyl}}$), computed at spectral jump clusters (clustering tolerance $10^{-8}$) and the endpoint $\Lambda = 5000$: all sampled Dirichlet supremum ratios stay strictly below $1.0$ (reaching $0.941$ at the slit ball $\alpha = 2\pi$), and all sampled strict Neumann infimum ratios stay strictly above $1.0$ ($1.061$ at $\alpha = 2\pi$), matching the separate nine-angle, 1,629-probe boundary verifier (`code/verify_wedges.py --scan`, comparison tolerance $10^{-11}$).](figures/fig1_wedge_geometry_and_ratios.pdf){#fig.intro}

<!-- audio-description
Two-panel vector figure. Panel (a) shows a three-dimensional solid spherical wedge W_{3,alpha} inside the unit ball B^3 with North pole, South pole, polar axis, two meridian half-disks phi = 0 and phi = alpha, and an orange arc labeled alpha. Panel (b) plots extremal normalized eigenvalue counts up to Lambda = 5000 against alpha/pi from 0 to 2: the blue Dirichlet supremum curve stays strictly below the dashed line 1.0 (reaching 0.941 at alpha = 2*pi), and the green Neumann infimum curve stays strictly above 1.0 (reaching 1.061 at alpha = 2*pi).
-->

Figure \ref{fig.intro} previews both the 3D wedge geometry and the extremal ratios measured up to $\Lambda = 5000$.

# Why continuous angles are harder than full balls {#sec.angles}

Inside $W_{3,\alpha}$, vibrational waves separate cleanly into three coordinates: azimuthal waves around the opening angle $\alpha$ (with frequencies $m = k/a$, where $a = \alpha/\pi$, which can be nonintegral when $a$ does not divide $k$), polar Legendre-type waves between the North and South poles ($n = 0, 1, 2, \dots$), and radial spherical Bessel vibrations of order $\nu = k/a + n + \frac{1}{2}$.

For a fixed radial order $\nu$, Filonov, Levitin, Polterovich, and Sher [FLPS23] established sharp phase inequalities bounding the number of Bessel zeros up to $z = \sqrt{\Lambda}$. The difficulty in 3D is that infinitely many angular pairs $(k, n)$ share the same geometry, and if one approximates the angular count by rounding the full-ball multiplicity, the small error swamps thin wedges as $\alpha \to 0^+$. Our key angular lemma avoids rounding losses altogether: writing $H_D(y)$ and $H_N(y)$ for the number of angular pairs $(k, n)$ (with $k \ge 1$ for Dirichlet and $k \ge 0$ for Neumann) satisfying $k/a + n + \frac{1}{2} \le y$, we retain the exact proportional factor $a/2$ matching a continuous triangle of area $\frac{a}{2} y^2$:
$$H_D(y) \le \frac{a}{2} y^2, \qquad H_N(y) \ge \frac{a}{2}\left(y^2 - \frac{1}{4}\right)$$
for every cutoff $y \ge 0$ and every $a \in (0, 2]$. Both bounds keep the exact proportional factor $a = \alpha/\pi$ even as the wedge closes to zero width!

# One clean argument for all frequencies {#sec.allfreq}

Let $X(t)$ denote the decreasing inverse of the Bessel phase function $G(\nu, z)$ at $t \in [0, z/\pi]$ (extended by $0$ for $t > z/\pi$). With the uniform angular bounds in hand, summing over radial Bessel levels at quarter-step phase shifts reduces the entire infinite spectrum to two elementary inequalities on the convex decreasing curve $F(t) = X(t)^2$ whose area is $\frac{2}{9\pi} z^3$:

- **Dirichlet (all $\Lambda > 0$):** Every shifted radial slice sits at the midpoint $j + 3/4$ of a unit interval $[j + 1/4, j + 5/4]$. Because $F$ is convex, every midpoint value is less than or equal to the cell average (with equality $0 = 0$ on cells beyond $z/\pi$), so summing the cell values and multiplying by the angular prefactor $a/2$ gives at most $\frac{a}{2} \cdot \frac{2 z^3}{9\pi} = \frac{a}{9\pi} z^3$.
- **Neumann (moderate and high frequencies, $z = \sqrt{\Lambda} \ge 6$):** Using Robin boundary shifting $\frac{1}{2}|R(1)|^2$ to keep every radial Neumann eigenvalue $\mu$ strictly below the corresponding squared derivative zero $(j'_\nu)^2$ [Li26c], summing at quarter-step offsets $j + 1/4$ and applying the convex trapezoid rule creates a positive surplus $\frac{1}{8}(3 F(1/4) - z^2)$ (using the integrated lower bound on $X(1/4)$ from [Li26b]) that beats the tiny $-\frac{1}{4}$ angular penalty for every $z \ge 6$ without needing a computer search.
- **Neumann (low frequencies, $0 < z \le 6$):** Simple power-law radial trials $r^\ell$ for $\ell > 0$ (together with the zero-energy constant mode at $\ell = 0$) lie strictly above the first radial Neumann eigenvalue and clear $\frac{a}{9\pi} z^3$ all the way down to $\Lambda \to 0^+$.

Together, these three steps cover every frequency $\Lambda > 0$ and every opening angle $\alpha \in (0, 2\pi]$.

# Pure analysis backed by Lean 4 {#sec.verify}

Unlike computer-assisted spectral proofs that rely on numerical root enclosures for low-order modes, Theorems 1 and 2 in the accompanying paper are pure analysis. Within a layered verification boundary, the ordered-field arithmetic, weak rational angular counting bounds, finite layer-cake swaps, conditional rational midpoint, trapezoid, and Robin comparison implications (assuming positive boundary loss), rational $z \ge 6$ surplus algebra, and conditional small-$z$ rational quotient/endpoint checks (assuming monotonicity for small $z$) are verified over $\mathbb{Q}$ without `sorry` in a standalone Lean 4 library (`lean/SphericalWedges/`), alongside exact rational checks, 50-digit `mpmath` cross-checks, and a nine-angle, 1,629-probe numerical Bessel scan (tolerances $10^{-8}$ and $10^{-11}$) in `code/verify_wedges.py`.

# Scope {#sec.scope}

These results cover three-dimensional solid spherical wedges $W_{3,\alpha} \subset B^3$ across all opening angles $\alpha \in (0, 2\pi]$ with pure Dirichlet or pure Neumann boundary conditions (including independent conditions on both sides of the meridian cut at $\alpha = 2\pi$). Robin boundary conditions, multi-angle spherical sectors, and higher-dimensional solid wedges ($d \ge 4$) lie outside the present scope.

# Acknowledgements {#sec.ack}

We are grateful to N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, whose Bessel-phase framework and higher-dimensional Neumann ball theorem [FLPS23; FLPS26b], Y. Li's ball Robin boundary-form comparison and spherical-shell quarter-step and integrated phase bounds [Li26a; Li26b; Li26c], P. Freitas, J. Mao, and I. Salavessa's work on spherical domains [FMS25; FS26], and George Pólya's foundational conjecture [Pol54; Pol61] underpin this work.

# Use of AI {#sec.ai}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read}

The full proofs, spectral separation details, and Lean 4 verification inventory appear in the accompanying research paper *All-Frequency Dirichlet and Neumann Pólya Conjecture for All Three-Dimensional Solid Spherical Wedges* (`paper.md`).

# References {#sec.references}

- **[BA25]** M. Bakr, S. Amari, *Quantum Mechanics in a Spherical Wedge: Complete Solution and Implications for Angular Momentum Theory*, arXiv:2512.17558 (2025).
- **[DS26]** G. Dai, Y. Sun, *Pólya's conjecture for Neumann eigenvalues of annuli*, arXiv:2610.05146 (2026).
- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), no. 1, 129-169, doi:10.1007/s00222-023-01198-1, arXiv:2203.07696.
- **[FLPS26]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Dirichlet eigenvalues of annuli*, J. London Math. Soc. (2026), doi:10.1112/jlms.70425, arXiv:2505.21737.
- **[FLPS26b]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for higher-dimensional Neumann balls*, arXiv:2607.29305 (2026).
- **[FMS25]** P. Freitas, J. Mao, I. Salavessa, *Pólya-type inequalities on spheres and hemispheres*, Ann. Inst. Fourier (Grenoble) **75** (2025), no. 3, 979-1051, doi:10.5802/aif.3657, arXiv:2204.07277.
- **[FS26]** P. Freitas, I. Salavessa, *Spherical n-lunes: billiards and eigenvalues*, arXiv:2608.09557 (2026).
- **[Li26a]** Y. Li, *Pólya's conjecture for Dirichlet eigenvalues of spherical shells and Aharonov-Bohm annuli*, arXiv:2610.27707 (2026).
- **[Li26b]** Y. Li, *Pólya's conjecture for Neumann eigenvalues of spherical shells*, arXiv:2610.31464 (2026).
- **[Li26c]** Y. Li, *Pólya's Conjecture for the Neumann Eigenvalues on Euclidean Balls*, arXiv:2607.25958 (2026).
- **[Pol54]** G. Pólya, *Mathematics and Plausible Reasoning*, Vol. I-II, Princeton University Press, 1954.
- **[Pol61]** G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419-433, doi:10.1112/plms/s3-11.1.419.
