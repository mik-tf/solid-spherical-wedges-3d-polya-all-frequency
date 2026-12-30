---
title: "All-Frequency Dirichlet and Neumann Pólya Conjecture for All Three-Dimensional Solid Spherical Wedges"
author: "Michaël Perreault"
description: "Purely analytical proof of Dirichlet and strict Neumann Polya eigenvalue-counting inequalities for all 3D solid spherical wedges W_{3,alpha} (alpha in (0, 2*pi], Lambda > 0, including the slit ball alpha = 2*pi) via Robin comparison, uniform angular bounds, quarter-step quadrature, and standalone Lean 4."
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
header_title: "Solid spherical wedge Pólya bounds"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    \usepackage{needspace}
    \numberwithin{lemma}{section}
    \makeatletter\AtBeginDocument{\let\c@corollary\c@theorem\let\thecorollary\thetheorem}\makeatother
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** On $B^3 \subset \mathbb{R}^3$, let $W_{3,\alpha} = \{(r, \theta, \phi) \in B^3 : 0 < r < 1,\, 0 < \theta < \pi,\, 0 < \phi < \alpha\}$ be the solid spherical wedge of angle $\alpha \in (0, 2\pi]$ ($a := \alpha/\pi \in (0, 2]$, $\mathrm{Vol}(W_{3,\alpha}) = \frac{2}{3}\alpha$), including the slit ball $W_{3,2\pi}$ with independent meridian faces at $\phi = 0$ and $\phi = 2\pi$. We prove purely analytically, without computer assistance, that Pólya's inequalities hold at all $\Lambda > 0$ and $\alpha \in (0, 2\pi]$:
$$N_D(W_{3,\alpha}; \Lambda) \le \frac{\alpha}{9\pi^2} \Lambda^{3/2} \le N_{N,<}(W_{3,\alpha}; \Lambda).$$
First, form-domain separation on $H_0^1(W_{3,\alpha})$ and $H^1(W_{3,\alpha})$ yields spherical Bessel orders $\nu = k/a + n + 1/2$, while adding $\frac{1}{2}|R(1)|^2$ strictly raises every radial Neumann eigenvalue into the zeros of $J'_\nu$. Second, uniform angular estimates $H_D(y) \le \frac{a}{2}y^2$ and $H_N(y) \ge \frac{a}{2}(y^2 - \frac{1}{4})$ retain $a$ down to $a \to 0^+$. Third, Bessel phase bounds and layer-cake sums at $j + 3/4$ (Dirichlet) and $j + 1/4$ (Neumann) reduce the count to convex midpoint and trapezoid bounds on $F = X^2$, closing $z = \sqrt{\Lambda} > 0$ (Dirichlet) and $z \ge 6$ (Neumann) via $X(1/4) \ge z - c\,z^{1/3}$. Fourth, for $0 < z \le 6$, radial trials $r^\ell$ and the $\ell = 0$ constant close low frequencies. Conditional rational bounds for $z \ge 6$ and $0 < z \le 6$ (assuming positive boundary loss and monotonicity of $L \mapsto L(L+1)/z^3$ for small $z$) are formalized over $\mathbb{Q}$ in zero-`sorry` Lean 4.36.0, with exact checks, 50-digit cross-checks, and a Bessel scan to $\Lambda = 5000$.

**Keywords.** Pólya's conjecture, spherical wedge, slit ball, Dirichlet Laplacian, Neumann Laplacian, Robin comparison, Weyl law, Lean 4.

**MSC 2020.** 35P15 (primary); 35P20, 58J50, 35J05 (secondary).

*Version 1.0.1, 2026-12-30. DOI: [10.5281/zenodo.25774934](https://doi.org/10.5281/zenodo.25774934). Preprint. CC BY 4.0.*

# Introduction {#sec.intro}

In 1954 George Pólya conjectured for planar domains [Pol54] (later extended to bounded domains $\Omega \subset \mathbb{R}^d$ in arbitrary dimension $d$; see [FLPS23, p. 3, footnote 4 and Remark 1.1]) that the Dirichlet and Neumann eigenvalues $0 < \lambda_1^D(\Omega) \le \lambda_2^D(\Omega) \le \cdots$ and $0 = \mu_1^N(\Omega) < \mu_2^N(\Omega) \le \cdots$ of the Laplacian satisfy the sharp Weyl-law comparison
$$\lambda_k^D(\Omega) \ge W_\Omega(k) \quad (k \ge 1), \qquad \mu_k^N(\Omega) \le W_\Omega(k - 1) \quad (k \ge 2),$$
and in 1961 proved the Dirichlet inequality for all plane-covering domains and the Neumann inequality for plane-covering domains satisfying supplementary geometric conditions later removed by Kellner in 1966 [Pol61] (see [FLPS23, p. 3, footnote 4] and [FMS25, Lemma 9.1] for the historical details and higher-dimensional tiling comparison). In terms of the eigenvalue counting functions
$$N_D(\Omega; \Lambda) := \#\{k \ge 1 : \lambda_k^D(\Omega) \le \Lambda\}, \qquad N_{N,<}(\Omega; \Lambda) := \#\{k \ge 1 : \mu_k^N(\Omega) < \Lambda\},$$
and the leading Weyl term $N_{\mathrm{Weyl}}(\Omega; \Lambda) := \omega_d (2\pi)^{-d} \mathrm{Vol}(\Omega) \Lambda^{d/2}$ (where $\omega_d = \pi^{d/2}/\Gamma(1 + d/2)$ is the unit-ball volume in $\mathbb{R}^d$ and $W_\Omega(x) = (2\pi)^2 \bigl(x / (\omega_d \mathrm{Vol}(\Omega))\bigr)^{2/d}$ is the inverse Weyl threshold), Pólya's inequalities are equivalent to
$$N_D(\Omega; \Lambda) \le N_{\mathrm{Weyl}}(\Omega; \Lambda) \le N_{N,<}(\Omega; \Lambda) \qquad \text{for all } \Lambda > 0.$$
Notice that $N_{N,<}$ counts eigenvalues strictly below $\Lambda$, so the constant mode $\mu_1^N(\Omega) = 0$ contributes $1$ for every $\Lambda > 0$.

A decisive breakthrough by Filonov, Levitin, Polterovich, and Sher [FLPS23, Theorems 1.2, 1.4, 1.8, 1.12, Corollary 1.10, Proposition 3.1, and Section 9] established Pólya's conjecture for Dirichlet Euclidean balls in all dimensions, the Neumann disk, tiled Dirichlet sectors and cones, and both Dirichlet and Neumann planar circular sectors across all opening angles $\alpha \in (0, 2\pi]$ through the radial slit, and was subsequently extended to Dirichlet planar Euclidean annuli [FLPS26, Theorems 1.1, 1.4, and Sections 3 and 7] and Neumann planar annuli [DS26]. Recent preprints have further extended the Bessel-phase, layer-cake, and Robin-comparison methodology to Neumann Euclidean balls in all dimensions ([Li26c; FLPS26b]), Dirichlet spherical shells and Aharonov-Bohm annuli (Li [Li26a, Theorems 1.1-1.2, Proposition 2.3, Lemma 3.1 (3.2), and Lemma 4.1]), Neumann spherical shells (Li [Li26b, Theorem 1.1, Lemma 2.4, Proposition 2.5, Lemma 5.3, Appendix B.1, and (5.18)]), Dirichlet solids stacked from round disks including ellipsoids (Goel [Goe26, Theorems 1.1, 1.3, where slices oblique to wedge faces meet straight segments]), and exact order-interchanged disk counts (Baur [Bau26, Theorems 1.1, 1.3, and Section 5]). On curved ambient spheres $\mathbb{S}^d$, by contrast, Dirichlet Pólya holds on hemispheres and spherical lunes only below sharp angle or radius thresholds ([FMS25, Theorems A, D, E, and Section 9; Per26a; Per26b; Per26c; FS26], with [Per26c, Theorem 3] proving universal Neumann Pólya across all $d \ge 2$ and $\alpha \in (0, 2\pi]$), with Freitas and Salavessa [FS26, Sections 4.2 and 6.4] analyzing dihedral spherical $n$-lunes $\alpha = \pi/p$ and Dowker [Dow11, Eqs. (3)-(5)] recording conformally shifted arbitrary-angle spherical lune spectra; on Euclidean three-dimensional spherical wedges themselves, Bakr and Amari [BA25, Eqs. (41)-(43)] obtained the separated Dirichlet eigenfunctions and non-integer orders $n_\phi \pi / \Phi + k$ in spherical coordinates without addressing slit-ball form completeness, Neumann or Robin spectra, or Pólya-type counting bounds.

In three-dimensional Euclidean space, a solid spherical wedge $W_{3,\alpha} = \{(r, \theta, \phi) \in B^3 : 0 < r < 1,\, 0 < \theta < \pi,\, 0 < \phi < \alpha\}$ is the natural 3D Euclidean counterpart of a planar circular sector: it is bounded by the spherical cap $r = 1$ together with two flat meridian half-disks meeting along the polar diameter at dihedral angle $\alpha \in (0, 2\pi]$. For integer submultiples $\alpha = 2\pi/p$ with $p \in \mathbb{Z}_{\ge 2}$ (including the half-ball $\alpha = \pi$ at $p = 2$), $W_{3,2\pi/p}$ is a Lipschitz domain tiling $B^3$ into $p$ congruent wedges, so form bracketing together with the Euclidean ball theorems yields both Dirichlet ([FLPS23, Theorem 1.2]) and Neumann ([Li26c, Corollary 8.2], which explicitly covers Lipschitz domains tiling a ball, alongside the independent proof [FLPS26b]) bounds. At $p = 1$ ($\alpha = 2\pi$, the slit ball $W_{3,2\pi}$), the meridian cut half-disk and polar axis have zero volume ($\mathrm{Vol}(W_{3,2\pi}) = \mathrm{Vol}(B^3)$): zero extension embeds $H_0^1(W_{3,2\pi})$ isometrically into $H_0^1(B^3)$ while restriction embeds $H^1(B^3)$ isometrically into $H^1(W_{3,2\pi})$, so Courant-Fischer min-max raises Dirichlet eigenvalues and lowers Neumann eigenvalues, transferring both Pólya bounds (including the open Neumann count $N_{N,<}$) directly from $B^3$ ([FLPS23, Theorem 1.2; Li26c; FLPS26b]) to $W_{3,2\pi}$; independent cut faces still govern the exact separated spectrum of $W_{3,2\pi}$ and our direct proof without ball bracketing. The genuine mathematical difficulty lies in arbitrary continuous angles $\alpha \in (0, 2\pi]$ away from $\alpha = 2\pi/p$: as $a := \alpha/\pi$ varies continuously through irrational values or tends to $0^+$ (thin wedges where only $k = 0$ survives at fixed frequency), integer tiling disappears, the spherical Bessel orders $\nu = k/a + n + 1/2$ include non-half-integer values (while $k = 0$ and commensurate modes retain half-integer orders), and naive ceiling or floor rounding of the ball multiplicity loses the factor $a$ in the narrow-wedge limit $a \to 0^+$.

The purpose of this paper is to resolve the all-frequency Dirichlet and strict Neumann Pólya conjecture for all three-dimensional solid spherical wedges $W_{3,\alpha}$ across the entire continuous range $\alpha \in (0, 2\pi]$ and all $\Lambda > 0$ by a completely elementary, purely conceptual proof.

## Main theorems {#sec.theorems}

For $\alpha \in (0, 2\pi]$, set $a := \alpha/\pi \in (0, 2]$. Since $\mathrm{Vol}(B^3) = \frac{4}{3}\pi$ and $W_{3,\alpha}$ occupies fraction $\alpha/(2\pi)$ of $B^3$, we have $\mathrm{Vol}(W_{3,\alpha}) = \frac{2}{3}\alpha = \frac{2}{3}\pi a$ and $N_{\mathrm{Weyl}}(W_{3,\alpha}; \Lambda) = \frac{4\pi/3}{(2\pi)^3} \cdot \frac{2\alpha}{3} \Lambda^{3/2} = \frac{\alpha}{9\pi^2} \Lambda^{3/2} = \frac{a}{9\pi} z^3$, where $z := \sqrt{\Lambda} > 0$. The inverse Weyl threshold is $W_{W_{3,\alpha}}(x) = \bigl(\frac{9\pi^2}{\alpha} x\bigr)^{2/3} = \bigl(\frac{9\pi}{a} x\bigr)^{2/3}$. Even at $\alpha = 2\pi$ ($a = 2$), $W_{3,2\pi} = B^3 \setminus \{(x_1, 0, x_3) \in B^3 : x_1 \ge 0\}$ denotes the open slit ball (removing the cut half-disk together with the polar axis segment) with independent boundary conditions imposed on the two sides $\phi = 0$ and $\phi = 2\pi$ of the half-disk cut (no periodic identification across the slit).

```{=latex}
\begin{theorem}[All-frequency Dirichlet Pólya for 3D solid spherical wedges]\label{thm.dirichlet}
For every opening angle $\alpha \in (0, 2\pi]$ and every $\Lambda > 0$,
\[N_D(W_{3,\alpha}; \Lambda) \le \frac{\mathrm{Vol}(W_{3,\alpha})}{6\pi^2} \Lambda^{3/2} = \frac{\alpha}{9\pi^2} \Lambda^{3/2}.\]
Equivalently, $\lambda_k^D(W_{3,\alpha}) \ge \bigl(\frac{9\pi^2}{\alpha} k\bigr)^{2/3}$ for every $k \ge 1$.
\end{theorem}
```

<!-- statement
id: thm-dirichlet
label: PROVED
certificate: [results/verify_wedges.txt, results/verify_sabotage.txt]
-->

```{=latex}
\begin{theorem}[All-frequency strict Neumann Pólya for 3D solid spherical wedges]\label{thm.neumann}
For every opening angle $\alpha \in (0, 2\pi]$ (including the slit ball $\alpha = 2\pi$) and every $\Lambda > 0$,
\[N_{N,<}(W_{3,\alpha}; \Lambda) \ge \frac{\mathrm{Vol}(W_{3,\alpha})}{6\pi^2} \Lambda^{3/2} = \frac{\alpha}{9\pi^2} \Lambda^{3/2}.\]
Equivalently, $\mu_k^N(W_{3,\alpha}) \le \bigl(\frac{9\pi^2}{\alpha}(k - 1)\bigr)^{2/3}$ for every $k \ge 2$.
\end{theorem}
```

<!-- statement
id: thm-neumann
label: PROVED
certificate: [results/verify_wedges.txt, results/verify_sabotage.txt]
-->

The proof of Theorems \ref{thm.dirichlet} and \ref{thm.neumann} is pure analysis and elementary algebra: no finite-region Bessel zero enclosure, no floating-point grid search, and no numerical computer assistance are required. Within our layered verification boundary, the ordered-field arithmetic, weak rational angular counting bounds, finite layer-cake swaps, conditional rational midpoint, trapezoid, and Robin comparison implications (assuming positive boundary loss), rational $z \ge 6$ surplus algebra, and conditional small-$z$ rational quotient/endpoint checks (assuming monotonicity of $L \mapsto L(L+1)/z^3$) are verified in a standalone zero-Mathlib Lean 4.36.0 library (`lean/SphericalWedges/`), alongside exact rational, 50-digit `mpmath`, and spherical Bessel scan checks in `code/verify_wedges.py`.

# Spectral resolution, form domains, and Robin comparison {#sec.setup}

Let $W_{3,\alpha} = \{(r\sin\theta\cos\phi,\, r\sin\theta\sin\phi,\, r\cos\theta) : 0 < r < 1,\, 0 < \theta < \pi,\, 0 < \phi < \alpha\} \subset B^3$ for $\alpha \in (0, 2\pi]$ (equivalently $W_{3,2\pi} = B^3 \setminus \{(x_1, 0, x_3) \in B^3 : x_1 \ge 0\}$), with polar axis segment $A := \{(0, 0, x_3) : |x_3| \le 1\}$ and origin $\{0\}$ excluded from the open domain. The boundary $\partial W_{3,\alpha}$ consists of the spherical cap $S_\alpha := \{r = 1,\, \theta \in (0, \pi),\, \phi \in (0, \alpha)\}$ together with the two meridian half-disks $\Gamma_+ := \{\phi = 0\}$ and $\Gamma_- := \{\phi = \alpha\}$; at $\alpha = 2\pi$, $\Gamma_+$ and $\Gamma_-$ are treated as distinct two-sided cut faces with independent boundary traces or normal derivatives and zero periodic gluing across the slit.

Define the Dirichlet and Neumann quadratic forms
$$Q_D(u) := \int_{W_{3,\alpha}} |\nabla u|^2\,dx \quad (u \in H_0^1(W_{3,\alpha})), \qquad Q_N(u) := \int_{W_{3,\alpha}} |\nabla u|^2\,dx \quad (u \in H^1(W_{3,\alpha})),$$
both with ambient $L^2(W_{3,\alpha})$ norm $\|u\|^2 = \int_{W_{3,\alpha}} |u|^2\,dx$. Here $H_0^1(W_{3,\alpha})$ is the closure of $C_c^\infty(W_{3,\alpha})$ in $H^1(W_{3,\alpha})$, and $H^1(W_{3,\alpha})$ is the standard Sobolev space on the open domain $W_{3,\alpha}$. Because $H_0^1(W_{3,\alpha})$ embeds continuously into $H_0^1(B^3)$ by zero extension, Rellich-Kondrachov gives compact embedding $H_0^1(W_{3,\alpha}) \hookrightarrow L^2(W_{3,\alpha})$ for every $\alpha \in (0, 2\pi]$. For the Neumann space $H^1(W_{3,\alpha})$, when $\alpha < 2\pi$ the domain $W_{3,\alpha}$ is Lipschitz; when $\alpha = 2\pi$, partitioning $W_{3,2\pi}$ along $\phi = 2\pi/3$ and $\phi = 4\pi/3$ into three open Lipschitz subwedges $W_1, W_2, W_3$ of angle $2\pi/3$ embeds $H^1(W_{3,2\pi}) \hookrightarrow H^1(W_1) \oplus H^1(W_2) \oplus H^1(W_3) \hookrightarrow L^2(W_1) \oplus L^2(W_2) \oplus L^2(W_3) = L^2(W_{3,2\pi})$ compactly. Thus both the Dirichlet and Neumann Laplacians on $W_{3,\alpha}$ have purely discrete spectra accumulating only at $+\infty$ for every $\alpha \in (0, 2\pi]$.

```{=latex}
\begin{lemma}[Form-domain variable separation and exact Bessel spectrum]\label{lem.separation}
Fix $\alpha \in (0, 2\pi]$ and set $a = \alpha/\pi \in (0, 2]$. The Dirichlet Laplacian on $H_0^1(W_{3,\alpha})$ and the Neumann Laplacian on $H^1(W_{3,\alpha})$ admit complete orthogonal bases of separated eigenfunctions of the form $R(r) Y(\theta) \Phi(\phi)$ parametrized by $(k, n) \in \mathcal{I}_\sharp \times \mathbb{Z}_{\ge 0}$, where $\mathcal{I}_D = \mathbb{Z}_{\ge 1}$ and $\mathcal{I}_N = \mathbb{Z}_{\ge 0}$. Writing $m = k/a$ and $\ell = m + n \ge 0$ ($\nu := \ell + \frac{1}{2} \ge \frac{1}{2}$), the angular factor has eigenvalue $\ell(\ell + 1)$, and the positive eigenvalues $\Lambda = z^2 > 0$ at fixed $(k, n)$ are the squares of the positive roots $z > 0$ of:
\begin{enumerate}[label=(\alph*)]
\item $J_\nu(z) = 0$ for Dirichlet;
\item $\ell\,J_\nu(z) - z\,J_{\nu+1}(z) = 0$ for Neumann, together with one separate constant mode $R \equiv 1$ at $\Lambda = 0$ when $(k, n) = (0, 0)$ ($\ell = 0$, whose positive roots satisfy $J_{3/2}(z) = 0$).
\end{enumerate}
Each triple $(k, n, j)$ contributes a simple radial eigenvalue in its separated channel, and total spectral multiplicity equals the number of such triples yielding the same $\Lambda$.
\end{lemma}
```

<!-- statement
id: lem-separation
label: PROVED
-->

*Proof of Lemma \ref{lem.separation}.* In spherical coordinates $(r, \theta, \phi) \in (0, 1) \times (0, \pi) \times (0, \alpha)$, the Euclidean volume element is $r^2 \sin\theta\,dr\,d\theta\,d\phi$ and
$$|\nabla u|^2 = |\partial_r u|^2 + \frac{1}{r^2}|\partial_\theta u|^2 + \frac{1}{r^2\sin^2\theta}|\partial_\phi u|^2.$$

*Step 1: Azimuthal separation.* On $(0, \alpha)$, the Sturm-Liouville problem $- \Phi'' = m^2 \Phi$ on $H_0^1(0, \alpha)$ (Dirichlet) has complete orthogonal basis $\Phi_k^D(\phi) = \sin(k\phi/a)$ ($k \in \mathbb{Z}_{\ge 1}$), while on $H^1(0, \alpha)$ (Neumann) it has complete orthogonal basis $\Phi_k^N(\phi) = \cos(k\phi/a)$ ($k \in \mathbb{Z}_{\ge 0}$), each simple with azimuthal parameter $m = k/a$.

*Step 2: Polar Gegenbauer completeness and singular-branch exclusion.* For fixed $m \ge 0$, the polar quadratic form on $(0, \pi)$ is
$$q_m(Y) := \int_0^\pi \left(|Y'(\theta)|^2 + \frac{m^2}{\sin^2\theta}|Y(\theta)|^2\right)\sin\theta\,d\theta, \qquad \|Y\|_{\mathrm{pol}}^2 = \int_0^\pi |Y(\theta)|^2\sin\theta\,d\theta.$$
Its Euler-Lagrange equation $-Y'' - \cot\theta\,Y' + m^2\sin^{-2}\theta\,Y = \eta\,Y$ has indicial exponents $\pm m$ at the poles $\theta \in \{0, \pi\}$. For $m > 0$, the singular Frobenius branch behaves like $\theta^{-m}$ near $\theta = 0$ (or $(\pi - \theta)^{-m}$ near $\pi$), whose gradient energy density behaves like $\theta^{-2m - 1}$ in $\sin\theta\,d\theta$ and diverges; for $m = 0$, the second branch behaves like $\ln\theta$, whose derivative squared times $\sin\theta$ behaves like $\theta^{-1}$ and diverges. Thus finite $H^1$ energy excludes even square-integrable irregular branches in every channel, leaving only the regular behavior $Y(\theta) = \sin^m\theta\,P(\cos\theta)$ (smooth in $\cos\theta$ at $m = 0$, where $m^2 = 0$ eliminates the singular weight). Setting $x = \cos\theta \in (-1, 1)$, multiplication by $(1 - x^2)^{m/2}$ is an onto unitary isomorphism from $L^2((-1, 1), (1 - x^2)^m\,dx)$ to $L^2((-1, 1), dx)$ (with inverse given almost everywhere by division by $(1 - x^2)^{m/2}$), transforming the polar operator into the self-adjoint ultraspherical (Gegenbauer) equation with parameter $m + \frac{1}{2}$:
$$-(1 - x^2) P''(x) + 2(m + 1) x P'(x) = \bigl(\eta - m(m + 1)\bigr) P(x).$$
Because polynomials are dense in $L^2((-1, 1), (1 - x^2)^m\,dx)$ for every $m \ge 0$, the normalized Gegenbauer polynomials $C_n^{(m + 1/2)}(x)$ ($n \in \mathbb{Z}_{\ge 0}$) yield an orthonormal basis $Y_{m,n}(\theta) = c_{m,n}\sin^m\theta\,C_n^{(m+1/2)}(\cos\theta)$ of $L^2((0, \pi), \sin\theta\,d\theta)$ with eigenvalue $\eta = (m + n)(m + n + 1) = \ell(\ell + 1)$, where $\ell := m + n \ge 0$. For $m > 0$, $Y_{m,n}$ is bounded on $[0, \pi]$ and has finite polar energy $|Y_{m,n}'|^2\sin\theta + m^2\sin^{-1}\theta\,|Y_{m,n}|^2 = O(\theta^{2m-1})$ near both poles; at $m = 0$, $Y_{0,n}$ is smooth in $\cos\theta$. (Compare [BA25, Eqs. (41)-(43)] in the Dirichlet setting.)

*Step 3: Radial form completeness, outer trace, and Bessel spectrum.* For each real $\ell \ge 0$, define the radial quadratic form on $(0, 1)$ by
$$Q_N^{(\ell)}(R) := \int_0^1 \bigl(r^2 |R'(r)|^2 + \ell(\ell + 1)|R(r)|^2\bigr)\,dr, \qquad \|R\|_{\mathrm{rad}}^2 := \int_0^1 r^2 |R(r)|^2\,dr,$$
on $\mathcal{H}_\ell := \{R \in AC_{\mathrm{loc}}((0, 1]) : \|R\|_{\mathrm{rad}}^2 + Q_N^{(\ell)}(R) < \infty\}$. At $\ell = 0$, the radial identification $u(x) = R(|x|)$ maps $\mathcal{H}_0$ isometrically (multiplying squared norms by $4\pi$) into the radial subspace of $H^1(B^3)$: conversely, smooth radial cutoffs $\psi_\varepsilon(r)$ equal to $0$ on $[0, \varepsilon^2]$, equal to $1$ on $[\varepsilon, 1]$, and transitioning smoothly with derivative $O(\varepsilon^{-1})$ on $[\varepsilon^2, \varepsilon]$ satisfy $\int_{B^3} |\nabla \psi_\varepsilon|^2\,dx = O(\varepsilon) \to 0$, so truncating and multiplying by $\psi_\varepsilon(|x|)$ proves that radial $H^1(B^3)$ functions extend cleanly across the origin and identifies $\mathcal{H}_0$ with the closed radial subspace of $H^1(B^3)$; Rellich-Kondrachov on $B^3$ therefore yields completeness and the compact embedding $\mathcal{H}_0 \hookrightarrow L^2((0, 1), r^2\,dr)$. For $\ell > 0$, adding the $L^2((0, 1), dr)$ potential norm $\ell(\ell + 1)\int_0^1 |R(r)|^2\,dr$ makes $\mathcal{H}_\ell$ complete (Cauchy sequences converge in both $\mathcal{H}_0$ and $L^2((0, 1), dr)$, whose local $L^2_{\mathrm{loc}}((0,1])$ limits agree) and embeds compactly into $L^2((0, 1), r^2\,dr)$ via $\mathcal{H}_\ell \hookrightarrow \mathcal{H}_0$. Because $r^2 \ge \frac{1}{4}$ on $(1/2, 1)$, $\mathcal{H}_\ell$ agrees with $H^1(1/2, 1)$ near $r = 1$, so the boundary trace $R \mapsto R(1)$ is continuous, its Dirichlet kernel $H_{D,\mathrm{rad},\ell}^1 := \{R \in \mathcal{H}_\ell : R(1) = 0\}$ is closed, and setting $H_{N,\mathrm{rad},\ell}^1 := \mathcal{H}_\ell$, both domains contain $C_c^\infty(0, 1)$ and are dense in $L^2((0, 1), r^2\,dr)$.

By the compact self-adjoint spectral theorem for closed nonnegative forms, each radial channel admits an orthonormal basis $\{R_{\ell, j}\}_{j \ge 1}$ of $L^2((0, 1), r^2\,dr)$ eigenfunctions satisfying the radial Euler-Lagrange ODE $-(r^2 R')' + \ell(\ell + 1) R = z^2 r^2 R$ ($z = \sqrt{\Lambda} \ge 0$) in $(0, 1)$ (via interior tests), together with $R(1) = 0$ (Dirichlet) or the natural condition $R'(1) = 0$ (Neumann, via tests supported on $(1/2, 1]$). At $z = 0$, $Q_N^{(\ell)}(R) = 0$ forces $R$ to be constant, surviving only in the Neumann $\ell = 0$ channel ($R \equiv 1$, $\Lambda = 0$). For $z > 0$, $R(r) = r^{-1/2} u(r)$ yields Bessel's equation of order $\nu = \ell + \frac{1}{2} \ge \frac{1}{2}$:
$$r^2 u'' + r u' + \bigl(z^2 r^2 - \nu^2\bigr) u = 0.$$
Near $r = 0$, the irregular branch $Y_\nu(zr)$ yields $R(r) \sim r^{-1/2 - \nu} = r^{-\ell - 1}$, whose energy $\int_0 r^2 |R'(r)|^2\,dr \sim \int_0 r^{-2\ell - 2}\,dr$ diverges for every $\ell \ge 0$, so finite radial energy selects $R(r) = r^{-1/2} J_\nu(zr)$ uniquely up to scaling (conversely, every such regular solution meeting its condition at $r = 1$ solves the weak radial equation by $\psi_\varepsilon$-cutoff and density). At $r = 1$, Dirichlet gives $J_\nu(z) = 0$, while Neumann gives $R'(1) = -\frac{1}{2}J_\nu(z) + z J'_\nu(z) = 0$; using $z J'_\nu(z) = \nu J_\nu(z) - z J_{\nu+1}(z)$ and $\nu - \frac{1}{2} = \ell$ yields $\ell J_\nu(z) - z J_{\nu+1}(z) = 0$ (reducing at $\ell = 0$ to $J_{3/2}(z) = 0$). Uniqueness of the regular branch implies simplicity of each radial channel.

*Step 4: Product weak equation, capacity cutoffs, and $L^2$ completeness.* Fix a separated radial eigenmode $R$ with polar-azimuthal product $Y\Phi$ and set $u(r, \theta, \phi) = R(r) Y(\theta) \Phi(\phi)$. Away from the polar axis $A$ and origin $\{0\}$, $u$ is smooth, bounded, and solves $-\Delta u = \Lambda u$ classically; integrating by parts away from $A \cup \{0\}$ uses the two face conditions independently (via local one-sided patches on each side of $\Gamma_\pm$ at $\alpha = 2\pi$) together with $R(1) = 0$ or $R'(1) = 0$ on $S_\alpha$. To verify $u \in H_0^1(W_{3,\alpha})$ and its full weak identity in the Dirichlet case, let $\rho = r\sin\theta$ and multiply $u$ itself by the Lipschitz piecewise-smooth logarithmic axis cutoff $\chi_\varepsilon(\rho)$ (vanishing for $\rho \le \varepsilon^2$, equal to $1$ for $\rho \ge \varepsilon$, and equal to $\ln(\rho/\varepsilon^2)/\ln(1/\varepsilon)$ on $[\varepsilon^2, \varepsilon]$) times the smooth radial origin cutoff $\psi_\varepsilon(r)$; cylindrical integration gives $\int_{W_{3,\alpha}} |\nabla\chi_\varepsilon|^2\,dx \le \frac{2\alpha}{\ln(1/\varepsilon)} \to 0$ as $\varepsilon \to 0$ and $\int_{B^3} |\nabla\psi_\varepsilon|^2\,dx = O(\varepsilon) \to 0$, and zero trace on $\partial W_{3,\alpha}$ allows approximating $\chi_\varepsilon \psi_\varepsilon u$ by functions in $C_c^\infty(W_{3,\alpha})$. In the Neumann case (truncating real and imaginary parts separately for complex scalars), given any $v \in H^1(W_{3,\alpha})$, truncate each real component at height $M$ to $v_M \in L^\infty \cap H^1(W_{3,\alpha})$ and multiply by $\chi_\varepsilon \psi_\varepsilon$ so the test vanishes near $A \cup \{0\}$; passing $\varepsilon \to 0$ via dominated convergence (using boundedness of $v_M$ and $\nabla u \in L^2$) and then $M \to \infty$ establishes the full weak eigenvalue identity $\int_{W_{3,\alpha}} \nabla u \cdot \overline{\nabla v}\,dx = \Lambda \int_{W_{3,\alpha}} u \overline{v}\,dx$. Finally, if $f \in L^2(W_{3,\alpha})$ is orthogonal to every separated product eigenmode $R_{\ell, j} Y_{m, n} \Phi_k$, projecting $f$ onto each azimuthal-polar pair $(k, n)$ yields radial slice functions orthogonal to $\{R_{\ell, j}\}_{j \ge 1}$ in $L^2((0, 1), r^2\,dr)$, hence zero by Step 3; countability of $(k, n)$, Fubini's theorem, and Steps 1-2 force $f = 0$ almost everywhere. Thus the separated eigenfunctions form a complete orthogonal eigenbasis of $L^2(W_{3,\alpha})$. $\square$

Next, paralleling the half-trace Robin boundary-form comparison established by Li [Li26c, Proposition 2.1 and Eqs. (2.5)-(2.8)] for $d = 3$ Euclidean balls (who differentiates eigenbranches at integer angular degrees; see also [Li26b] for spherical shells), we give a self-contained finite-dimensional min-max and ODE Cauchy-uniqueness proof extending strictly to every real order $\ell \ge 0$ (including index $j = 1$ at $\ell = 0$, where $\mu_{0,1}^N = 0$ precedes the first positive $J_{3/2}$ root at radial index $j = 2$).

```{=latex}
\begin{lemma}[Strict Robin comparison]\label{lem.robin}
For every real $\ell \ge 0$ ($\nu = \ell + \frac{1}{2} \ge \frac{1}{2}$), consider the Robin quadratic form
\[Q_R^{(\ell)}(R) := Q_N^{(\ell)}(R) + \frac{1}{2}|R(1)|^2 \qquad \bigl(R \in H_{N,\mathrm{rad},\ell}^1\bigr).\]
Its eigenvalues $\mu_{\ell, 1}^R < \mu_{\ell, 2}^R < \cdots$ are strictly positive and equal $(j'_{\nu, 1})^2 < (j'_{\nu, 2})^2 < \cdots$, where $0 < j'_{\nu, 1} < j'_{\nu, 2} < \cdots$ are the positive zeros of $J'_\nu(z) = 0$. Moreover, for every $j \ge 1$,
\[\mu_{\ell, j}^N < \mu_{\ell, j}^R = (j'_{\nu, j})^2\]
strictly. In particular, for every $z > 0$,
\[\#\{j \ge 1 : \mu_{\ell, j}^N < z^2\} \ge \#\{j \ge 1 : j'_{\nu, j} \le z\}.\]
\end{lemma}
```

<!-- statement
id: lem-robin
label: PROVED
-->

*Proof of Lemma \ref{lem.robin}.* Because $Q_R^{(\ell)}(R) \ge \frac{1}{2}|R(1)|^2 + \int_0^1 r^2 |R'|^2\,dr$, the only function with $Q_R^{(\ell)}(R) = 0$ has $R' \equiv 0$ and $R(1) = 0$, i.e., $R \equiv 0$. Thus every Robin eigenvalue is strictly positive. Integrating by parts against a smooth test function yields the Robin boundary condition $R'(1) + \frac{1}{2} R(1) = 0$ at $r = 1$. Substituting the unique regular solution $R(r) = r^{-1/2} J_\nu(zr)$ ($z > 0$) gives
$$R'(1) + \frac{1}{2} R(1) = \left(-\frac{1}{2} J_\nu(z) + z J'_\nu(z)\right) + \frac{1}{2} J_\nu(z) = z J'_\nu(z) = 0,$$
so $\mu_{\ell, j}^R = (j'_{\nu, j})^2$ for every $j \ge 1$ (with simple eigenvalues by uniqueness of the regular branch at $r = 0$).

To prove $\mu_{\ell, j}^N < \mu_{\ell, j}^R$ strictly, fix $j \ge 1$ and let $V_j := \mathrm{span}(u_1^R, \dots, u_j^R)$ be the $j$-dimensional subspace spanned by the first $j$ $L^2$-orthonormal Robin eigenfunctions. Since $Q_N^{(\ell)}(u) = Q_R^{(\ell)}(u) - \frac{1}{2}|u(1)|^2$, the Courant-Fischer min-max principle gives
$$\mu_{\ell, j}^N \le \max_{u \in V_j,\, \|u\|_{\mathrm{rad}} = 1} Q_N^{(\ell)}(u) = Q_N^{(\ell)}(u_*) = Q_R^{(\ell)}(u_*) - \frac{1}{2}|u_*(1)|^2 \le \mu_{\ell, j}^R - \frac{1}{2}|u_*(1)|^2$$
for some maximizer $u_* \in V_j$ with $\|u_*\|_{\mathrm{rad}} = 1$ (attained by compactness of the unit sphere in the finite-dimensional space $V_j$). If $\mu_{\ell, j}^N = \mu_{\ell, j}^R$ held, then necessarily $Q_R^{(\ell)}(u_*) = \mu_{\ell, j}^R$ and $u_*(1) = 0$. Expanding $u_* = \sum_{i=1}^j c_i u_i^R$ with $\sum_{i=1}^j |c_i|^2 = 1$ yields $\sum_{i=1}^j \mu_{\ell, i}^R |c_i|^2 = \mu_{\ell, j}^R$; because $\mu_{\ell, 1}^R < \cdots < \mu_{\ell, j}^R$ are strictly increasing, $c_i = 0$ for all $i < j$, so $u_* = e^{i\theta} u_j^R$ ($|e^{i\theta}| = 1$) is a Robin eigenfunction. Then $u_*$ solves the regular radial ODE on $(0, 1]$ with $u_*(1) = 0$ and $u_*'(1) + \frac{1}{2} u_*(1) = 0$, giving $u_*(1) = u_*'(1) = 0$ and hence $u_* \equiv 0$ by Cauchy uniqueness at $r = 1$, contradicting $\|u_*\|_{\mathrm{rad}} = 1$. Therefore $\mu_{\ell, j}^N < \mu_{\ell, j}^R$ strictly (abstracted over $\mathbb{Q}$ in Lean 4 as `robin_strict_comparison`). Notice this holds in particular at $\ell = 0$, $j = 1$, where $\mu_{0,1}^N = 0 < (j'_{1/2, 1})^2 = \mu_{0,1}^R$ (while the first positive $J_{3/2}$ root sits at index $j = 2$). Consequently, $\mu_{\ell, j}^R \le z^2 \implies \mu_{\ell, j}^N < z^2$ for every $z > 0$, yielding the final counting inequality. $\square$

We conclude Section \ref{sec.setup} by recording the equivalence between counting inequalities and eigenvalue inequalities across tied eigenvalue clusters.

```{=latex}
\begin{lemma}[Weyl counting equivalence]\label{lem.counting}
Fix $\alpha \in (0, 2\pi]$ ($a = \alpha/\pi$). Write $\Lambda = z^2 > 0$ with $z > 0$.
\begin{enumerate}[label=(\alph*)]
\item $\lambda_k^D(W_{3,\alpha}) \ge \bigl(\frac{9\pi^2}{\alpha} k\bigr)^{2/3}$ for all $k \ge 1$ if and only if $N_D(W_{3,\alpha}; z^2) \le \frac{a}{9\pi} z^3$ for all $z > 0$.
\item $\mu_k^N(W_{3,\alpha}) \le \bigl(\frac{9\pi^2}{\alpha} (k - 1)\bigr)^{2/3}$ for all $k \ge 2$ if and only if $N_{N,<}(W_{3,\alpha}; z^2) \ge \frac{a}{9\pi} z^3$ for all $z > 0$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-counting
label: PROVED
-->

*Proof of Lemma \ref{lem.counting}.* For (a), if $N_D(W_{3,\alpha}; z^2) \le \frac{a}{9\pi} z^3$ for all $z > 0$, then for any $k \ge 1$, taking $z = \sqrt{\lambda_k^D} > 0$ gives $k \le N_D(W_{3,\alpha}; \lambda_k^D) \le \frac{a}{9\pi} (\lambda_k^D)^{3/2}$ (since $N_D$ includes all tied modes at $\lambda_k^D$), which rearranges to $\lambda_k^D \ge (\frac{9\pi}{a} k)^{2/3} = (\frac{9\pi^2}{\alpha} k)^{2/3}$. Conversely, if $\lambda_k^D \ge (\frac{9\pi^2}{\alpha} k)^{2/3}$ for all $k \ge 1$, then for any $z > 0$ with $k := N_D(W_{3,\alpha}; z^2) \ge 1$, we have $z^2 \ge \lambda_k^D \ge (\frac{9\pi}{a} k)^{2/3}$, so $k \le \frac{a}{9\pi} z^3$ (while $k = 0$ is trivial).

For (b), if $N_{N,<}(W_{3,\alpha}; z^2) \ge \frac{a}{9\pi} z^3$ for all $z > 0$, then for any $k \ge 2$, taking $z = \sqrt{\mu_k^N} > 0$ (since $\mu_1^N = 0 < \mu_2^N$) gives at most $k - 1$ eigenvalues strictly below $\mu_k^N$, so $k - 1 \ge N_{N,<}(W_{3,\alpha}; \mu_k^N) \ge \frac{a}{9\pi} (\mu_k^N)^{3/2}$, yielding $\mu_k^N \le (\frac{9\pi^2}{\alpha}(k - 1))^{2/3}$. Conversely, if $\mu_k^N \le (\frac{9\pi^2}{\alpha}(k - 1))^{2/3}$ for all $k \ge 2$, then for any $z > 0$, setting $k := N_{N,<}(W_{3,\alpha}; z^2) + 1 \ge 2$ (as $\mu_1^N = 0 < z^2$) gives $z^2 \le \mu_k^N \le (\frac{9\pi}{a}(k - 1))^{2/3}$, whence $N_{N,<}(W_{3,\alpha}; z^2) = k - 1 \ge \frac{a}{9\pi} z^3$. $\square$

# Uniform angular counting bounds {#sec.angular}

A crucial obstacle in continuous-angle wedge problems is that approximating the angular eigenvalue count by rounding the full-ball multiplicity ($2p + 1$ at angular degree $p$, cumulative $(p + 1)^2$) destroys the scaling factor $a = \alpha/\pi$ when $a$ is small. The next lemma provides uniform upper and lower bounds that hold for all $y \ge 0$ and all $a > 0$, retaining the exact linear factor $a$ all the way down to $a \to 0^+$. Note that in [Li26a, Lemma 3.1, Eq. (3.2)], setting Li's parameter to $p_{\mathrm{Li}} = 1$, Li's integer floor $L_{\mathrm{Li}}$ to our integer floor $p = \lfloor y - \frac{1}{2} \rfloor$, and Li's fractional part to our $t = y - \frac{1}{2} - p \in [0, 1)$ recovers the same upper-bound identity $(p + 1)(p + 2t) = y^2 - (t - \frac{1}{2})^2 \le y^2$ (compare also [Dow11, Eqs. (3)-(5)], [FMS25, Section 9], and [FS26, Sections 4.2 and 6.4] in curved angular geometry). Moreover, the weak Neumann lower bound Lemma \ref{lem.angular}(b) can also be deduced from the $d = 2$ case of the universal Neumann lune bound in [Per26c, Theorem 3]: setting $b = 1/a$ and $u = y - \frac{1}{2} > 0$, the strict lune count $N_<^N(u) = \sum_{0 \le K < u} \lceil a(u - K) \rceil$ dominates $a \sum_{0 \le K < u} (u - K)$, which linearly interpolates $n(n + 1)/2$ between integers and thus dominates $\frac{a}{2} u(u + 1) = \frac{a}{2}(y^2 - \frac{1}{4})$ (with $u \le 0$ trivial), while inclusion of strict pairs in the weak wedge angular count yields Lemma \ref{lem.angular}(b). Here Lemma \ref{lem.angular} establishes instead the simultaneous sharp sandwich comparing both $H_D(y)$ and $H_N(y)$ to the common continuous linear sum $\frac{a}{2}(y^2 - (t - \frac{1}{2})^2)$ via a single difference of squares.

For any $a > 0$ and any cutoff $y \ge 0$, define the Dirichlet and Neumann angular counting functions
$$H_D(y) := \#\bigl\{(k, n) \in \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\ge 0} : \tfrac{k}{a} + n + \tfrac{1}{2} \le y\bigr\},$$
$$H_N(y) := \#\bigl\{(k, n) \in \mathbb{Z}_{\ge 0} \times \mathbb{Z}_{\ge 0} : \tfrac{k}{a} + n + \tfrac{1}{2} \le y\bigr\}.$$

```{=latex}
\begin{lemma}[Uniform angular counting bounds]\label{lem.angular}
Fix any $a > 0$. For every real $y \ge 0$:
\begin{enumerate}[label=(\alph*)]
\item $H_D(y) \le \frac{a}{2} y^2$;
\item $H_N(y) \ge \frac{a}{2}\left(y^2 - \frac{1}{4}\right)$.
\end{enumerate}
More precisely, whenever $y \ge \frac{1}{2}$, setting $L := y - \frac{1}{2} \ge 0$, $p := \lfloor L \rfloor \in \mathbb{Z}_{\ge 0}$, and $t := L - p \in [0, 1)$, we have
\[H_D(y) \le \frac{a}{2}\left(y^2 - \left(t - \frac{1}{2}\right)^2\right) < H_N(y).\]
\end{lemma}
```

<!-- statement
id: lem-angular
label: PROVED
certificate: [results/verify_wedges.txt, results/verify_sabotage.txt]
-->

*Proof of Lemma \ref{lem.angular}.* If $0 \le y < \frac{1}{2}$, then $\frac{k}{a} + n + \frac{1}{2} \ge \frac{1}{2} > y$ for every $(k, n) \in \mathbb{Z}_{\ge 0}^2$, so $H_D(y) = H_N(y) = 0$. Since $\frac{a}{2} y^2 \ge 0$ and $\frac{a}{2}(y^2 - \frac{1}{4}) < 0$, both (a) and (b) hold trivially.

Assume now that $y \ge \frac{1}{2}$, and set $L := y - \frac{1}{2} \ge 0$, $p := \lfloor L \rfloor \in \mathbb{Z}_{\ge 0}$, and $t := L - p \in [0, 1)$. A pair $(k, n) \in \mathbb{Z}_{\ge 0}^2$ satisfies $\frac{k}{a} + n + \frac{1}{2} \le y$ if and only if $0 \le n \le p$ and $0 \le k \le a(L - n)$. Summing first over $k$ for each $n \in \{0, \dots, p\}$ gives
$$H_D(y) = \sum_{n=0}^{p} \lfloor a(L - n) \rfloor, \qquad H_N(y) = \sum_{n=0}^{p} \bigl(\lfloor a(L - n) \rfloor + 1\bigr) = H_D(y) + p + 1.$$
Using $\lfloor u \rfloor \le u < \lfloor u \rfloor + 1$ for every $u \in \mathbb{R}$, we compare both sums to the common continuous linear sum
$$H_D(y) \le \sum_{n=0}^{p} a(L - n) < H_N(y).$$
Evaluating the arithmetic progression via $L = p + t$ gives
$$\sum_{n=0}^{p} (L - n) = \sum_{j=0}^{p} (t + j) = (p + 1) t + \frac{p(p + 1)}{2} = \frac{(p + 1)(p + 2t)}{2}.$$
Now substitute $y = p + t + \frac{1}{2}$ into the elementary difference of squares:
$$y^2 - \left(t - \frac{1}{2}\right)^2 = \left(y - t + \frac{1}{2}\right)\left(y + t - \frac{1}{2}\right) = (p + 1)(p + 2t).$$
Combining the two displays yields the sharpened middle inequality
$$H_D(y) \le \frac{a}{2}\left(y^2 - \left(t - \frac{1}{2}\right)^2\right) < H_N(y).$$
Finally, $(t - \frac{1}{2})^2 \ge 0$ gives $H_D(y) \le \frac{a}{2} y^2$, while $t \in [0, 1)$ gives $t - \frac{1}{2} \in [-\frac{1}{2}, \frac{1}{2})$ and thus $(t - \frac{1}{2})^2 \le \frac{1}{4}$, which yields $H_N(y) > \frac{a}{2}(y^2 - \frac{1}{4})$. Both uniform bounds are formalized over $\mathbb{Q}$ in Lean 4 (`dirichlet_angular_bound` and `neumann_angular_bound`) and verified across $1{,}736$ distinct exact rational pairs ($1{,}792$ grid visits) in `code/verify_wedges.py`. $\square$

![Uniform angular counting bounds and quarter-step convex phase construction. Panel (a) plots the normalized angular counts $H_D(y)/(\frac{a}{2}y^2) \le 1$ (solid) and $H_N(y)/(\frac{a}{2}(y^2 - \frac{1}{4})) \ge 1$ (dotted, clipped at $2.15$ for readability) across $a = \alpha/\pi \in \{1/4, 1, 2\}$, showing both bounds stay exact up to the dashed line $1.0$ without losing the factor $a$. Panel (b) illustrates the convex decreasing normalized inverse phase square $F(t)/z^2 = (X(t)/z)^2$ at $z = 10$, comparing the Dirichlet midpoint bars at $t = j + 3/4$ (area bounded above by $\int_{1/4}^\infty F$) with the Neumann convex trapezoid chords through $t = 0$ and $t = j + 1/4$.](figures/fig1_angular_bounds_and_quarter_step.pdf){#fig.angular}

<!-- audio-description
Two-panel vector plot. Panel (a) shows sawtooth curves for normalized angular counts versus cutoff y from 0.75 to 10 across a = 1/4, 1, 2: solid Dirichlet curves remain at or below the dashed line 1.0 and dotted Neumann curves remain at or above 1.0. Panel (b) shows the convex decreasing curve F(t)/z^2 at z = 10 on [0, z/pi], together with orange shaded midpoint rectangles at j + 3/4 and a green dashed convex trapezoid polyline through 0, 1/4, 5/4, 9/4, 13/4.
-->

Figure \ref{fig.angular}(a) displays the sawtooth oscillations of $H_D(y)/(\frac{a}{2} y^2)$ and $H_N(y)/(\frac{a}{2}(y^2 - \frac{1}{4}))$ for $a \in \{1/4, 1, 2\}$, confirming that both bounds remain sharp across all regimes without losing the factor $a$ as $a$ decreases.

# Phase function, convexity, and proof of Theorem 1 {#sec.dirichlet-proof}

Fix $z > 0$ and recall the radial Bessel phase function introduced in [FLPS23]:
$$G(\nu, z) := \begin{cases} \dfrac{1}{\pi}\Bigl(\sqrt{z^2 - \nu^2} - \nu \arccos\bigl(\nu/z\bigr)\Bigr), & 0 \le \nu \le z, \\[6pt] 0, & \nu > z. \end{cases}$$
Let $X(t) = X_z(t) : [0, \infty) \to [0, z]$ be the decreasing inverse of $\nu \mapsto G(\nu, z)$ on $[0, z/\pi]$, extended by $X(t) := 0$ for $t > z/\pi$, and define $F(t) = F_z(t) := X(t)^2$.

```{=latex}
\begin{lemma}[Convexity and integral of the inverse phase square]\label{lem.phase}
Fix $z > 0$. Then:
\begin{enumerate}[label=(\alph*)]
\item On $[0, z)$, $G(\nu, z)$ is strictly decreasing and strictly convex in $\nu$, with
\[\partial_\nu G(\nu, z) = -\frac{1}{\pi}\arccos\left(\frac{\nu}{z}\right) < 0, \qquad \partial_\nu^2 G(\nu, z) = \frac{1}{\pi\sqrt{z^2 - \nu^2}} > 0 \quad (\nu \in (0, z)).\]
\item $F \in C([0, \infty)) \cap C^1((0, \infty))$ is nonincreasing, nonnegative, and convex on $[0, \infty)$ (strictly convex on $[0, z/\pi]$ and identically $0$ on $[z/\pi, \infty)$).
\item For $\nu \in [0, z]$ and $t \in [0, z/\pi]$, $t \le G(\nu, z) \iff \nu \le X(t)$. The total integral of $F$ equals
\[I := \int_0^\infty F(t)\,dt = \int_0^z 2\nu\,G(\nu, z)\,d\nu = \frac{2 z^3}{9\pi}.\]
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-phase
label: PROVED
-->

*Proof of Lemma \ref{lem.phase}.* For (a), differentiating $G(\nu, z)$ for $\nu \in (0, z)$ gives
$$\partial_\nu G(\nu, z) = \frac{1}{\pi}\left(\frac{-\nu}{\sqrt{z^2 - \nu^2}} - \arccos\Bigl(\frac{\nu}{z}\Bigr) + \frac{\nu}{\sqrt{z^2 - \nu^2}}\right) = -\frac{1}{\pi}\arccos\left(\frac{\nu}{z}\right) < 0,$$
with right-hand derivative $-\frac{1}{2}$ at $\nu = 0$, and differentiating again gives $\partial_\nu^2 G(\nu, z) = (\pi\sqrt{z^2 - \nu^2})^{-1} > 0$.

For (b), $X(t)$ is continuous and strictly decreasing on $[0, z/\pi]$ from $X(0) = z$ to $X(z/\pi) = 0$, and vanishes identically on $[z/\pi, \infty)$, so $F = X^2 \in C([0, \infty))$. On $(0, z/\pi)$, writing $\nu = X(t) \in (0, z)$, the inverse function theorem gives $X'(t) = 1/\partial_\nu G(\nu, z) = -\pi/\arccos(\nu/z) < 0$, and hence
$$F'(t) = 2 X(t) X'(t) = -\frac{2\pi \nu}{\arccos(\nu/z)} < 0.$$
Because $\nu \mapsto \nu$ is strictly positive and strictly increasing on $(0, z)$ while $\nu \mapsto \arccos(\nu/z)$ is strictly positive and strictly decreasing on $(0, z)$, the quotient $\nu \mapsto \nu/\arccos(\nu/z)$ is strictly increasing on $(0, z)$ (its derivative is $[\arccos(\nu/z) + \nu(z^2 - \nu^2)^{-1/2}]/\arccos(\nu/z)^2 > 0$). Since $t \mapsto \nu = X(t)$ is strictly decreasing on $(0, z/\pi)$, $F'(t)$ is continuous and strictly increasing on $(0, z/\pi)$ from $\lim_{t \downarrow 0} F'(t) = -\infty$ (as $\nu \uparrow z$) to $\lim_{t \uparrow (z/\pi)^-} F'(t) = 0$. On $(z/\pi, \infty)$, $F \equiv 0$ has $F' \equiv 0$, so $F \in C^1((0, \infty))$ with nondecreasing derivative $F'$ everywhere on $(0, \infty)$, making $F$ convex on $(0, \infty)$ (strictly convex on $(0, z/\pi]$). Finally, for any $0 < s < t$ and $\lambda \in (0, 1)$, applying the chord inequality $F((1-\lambda)s + \lambda t) \le (1-\lambda)F(s) + \lambda F(t)$ and letting $s \downarrow 0$ by continuity of $F$ at $0$ extends convexity to the closed half-line $[0, \infty)$.

For (c), the equivalence $t \le G(\nu, z) \iff \nu \le X(t)$ holds directly on $[0, z] \times [0, z/\pi]$ because $G(\cdot, z)$ and $X$ are mutually inverse strictly decreasing bijections between $[0, z]$ and $[0, z/\pi]$. Layer-cake integration of $F(t) = X(t)^2 = \int_0^{X(t)} 2\nu\,d\nu$ and Tonelli's theorem give
$$I = \int_0^{z/\pi} X(t)^2\,dt = \int_0^{z/\pi} \left(\int_0^z \mathbf{1}_{\{\nu \le X(t)\}} 2\nu\,d\nu\right) dt = \int_0^z 2\nu\, G(\nu, z)\,d\nu.$$
Integrating by parts twice (noting $G(z, z) = 0$ and $\arccos(1) = 0$) gives
$$I = \Bigl[\nu^2 G(\nu, z)\Bigr]_0^z - \int_0^z \nu^2\,\partial_\nu G(\nu, z)\,d\nu = \frac{1}{\pi}\int_0^z \nu^2 \arccos\left(\frac{\nu}{z}\right) d\nu = \frac{1}{3\pi}\int_0^z \frac{\nu^3}{\sqrt{z^2 - \nu^2}}\,d\nu.$$
Substituting $\nu = z\sin\theta$ ($\theta \in [0, \pi/2]$) yields $\int_0^z \nu^3 (z^2 - \nu^2)^{-1/2}\,d\nu = z^3 \int_0^{\pi/2} \sin^3\theta\,d\theta = \frac{2}{3} z^3$, and hence $I = \frac{2 z^3}{9\pi}$. (Compare [Li26c, Eqs. (3.25)-(3.35) and Lemma 3.3 with $K = 0$] alongside [FLPS23] for the convexity of the inverse phase square and the three-dimensional layer-cake integral $I$.) $\square$

We also record the uniform Bessel-zero phase bounds of Filonov, Levitin, Polterovich, and Sher [FLPS23, Proposition 3.1 and Eqs. (3.8) and (3.12)] restricted strictly to orders $\nu \ge \frac{1}{2}$ (recall that at $\nu = 0$, the convention of [FLPS23] counts $j'_{0, 1} = 0$, whereas for all $\nu \ge \frac{1}{2} > 0$ we have $j_{\nu, 1} > j'_{\nu, 1} > \nu > 0$): for every $\nu \ge \frac{1}{2}$ and every $k \ge 1$, the $k$-th positive zero $j_{\nu, k}$ of $J_\nu$ and $j'_{\nu, k}$ of $J'_\nu$ satisfy
$$G(\nu, j_{\nu, k}) > k - \frac{1}{4} \qquad \text{and} \qquad G(\nu, j'_{\nu, k}) < k - \frac{3}{4}.$$
Since $z \mapsto G(\nu, z)$ vanishes on $(0, \nu]$ and is strictly increasing on $[\nu, \infty)$ from $0$ to $\infty$, it follows immediately that for every $\nu \ge \frac{1}{2}$ and every $z > 0$:
$$\#\{k \ge 1 : j_{\nu, k} \le z\} \le \left\lfloor G(\nu, z) + \frac{1}{4} \right\rfloor, \qquad \#\{k \ge 1 : j'_{\nu, k} \le z\} \ge \left\lfloor G(\nu, z) + \frac{3}{4} \right\rfloor.$$
Indeed, both zero counts and both floor expressions vanish when $z \le \nu$; for $z > \nu$, if $j_{\nu, k} \le z$, then $G(\nu, z) \ge G(\nu, j_{\nu, k}) > k - \frac{1}{4}$, so $k < G(\nu, z) + \frac{1}{4}$ and hence $k \le \lfloor G(\nu, z) + \frac{1}{4} \rfloor$, while conversely if $k \le \lfloor G(\nu, z) + \frac{3}{4} \rfloor$, then $G(\nu, z) \ge k - \frac{3}{4} > G(\nu, j'_{\nu, k})$, forcing $z > j'_{\nu, k}$. (See also [Li26a, Lemma 4.1] and [Li26b, Proposition 2.5] for the quarter-node layer-cake arrangement on balls, and [FLPS26, Sections 3 and 7] for trapezoidal floor sums on planar annuli.)

*Proof of Theorem \ref{thm.dirichlet}.* Fix any $\alpha \in (0, 2\pi]$ ($a = \alpha/\pi \in (0, 2]$) and any $\Lambda > 0$, and put $z := \sqrt{\Lambda} > 0$. By Lemma \ref{lem.separation}(a) and the Dirichlet Bessel zero bound above,
$$N_D(W_{3,\alpha}; z^2) = \sum_{k=1}^\infty \sum_{n=0}^\infty \#\bigl\{j \ge 1 : j_{\nu(k, n), j} \le z\bigr\} \le \sum_{k=1}^\infty \sum_{n=0}^\infty \left\lfloor G\bigl(\nu(k, n), z\bigr) + \frac{1}{4} \right\rfloor,$$
where $\nu(k, n) = \frac{k}{a} + n + \frac{1}{2} \ge \frac{1}{2}$ (and the sum has only finitely many nonzero terms since $G(\nu, z) = 0$ for $\nu \ge z$).

For any nonnegative real number $r \ge 0$, $\lfloor r \rfloor = \sum_{j=0}^\infty \mathbf{1}_{\{r \ge j + 1\}}$. Applying this to $r = G(\nu, z) + \frac{1}{4} \ge \frac{1}{4}$ and noting that $G(\nu, z) \ge j + \frac{3}{4}$ holds if and only if $\nu \le X(j + \frac{3}{4})$ (for $j + \frac{3}{4} > z/\pi$, both sides are false since $G(\nu, z) \le z/\pi$ and $X(j + \frac{3}{4}) = 0 < \frac{1}{2} \le \nu$), layer-cake summation (`layer_cake_sum` in Lean 4) gives
$$N_D(W_{3,\alpha}; z^2) \le \sum_{j=0}^\infty \sum_{\substack{k \ge 1,\, n \ge 0 \\ \nu(k, n) \le X(j + 3/4)}} 1 = \sum_{j=0}^\infty H_D\Bigl(X\bigl(j + \tfrac{3}{4}\bigr)\Bigr).$$
Applying Lemma \ref{lem.angular}(a) to each term $y = X(j + \frac{3}{4}) \ge 0$ yields
$$N_D(W_{3,\alpha}; z^2) \le \frac{a}{2} \sum_{j=0}^\infty X\bigl(j + \tfrac{3}{4}\bigr)^2 = \frac{a}{2} \sum_{j=0}^\infty F\bigl(j + \tfrac{3}{4}\bigr).$$
Now let $M \in \mathbb{Z}_{\ge 0}$ be large enough that $M + \frac{1}{4} \ge z/\pi$. For each $0 \le j < M$, the point $j + \frac{3}{4}$ is the midpoint of the unit interval $[j + \frac{1}{4}, j + \frac{5}{4}] \subset [0, \infty)$. By convexity of $F$ on $[0, \infty)$ (Lemma \ref{lem.phase}(b), Jensen's inequality),
$$F\bigl(j + \tfrac{3}{4}\bigr) \le \int_{j + 1/4}^{j + 5/4} F(t)\,dt \qquad (0 \le j < M).$$
Summing over $j = 0, \dots, M - 1$ (whose finite algebraic counterpart over $\mathbb{Q}$ is formalized conditionally in Lean 4 as `dirichlet_wedge_assembly`, while the real summation over $\mathbb{R}$ follows directly from $F \ge 0$ and Lemma \ref{lem.phase}(c)) produces
$$N_D(W_{3,\alpha}; z^2) \le \frac{a}{2} \int_{1/4}^{\infty} F(t)\,dt \le \frac{a}{2} \int_0^\infty F(t)\,dt = \frac{a}{2} \cdot \frac{2 z^3}{9\pi} = \frac{a}{9\pi} z^3 = \frac{\alpha}{9\pi^2} \Lambda^{3/2}.$$
By Lemma \ref{lem.counting}(a), this establishes Theorem \ref{thm.dirichlet} for every $\alpha \in (0, 2\pi]$ and every $\Lambda > 0$. $\square$

Figure \ref{fig.angular}(b) illustrates the midpoint domination at $z = 10$: each shaded rectangle of width $1$ and height $F(j + 3/4)$ is bounded above in area by the integral of the convex curve $F$ over $[j + 1/4, j + 5/4]$ (holding with equality $0 = 0$ on cells contained in $[z/\pi, \infty)$).

# Proof of Theorem 2: All-frequency strict Neumann Pólya {#sec.neumann-proof}

We now prove Theorem \ref{thm.neumann} across all $\alpha \in (0, 2\pi]$ and all $z = \sqrt{\Lambda} > 0$, splitting into the quarter-step trapezoid regime $z \ge 6$ and the radial trial regime $0 < z \le 6$.

## Regime 1: High and moderate frequencies ($z \ge 6$) {#sec.neumann-large}

Fix $\alpha \in (0, 2\pi]$ ($a = \alpha/\pi \in (0, 2]$) and $z \ge 6$. Combining Lemma \ref{lem.separation}(b), Lemma \ref{lem.robin}, and the $J'_\nu$ zero bound of [FLPS23, Proposition 3.1] gives
$$N_{N,<}(W_{3,\alpha}; z^2) = \sum_{k=0}^\infty \sum_{n=0}^\infty \#\bigl\{j \ge 1 : \mu_{\nu(k,n) - 1/2,\, j}^N < z^2\bigr\} \ge \sum_{k=0}^\infty \sum_{n=0}^\infty \left\lfloor G\bigl(\nu(k, n), z\bigr) + \frac{3}{4} \right\rfloor,$$
where $\nu(k, n) = \frac{k}{a} + n + \frac{1}{2} \ge \frac{1}{2}$. Note carefully that at $(k, n) = (0, 0)$ ($\ell = 0$), the constant mode $\mu_{0,1}^N = 0 < z^2$ is already accounted for as $j = 1$ in Lemma \ref{lem.robin} since $0 = \mu_{0,1}^N < \mu_{0,1}^R = (j'_{1/2, 1})^2$; thus no additional mode needs to be added separately in this regime.

Expanding $\lfloor G(\nu, z) + \frac{3}{4} \rfloor = \sum_{j=0}^\infty \mathbf{1}_{\{G(\nu, z) \ge j + 1/4\}}$ and summing first over $(k, n) \in \mathbb{Z}_{\ge 0}^2$ via layer-cake summation, define the active index set
$$J := \bigl\{j \in \mathbb{Z}_{\ge 0} : j + \tfrac{1}{4} \le z/\pi\bigr\} = \{0, 1, \dots, M - 1\}, \qquad M := \left\lfloor \frac{z}{\pi} - \frac{1}{4} \right\rfloor + 1.$$
Notice $1 \le M \le \frac{z}{\pi} + \frac{3}{4}$ since $z \ge 6$ implies $z/\pi > 1/4$. For each $j \in J$, $G(\nu, z) \ge j + \frac{1}{4} \iff \nu \le X(j + \frac{1}{4})$, while $F(j + \frac{1}{4}) = 0$ for all $j \ge M$. Applying Lemma \ref{lem.angular}(b) at $y = X(j + \frac{1}{4})$ for every $j \in J$ gives
$$
\begin{aligned}
N_{N,<}(W_{3,\alpha}; z^2) &\ge \sum_{j=0}^{M-1} H_N\Bigl(X\bigl(j + \tfrac{1}{4}\bigr)\Bigr) \\
&\ge \frac{a}{2} \sum_{j=0}^{M-1} \left(F\bigl(j + \tfrac{1}{4}\bigr) - \frac{1}{4}\right) \ge \frac{a}{2}\left(\sum_{j=0}^{M-1} F\bigl(j + \tfrac{1}{4}\bigr) - \frac{z/\pi + 3/4}{4}\right).
\end{aligned}
$$

To bound $\sum_{j=0}^{M-1} F(j + \frac{1}{4}) - I$ from below, paralleling the ball trapezoid framework of Li [Li26c, Corollary 3.4 and Theorem 5.4] (where the integer-degree ball multiplicity $\lfloor X + 1/2 \rfloor^2$ closes $z \ge 5$, whereas here the continuous-aperture angular row relaxation incurs the per-layer penalty $-a/8$), split $I = \int_0^\infty F(t)\,dt$ into $[0, \frac{1}{4}]$ and $\bigcup_{j=0}^{M-1} [j + \frac{1}{4}, j + \frac{5}{4}]$ (since $M + \frac{1}{4} > z/\pi$ and $F \equiv 0$ on $[z/\pi, \infty)$). On the unit tail intervals $[j + \frac{1}{4}, j + \frac{5}{4}]$ ($j \ge 0$), the convex trapezoid bounds coincide with [Li26c, Corollary 3.4]; on the initial interval $[0, \frac{1}{4}]$, replacing Li's upper bound $F(0)/4$ by the chord integral trapezoid bound $(F(0) + F(1/4))/8$ gains $(F(0) - F(1/4))/8$. By convexity of $F$ on $[0, \infty)$ (Lemma \ref{lem.phase}(b)):
$$\int_0^{1/4} F(t)\,dt \le \frac{F(0) + F(1/4)}{8} = \frac{z^2 + F(1/4)}{8}, \qquad \int_{j+1/4}^{j+5/4} F(t)\,dt \le \frac{F(j + 1/4) + F(j + 5/4)}{2}.$$
Summing over $j = 0, \dots, M - 1$ and using $F(M + \frac{1}{4}) = 0$ (`neumann_trapezoid_sum_ge` in Lean 4) yields
$$I \le \frac{z^2 + F(1/4)}{8} + \frac{1}{2} F\bigl(\tfrac{1}{4}\bigr) + \sum_{j=1}^{M-1} F\bigl(j + \tfrac{1}{4}\bigr) = \sum_{j=0}^{M-1} F\bigl(j + \tfrac{1}{4}\bigr) - \frac{3 F(1/4) - z^2}{8},$$
whence
$$\sum_{j=0}^{M-1} F\bigl(j + \tfrac{1}{4}\bigr) - I \ge \frac{3 F(1/4) - z^2}{8}.$$

It remains to bound $X(1/4)$ from below for $z \ge 6$, using the integrated $\arccos$ estimate established by Li [Li26b, Lemma 5.3 and Appendix B.1] ($\xi_K(t)/K \ge 1 - (3\pi t/K)^{2/3}/2$, which at $K = z$, $t = 1/4$ recovers $X(1/4) \ge z - c\,z^{1/3}$ with $c^3 = 9\pi^2/128$): for $\nu \in [0, z]$, writing $\theta = \arccos(\nu/z) \in [0, \pi/2]$ gives $1 - \frac{\nu}{z} = 2\sin^2(\theta/2) \le \frac{\theta^2}{2}$, hence $\arccos(\nu/z) \ge \sqrt{2(1 - \nu/z)}$, and integrating $\partial_s G(s, z) = -\frac{1}{\pi}\arccos(s/z)$ from $\nu$ to $z$ produces
$$G(\nu, z) \ge \frac{2\sqrt{2}}{3\pi\sqrt{z}} (z - \nu)^{3/2}.$$
Setting $\nu = X(1/4) \in (0, z)$ (where $G(\nu, z) = \frac{1}{4}$) gives $(z - X(1/4))^{3/2} \le \frac{3\pi}{8\sqrt{2}}\sqrt{z}$, and raising to power $2/3$ yields
$$X\bigl(\tfrac{1}{4}\bigr) \ge z - c\, z^{1/3}, \qquad c := \left(\frac{3\pi}{8\sqrt{2}}\right)^{2/3}, \quad c^3 = \frac{9\pi^2}{128}.$$
Now note the exact rational inequalities (certified in Lean 4 `neumann_large_z_surplus` and `code/verify_wedges.py` using $3 < \pi < \frac{22}{7}$):
$$c^3 = \frac{9\pi^2}{128} < \frac{9 \cdot (22/7)^2}{128} = \frac{1089}{1568} < \left(\frac{89}{100}\right)^3,$$
so $c < \frac{89}{100}$; and for all $z \ge 6$, $z^2 \ge 36 > \left(\frac{33}{10}\right)^3 = 35.937$, so $z^{2/3} > \frac{33}{10}$ and therefore
$$X\bigl(\tfrac{1}{4}\bigr) \ge z\left(1 - \frac{c}{z^{2/3}}\right) > z\left(1 - \frac{89}{330}\right) = \frac{241}{330} z > 0.7303\,z.$$
Consequently, using $\pi > 3$, the difference between the trapezoid surplus and the penalty satisfies for all $z \ge 6$:
$$
\begin{aligned}
\frac{3 F(1/4) - z^2}{8} - \frac{z/\pi + 3/4}{4} &> \frac{3(241/330)^2 - 1}{8} z^2 - \frac{z/3 + 3/4}{4} \\
&= \frac{21781}{290400}(z - 6)^2 + \frac{59293}{72600}(z - 6) + \frac{97411}{48400} > 0
\end{aligned}
$$
(exceeding $2.0126$ at $z = 6$, while the 50-digit value of the true surplus vs penalty at $z = 6$ is $2.7796595 > 0.66496483$). Therefore
$$N_{N,<}(W_{3,\alpha}; z^2) > \frac{a}{2} I = \frac{a}{9\pi} z^3 = \frac{\alpha}{9\pi^2}\Lambda^{3/2} \qquad \text{for all } z \ge 6.$$

## Regime 2: Low frequencies ($0 < z \le 6$) {#sec.neumann-small}

Fix $\alpha \in (0, 2\pi]$ ($a = \alpha/\pi \in (0, 2]$) and $0 < z \le 6$. Extend the radial trial $R_\ell(r) := r^\ell$ used by Li [Li26c, Eqs. (5.64)-(5.65); Li26b, Eq. (5.18)] at positive integer degrees (yielding the same power-trial quotient $\ell(2\ell+3)$ on the ball) to every real angular order $\ell = \frac{k}{a} + n \ge 0$ (`radial_trial_quotient_identity` in Lean 4):

- At $\ell = 0$ ($k = 0, n = 0$), $R_0 \equiv 1$ is the constant eigenmode with $\mu_{0, 1}^N = 0 < z^2$ strictly for every $z > 0$ (kept separate from positive $\ell > 0$).
- For every real $\ell > 0$, $R_\ell \in H_{N,\mathrm{rad},\ell}^1$ has Rayleigh quotient
  $$\frac{Q_N^{(\ell)}(R_\ell)}{\|R_\ell\|_{\mathrm{rad}}^2} = \frac{\int_0^1 \bigl(r^2 (\ell r^{\ell-1})^2 + \ell(\ell + 1) r^{2\ell}\bigr)\,dr}{\int_0^1 r^{2\ell + 2}\,dr} = \frac{\ell(2\ell + 1)/(2\ell + 1)}{1/(2\ell + 3)} = \ell(2\ell + 3).$$
  By the Rayleigh-Ritz principle, $\mu_{\ell, 1}^N \le \ell(2\ell + 3)$. Moreover, strict inequality $\mu_{\ell, 1}^N < \ell(2\ell + 3)$ holds for every $\ell > 0$: if equality held, $R_\ell(r) = r^\ell$ would satisfy the weak Neumann identity and therefore $R_\ell'(1) = 0$, contradicting $R_\ell'(1) = \ell > 0$.

Define $L = L(z) > 0$ as the unique positive root of $L(2L + 3) = z^2$, namely $L(z) = \frac{-3 + \sqrt{9 + 8 z^2}}{4}$. For every angular pair $(k, n) \in \mathbb{Z}_{\ge 0}^2$ satisfying $\ell = \frac{k}{a} + n \le L(z)$ (equivalently $\nu = \ell + \frac{1}{2} \le L(z) + \frac{1}{2}$), the case $\ell = 0$ satisfies $\mu_{0,1}^N = 0 < z^2$ and every case $\ell > 0$ satisfies $\mu_{\ell, 1}^N < \ell(2\ell + 3) \le z^2$; hence every such pair contributes at least one Neumann eigenvalue strictly below $z^2$. Applying Lemma \ref{lem.angular}(b) at $y = L(z) + \frac{1}{2}$ gives
$$N_{N,<}(W_{3,\alpha}; z^2) \ge H_N\Bigl(L(z) + \tfrac{1}{2}\Bigr) \ge \frac{a}{2}\left(\Bigl(L(z) + \tfrac{1}{2}\Bigr)^2 - \frac{1}{4}\right) = \frac{a}{2} L(z)\bigl(L(z) + 1\bigr)$$
(note that the constant mode at $(k, n) = (0, 0)$ is already included inside $H_N(L(z) + \frac{1}{2})$, so no separate $+1$ term is added).

To compare $\frac{a}{2} L(L+1)$ with $\frac{a}{9\pi} z^3$, substitute $z = [L(2L+3)]^{1/2}$:
$$\frac{L(L + 1)}{z^3} = \frac{L + 1}{L^{1/2}(2L + 3)^{3/2}}.$$
Taking the logarithmic derivative in $L > 0$ yields
$$
\begin{aligned}
\frac{d}{dL}\left(\ln(L + 1) - \frac{1}{2}\ln L - \frac{3}{2}\ln(2L + 3)\right) &= \frac{2L(2L + 3) - (L + 1)(2L + 3) - 6L(L + 1)}{2L(L + 1)(2L + 3)} \\
&= -\frac{4L^2 + 5L + 3}{2L(L + 1)(2L + 3)} < 0
\end{aligned}
$$
(`small_z_deriv_numerator` in Lean 4). Hence $L \mapsto L(L+1)/z^3$ is strictly decreasing on $(0, \infty)$, and since $z \mapsto L(z)$ is strictly increasing on $(0, 6]$, the ratio attains its minimum on $(0, 6]$ at $z = 6$. At $z = 6$, $L(6)(2L(6) + 3) = 36 < \frac{18}{5}\bigl(2\cdot\frac{18}{5} + 3\bigr) = \frac{918}{25} = 36.72$, so $L(z) \le L(6) < \frac{18}{5}$ (`small_z_L_lt_18_5` in Lean 4). Using $\pi > 3$ and evaluating at $L = \frac{18}{5}$ (`neumann_small_z_bound` and `neumann_wedge_small_z_master` in Lean 4) gives
$$
\begin{aligned}
\left(\frac{L(z)(L(z) + 1)}{z^3}\right)^2 &> \frac{(18/5 + 1)^2}{(18/5)(2 \cdot 18/5 + 3)^3} \\
&= \frac{52900}{9550872} \approx 0.00553876 > \frac{4}{729} = \left(\frac{2}{27}\right)^2 > \left(\frac{2}{9\pi}\right)^2
\end{aligned}
$$
(at $z = 6$, the exact value is $L(6)(L(6)+1)/216 = 0.0750962454\ldots > \frac{2}{9\pi} = 0.0707355303\ldots$). Consequently, for every $z \in (0, 6]$ and every $\alpha \in (0, 2\pi]$,
$$N_{N,<}(W_{3,\alpha}; z^2) \ge \frac{a}{2} L(z)\bigl(L(z) + 1\bigr) > \frac{a}{9\pi} z^3 = \frac{\alpha}{9\pi^2} \Lambda^{3/2}.$$
Combining Regimes 1 and 2 with Lemma \ref{lem.counting}(b) completes the proof of Theorem \ref{thm.neumann}. $\square$

![All-frequency Dirichlet and strict Neumann Weyl ratios on three-dimensional solid spherical wedges. Panel (a) plots $N_D(W_{3,\alpha}; \Lambda)/N_{\mathrm{Weyl}}$ across $\Lambda \in (0, 300]$ for five opening angles $\alpha \in \{\pi/4, \pi/2, \pi, 3\pi/2, 2\pi\}$, all strictly below the dashed Weyl line $1.0$. Panel (b) plots $N_{N,<}(W_{3,\alpha}; \Lambda)/N_{\mathrm{Weyl}}$ across $\Lambda \in [10, 300]$ for $\alpha \in \{\pi/6, \pi/2, \pi, 3\pi/2, 2\pi\}$, all strictly above $1.0$ across both the low-frequency trial regime ($\Lambda \le 36$, $z \le 6$) and the trapezoid regime ($\Lambda \ge 36$).](figures/fig2_all_frequency_wedge_ratios.pdf){#fig.ratios}

<!-- audio-description
Two-panel vector plot of normalized eigenvalue counts versus spectral parameter Lambda up to 300. Panel (a) shows Dirichlet curves for alpha = pi/4, pi/2, pi, 3*pi/2, and 2*pi (slit ball), all staying strictly below the horizontal dashed line 1.0. Panel (b) shows strict Neumann curves for alpha = pi/6, pi/2, pi, 3*pi/2, and 2*pi (slit ball), all staying strictly above 1.0 with a vertical dotted marker at z = 6 (Lambda = 36).
-->

Figure \ref{fig.ratios} illustrates both theorems across $\Lambda \in (0, 300]$ for opening angles from narrow wedges to the slit ball $\alpha = 2\pi$.

| $\alpha$ | $a = \alpha/\pi$ | $N_D$ ($\le 5000$) | $\max(N_D/W)$ | $N_{N,<}$ ($\le 5000$) | $\min(N_{N,<}/W)$ |
|---|---:|---:|---:|---:|---:|
| $10^{-4}$ | $3.18\times 10^{-5}$ | $0$ | $0.000000^*$ | $644$ | $1617.979876$ |
| $0.01$ | $3.18\times 10^{-3}$ | $0$ | $0.000000^*$ | $644$ | $16.179799$ |
| $\pi/6$ | $1/6$ | $1{,}686$ | $0.814827$ | $2{,}519$ | $1.204345$ |
| $\pi/3$ | $1/3$ | $3{,}659$ | $0.884556$ | $4{,}700$ | $1.122870$ |
| $\pi/2$ | $1/2$ | $5{,}636$ | $0.908463$ | $6{,}884$ | $1.096205$ |
| $\pi$ | $1$ | $11{,}571$ | $0.932701$ | $13{,}438$ | $1.069593$ |
| $3\pi/2$ | $3/2$ | $17{,}525$ | $0.936991$ | $19{,}981$ | $1.065279$ |
| $2\pi - 10^{-4}$ | $2 - 3.18\times 10^{-5}$ | $23{,}465$ | $0.941291$ | $26{,}554$ | $1.061283$ |
| $2\pi$ | $2$ | $23{,}465$ | $0.941294$ | $26{,}554$ | $1.061267$ |

: Spherical Bessel boundary scan (`results/boundary_scan.txt`) across nine opening angles $\alpha \in [10^{-4}, 2\pi]$ and $\Lambda \in (0, 5000]$ ($W := N_{\mathrm{Weyl}}(W_{3,\alpha}; \Lambda)$; $1{,}629$ grid probes including the seam $\Lambda = 36$ and endpoint $\Lambda = 5000$, plus all $28{,}557$ Dirichlet and $33{,}566$ Neumann spectral jump points, zero violations within tolerances $10^{-8}$ and $10^{-11}$). $^*$For $\alpha \le 0.01$, all Dirichlet modes exceed $\Lambda = 5000$ ($\lambda_1^D > \pi^2/\alpha^2 > 9.8 \times 10^4$), whereas $N_{N,<}$ retains $644$ azimuthal $k = 0$, $n \ge 0$ radial modes including the constant mode at $\Lambda = 0$.

These numerical scans confirm the analytical bounds of Theorems \ref{thm.dirichlet} and \ref{thm.neumann} across all nine opening angles.

# Verification and scope {#sec.verify}

## Lean 4 formalization and independent cross-checks {#sec.lean}

Within our layered verification boundary, the ordered-field arithmetic, weak rational angular counting bounds ($H_D, H_N$), finite layer-cake swaps, conditional rational midpoint, trapezoid, and Robin comparison implications, rational $z \ge 6$ surplus algebra, and small-$z$ radial quotient identity, derivative numerator expression, and endpoint comparison are formalized over $\mathbb{Q}$ in the standalone zero-`sorry` Lean 4.36.0 library `lean/SphericalWedges/` (zero Mathlib dependencies, zero `native_decide`), built and verified via `lake build`, `lake env lean AxiomsCheck.lean`, and `lake env leanchecker SphericalWedges` (`results/lean_check.txt`, exit code 0). The rational parameters in the master assembly lemmas (`Assembly.lean`) substitute conditional rational hypotheses (including `hL_mono`, cube relations, and a rational proxy for $\pi$) rather than proving real monotonicity or evaluating at irrational $\pi$; real inputs, cardinality bijections from `Int.toNat`, the $(t - 1/2)^2$ strict sandwich, convexity of $F$, and ODE completeness remain prose. Every one of the 28 audited declarations depends solely on the standard axioms `[propext, Classical.choice, Quot.sound]`:

```{=latex}
\begingroup\sloppy
```

- `Basic.lean`: ordered-field prelude, cube monotonicity, rational floor (`ratFloor_le`, `lt_ratFloor_add_one`), and finite sums (`sumToRat`, `sumToNat`).
- `AngularCounting.lean`: `dirichlet_angular_bound` and `neumann_angular_bound` ($H_D \le \frac{a}{2}y^2$, $H_N \ge \frac{a}{2}(y^2 - \frac{1}{4})$ for all $a > 0, y \ge 0$ over $\mathbb{Q}$).
- `QuarterStep.lean`: `layer_cake_sum`, conditional `dirichlet_midpoint_sum_le`, `neumann_trapezoid_sum_ge`, and `robin_strict_comparison`, plus `neumann_large_z_surplus` ($z \ge 6$) and `neumann_small_z_bound` ($0 < z \le 6$).
- `Assembly.lean`: `angular_counting_master` and the conditional rational assembly wrappers `dirichlet_wedge_assembly`, `neumann_wedge_large_z_master`, and `neumann_wedge_small_z_master`.

```{=latex}
\endgroup
```

Independently of Lean, `code/verify_wedges.py` checks: `--exact` (`results/verify_wedges.txt`, $1{,}736$ distinct exact $(a, y)$ angular pairs over $1{,}792$ grid visits, $z \ge 6$ quadratic surplus, $L = 18/5$ small-$z$ endpoint, `-O` refusal guard); `--mpmath` (`results/mpmath_crosscheck.txt`, 50-digit checks across five orders $\nu \in \{0.5, 1.0, 1.5, 3.5, 10.5\}$ of $I = 2z^3/(9\pi)$, quarter-step sums, FLPS bounds, and Robin monotonicity); `--scan` (`results/boundary_scan.txt`, $1{,}629$ grid probes including seam $\Lambda = 36$ and $62{,}123$ Bessel jump points across $\alpha \in [10^{-4}, 2\pi]$ and $\Lambda \in (0, 5000]$, zero violations); and `--sabotage` (`results/verify_sabotage.txt`, positive controls plus 6 single-target sabotage checks: 4 exact rational and 2 spectral/slit checks).

The analytic continuum bridges (form-domain separation, radial completeness, Gegenbauer completeness, Bessel zero phase bounds [FLPS23, Proposition 3.1], convexity of $F$, real logarithm monotonicity, and the integral bound on $\arccos(\nu/z)$) are proved in prose in Sections \ref{sec.setup} through \ref{sec.neumann-proof} and inventoried in `PROVENANCE.md`.

## Scope and boundaries {#sec.scope}

Theorems \ref{thm.dirichlet} and \ref{thm.neumann} apply to three-dimensional solid spherical wedges $W_{3,\alpha} \subset B^3$ across all opening angles $\alpha \in (0, 2\pi]$ under pure Dirichlet or pure Neumann boundary conditions (with independent conditions on the two meridian cut faces at $\alpha = 2\pi$). Robin boundary conditions on the meridian faces or spherical cap, polyhedral cones or multi-angle spherical sectors, and higher-dimensional solid spherical wedges $W_{d,\alpha} \subset B^d$ ($d \ge 4$) lie outside the scope of the present paper.

# Code and data availability {#sec.data}

The code and data are archived at https://github.com/mik-tf/solid-spherical-wedges-3d-polya-all-frequency (DOI: 10.5281/zenodo.25774934). Verification scripts (`code/verify_wedges.py`), figure scripts (`figures/make_figures.py`), Lean 4.36.0 sources (`lean/`), archived check outputs (`results/`), and the plain-language companion (`intro/intro.md`) accompany this manuscript.

# Acknowledgements {#sec.ack}

We are grateful to N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, whose foundational Bessel-phase framework [FLPS23; FLPS26; FLPS26b], Y. Li's ball and spherical-shell layer-cake, integrated $\arccos$, radial-trial, and Robin comparisons [Li26a; Li26b; Li26c], G. Dai and Y. Sun [DS26], and P. Freitas, J. Mao, I. Salavessa, J. S. Dowker, M. Bakr, and S. Amari [Dow11; FMS25; FS26; BA25] informed this spectral geometry work, and to George Pólya's classical conjecture [Pol54; Pol61].

# Use of AI {#sec.ai}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, Lean 4 formalization, plotting, verification scripts and independent cross-family review.

# References {#sec.references}

- **[BA25]** M. Bakr, S. Amari, *Quantum Mechanics in a Spherical Wedge: Complete Solution and Implications for Angular Momentum Theory*, arXiv:2512.17558 (2025).
- **[Bau26]** M. Baur, *Exact eigenvalue counts for the disk*, arXiv:2611.38739 (2026).
- **[Dow11]** J. S. Dowker, *Spherical Casimir pistons*, Class. Quantum Grav. **28** (2011), 155018, doi:10.1088/0264-9381/28/15/155018, arXiv:1102.1946.
- **[DS26]** G. Dai, Y. Sun, *Pólya's conjecture for Neumann eigenvalues of annuli*, arXiv:2610.05146 (2026).
- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), no. 1, 129-169, doi:10.1007/s00222-023-01198-1, arXiv:2203.07696.
- **[FLPS26]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Dirichlet eigenvalues of annuli*, J. London Math. Soc. (2026), doi:10.1112/jlms.70425, arXiv:2505.21737.
- **[FLPS26b]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for higher-dimensional Neumann balls*, arXiv:2607.29305 (2026).
- **[FMS25]** P. Freitas, J. Mao, I. Salavessa, *Pólya-type inequalities on spheres and hemispheres*, Ann. Inst. Fourier (Grenoble) **75** (2025), no. 3, 979-1051, doi:10.5802/aif.3657, arXiv:2204.07277.
- **[FS26]** P. Freitas, I. Salavessa, *Spherical n-lunes: billiards and eigenvalues*, arXiv:2608.09557 (2026).
- **[Goe26]** D. Goel, *Pólya's (1954) Drum Conjecture Holds for Every Solid Stacked from Round Disks, Including Every 3D Ellipsoid*, doi:10.5281/zenodo.25678648 (2026).
- **[Li26a]** Y. Li, *Pólya's conjecture for Dirichlet eigenvalues of spherical shells and Aharonov-Bohm annuli*, arXiv:2610.27707 (2026).
- **[Li26b]** Y. Li, *Pólya's conjecture for Neumann eigenvalues of spherical shells*, arXiv:2610.31464 (2026).
- **[Li26c]** Y. Li, *Pólya's Conjecture for the Neumann Eigenvalues on Euclidean Balls*, arXiv:2607.25958 (2026).
- **[Per26a]** M. Perreault, *The Sharp Pólya Radius for Geodesic Caps: Dirichlet and Neumann on the Two-Sphere, Dirichlet on the Three-Sphere*, doi:10.5281/zenodo.25571429 (2026).
- **[Per26b]** M. Perreault, *Sharp Neumann Pólya Radii, Equatorial Trapping, and Dimensional Phase Transitions on Geodesic Spherical Caps*, doi:10.5281/zenodo.25645555 (2026).
- **[Per26c]** M. Perreault, *Continuous-Angle Spherical Lune Pólya Classification Through Dimension 15 and Universal Neumann Pólya*, preprint manuscript (2026).
- **[Pol54]** G. Pólya, *Mathematics and Plausible Reasoning*, Vol. I-II, Princeton University Press, 1954.
- **[Pol61]** G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419-433, doi:10.1112/plms/s3-11.1.419.
