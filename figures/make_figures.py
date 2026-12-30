"""Publication-grade vector PDF figures for:
All-Frequency Dirichlet and Neumann Polya Conjecture for All Three-Dimensional
Solid Spherical Wedges.
"""
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np
from scipy.optimize import brentq
from scipy.special import jv

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Latin Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "xtick.labelsize": 10.0,
    "ytick.labelsize": 10.0,
    "legend.fontsize": 9.0,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.8,
})

BLUE = "#0072B2"
VERMILION = "#D55E00"
GREEN = "#009E73"
ORANGE = "#E69F00"
PURPLE = "#CC79A7"
DARK = "#222222"
GRAY = "#777777"


def H_D(a, y):
    if y < 0.5:
        return 0
    L = y - 0.5
    p = int(math.floor(L + 1e-12))
    return sum(int(math.floor(a * (L - n) + 1e-12)) for n in range(p + 1))


def H_N(a, y):
    if y < 0.5:
        return 0
    L = y - 0.5
    p = int(math.floor(L + 1e-12))
    return sum(int(math.floor(a * (L - n) + 1e-12)) + 1 for n in range(p + 1))


def G_fn(v, z):
    if v >= z:
        return 0.0
    return (math.sqrt(z * z - v * v) - v * math.acos(v / z)) / math.pi


def X_fn(t, z):
    if t <= 0.0:
        return z
    if t >= z / math.pi:
        return 0.0
    return brentq(lambda v: G_fn(v, z) - t, 0.0, z, xtol=1e-12)


def enumerate_zeros(alpha, lam_max):
    a = alpha / math.pi
    z_max = math.sqrt(lam_max)
    d_zeros, n_zeros = [], []

    def bessel_d(nu, z_lim):
        z_lo = max(0.05, nu)
        if z_lo >= z_lim:
            return []
        n_pts = max(8, int(math.ceil((z_lim - z_lo) / 0.25)) + 1)
        grid = np.linspace(z_lo, z_lim, n_pts)
        vals = jv(nu, grid)
        roots = []
        for i in range(len(grid) - 1):
            if vals[i] == 0.0:
                roots.append(float(grid[i]))
            elif vals[i] * vals[i + 1] < 0.0:
                roots.append(brentq(lambda z: jv(nu, z), grid[i], grid[i + 1], xtol=1e-11))
        if vals[-1] == 0.0:
            roots.append(float(grid[-1]))
        return roots

    k = 1
    while k / a + 0.5 < z_max:
        m = k / a
        n = 0
        while m + n + 0.5 < z_max:
            d_zeros.extend(bessel_d(m + n + 0.5, z_max))
            n += 1
        k += 1

    k = 0
    while True:
        m = k / a
        if m * (m + 1.0) >= z_max * z_max:
            break
        n = 0
        while True:
            ell = m + n
            if ell * (ell + 1.0) >= z_max * z_max:
                break
            nu = ell + 0.5
            if ell == 0.0:
                n_zeros.append(0.0)
                n_zeros.extend(bessel_d(1.5, z_max))
            else:
                d_list = bessel_d(nu, z_max)
                fn = lambda z, ell=ell, nu=nu: ell * jv(nu, z) - z * jv(nu + 1.0, z)
                pts = [math.sqrt(ell * (ell + 1.0)) + 1e-10] + d_list + [z_max]
                for idx in range(len(pts) - 1):
                    a_pt = pts[idx] + (1e-10 if idx > 0 else 0.0)
                    b_pt = pts[idx + 1] - (1e-10 if idx + 1 < len(pts) - 1 else 0.0)
                    if a_pt < b_pt and fn(a_pt) * fn(b_pt) <= 0.0:
                        n_zeros.append(brentq(fn, a_pt, b_pt, xtol=1e-11))
            n += 1
        k += 1

    return sorted(z * z for z in d_zeros), sorted(z * z for z in n_zeros)


def make_fig1(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.5), dpi=300)
    fig.subplots_adjust(wspace=0.28, left=0.075, right=0.97, top=0.88, bottom=0.14)

    # Panel (a): Uniform angular counting ratios
    ys = np.linspace(0.75, 10.0, 260)
    ax1.axhline(1.0, color=DARK, linestyle="--", linewidth=1.2, zorder=2)
    ax1.axhspan(0.0, 1.0, color=BLUE, alpha=0.05)
    ax1.axhspan(1.0, 2.2, color=GREEN, alpha=0.05)

    for a, col, lbl in [
        (0.25, BLUE, r"$a = 1/4$ ($\alpha = \pi/4$)"),
        (1.0, VERMILION, r"$a = 1$ ($\alpha = \pi$)"),
        (2.0, GREEN, r"$a = 2$ ($\alpha = 2\pi$)"),
    ]:
        hd_rat = [H_D(a, y) / (0.5 * a * y * y) for y in ys]
        hn_rat = [min(2.15, H_N(a, y) / (0.5 * a * (y * y - 0.25))) for y in ys]
        ax1.plot(ys, hd_rat, color=col, linewidth=1.5, linestyle="-", label=lbl)
        ax1.plot(ys, hn_rat, color=col, linewidth=1.4, linestyle=":")

    ax1.text(1.4, 0.10, r"Dirichlet: $H_D(y)/(\frac{a}{2}y^2) \leq 1$" + "\n(solid curves)",
             fontsize=8.8, color=BLUE, bbox=dict(boxstyle="round,pad=0.28", facecolor="white", alpha=0.94, edgecolor="#cccccc"))
    ax1.text(6.65, 1.79, r"Neumann: $H_N(y)/(\frac{a}{2}(y^2 - \frac{1}{4})) \geq 1$" + "\n(dotted curves, clipped at $2.15$)",
             fontsize=8.3, color=GREEN, zorder=6, bbox=dict(boxstyle="round,pad=0.28", facecolor="white", alpha=0.96, edgecolor="#cccccc"))

    ax1.set_xlim(0.75, 10.0)
    ax1.set_ylim(0.0, 2.2)
    ax1.set_xlabel("Cutoff $y$")
    ax1.set_ylabel("Normalized angular count")
    ax1.set_title("(a) Uniform angular bounds across $a = \\alpha/\\pi$")
    ax1.grid(True, linestyle=":", alpha=0.4)
    ax1.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#cccccc")

    # Panel (b): Quarter-step convex trapezoid at z = 10
    z = 10.0
    t_max = z / math.pi
    ts = np.linspace(0.0, t_max, 300)
    Fs = [(X_fn(t, z) ** 2) / (z ** 2) for t in ts]
    ax2.plot(ts, Fs, color=DARK, linewidth=2.0, label=r"$F(t)/z^2 = (X(t)/z)^2$", zorder=4)
    ax2.fill_between(ts, 0.0, Fs, color=BLUE, alpha=0.08)

    # Quarter-step nodes j + 1/4 (Neumann) and j + 3/4 (Dirichlet)
    j_n = [j + 0.25 for j in range(4) if j + 0.25 <= t_max]
    f_n = [(X_fn(t, z) ** 2) / (z ** 2) for t in j_n]
    j_d = [j + 0.75 for j in range(4) if j + 0.75 <= t_max]
    f_d = [(X_fn(t, z) ** 2) / (z ** 2) for t in j_d]

    # Plot trapezoid chords on [0, 0.25] and [0.25, 1.25], [1.25, 2.25], [2.25, 3.25]
    trap_t = [0.0] + [j + 0.25 for j in range(4)]
    trap_f = [(X_fn(t, z) ** 2) / (z ** 2) for t in trap_t]
    ax2.plot(trap_t, trap_f, color=GREEN, linestyle="--", linewidth=1.4, label=r"Neumann trapezoid ($t = j + 1/4$)", zorder=3)
    ax2.scatter(j_n, f_n, color=GREEN, s=42, zorder=5)

    # Plot Dirichlet midpoint bars [j+0.25, j+1.25]
    for idx, (tj, fj) in enumerate(zip(j_d, f_d)):
        rect = patches.Rectangle((tj - 0.5, 0.0), 1.0, fj, linewidth=1.0,
                                 edgecolor=VERMILION, facecolor=VERMILION, alpha=0.14,
                                 label=r"Dirichlet midpoint ($t = j + 3/4$)" if idx == 0 else None)
        ax2.add_patch(rect)
    ax2.scatter(j_d, f_d, color=VERMILION, marker="s", s=38, zorder=5)

    ax2.annotate(
        r"$t = 1/4$: $X(1/4)/z \approx 0.8105$",
        xy=(0.25, f_n[0]),
        xytext=(0.75, 0.62),
        fontsize=9.0,
        color=GREEN,
        arrowprops=dict(arrowstyle="->", color=GREEN, lw=1.1),
    )

    ax2.set_xlim(0.0, t_max + 0.25)
    ax2.set_ylim(0.0, 1.08)
    ax2.set_xlabel(r"Phase variable $t$ ($z = 10$, $z/\pi \approx 3.183$)")
    ax2.set_ylabel(r"Normalized inverse square $F(t)/z^2$")
    ax2.set_title("(b) Quarter-step convex midpoint and trapezoid bounds")
    ax2.grid(True, linestyle=":", alpha=0.4)
    ax2.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#cccccc")

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig2(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.5), dpi=300)
    fig.subplots_adjust(wspace=0.26, left=0.075, right=0.97, top=0.88, bottom=0.14)

    lam_max = 300.0
    # Panel (a): Dirichlet normalized eigenvalue counts vs Lambda
    ax1.axhline(1.0, color=DARK, linestyle="--", linewidth=1.2)
    ax1.axhspan(0.0, 1.0, color=BLUE, alpha=0.05)

    configs_d = [
        (math.pi / 4.0, ORANGE, r"$\alpha = \pi/4$"),
        (math.pi / 2.0, PURPLE, r"$\alpha = \pi/2$"),
        (math.pi, BLUE, r"$\alpha = \pi$ (hemiball)"),
        (1.5 * math.pi, GREEN, r"$\alpha = 3\pi/2$"),
        (2.0 * math.pi, VERMILION, r"$\alpha = 2\pi$ (slit ball)"),
    ]
    lam_grid = np.linspace(4.0, lam_max, 500)
    import bisect
    for alpha, col, lbl in configs_d:
        d_lams, _ = enumerate_zeros(alpha, lam_max)
        W = lambda l: (alpha / (9.0 * math.pi ** 2)) * (l ** 1.5)
        ratios = [bisect.bisect_right(d_lams, l) / W(l) for l in lam_grid]
        ax1.plot(lam_grid, ratios, color=col, linewidth=1.4, label=lbl)

    ax1.set_xlim(0.0, lam_max)
    ax1.set_ylim(0.0, 1.12)
    ax1.set_xlabel(r"Spectral parameter $\Lambda$")
    ax1.set_ylabel(r"Dirichlet ratio $N_D(W_{3,\alpha};\Lambda) / N_{\mathrm{Weyl}}$")
    ax1.set_title(r"(a) Dirichlet Pólya across $\alpha \in (0, 2\pi]$")
    ax1.grid(True, linestyle=":", alpha=0.4)
    ax1.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cccccc")

    # Panel (b): Strict Neumann normalized counts vs Lambda
    ax2.axhline(1.0, color=DARK, linestyle="--", linewidth=1.2)
    ax2.axhspan(1.0, 2.8, color=GREEN, alpha=0.05)

    configs_n = [
        (math.pi / 6.0, ORANGE, r"$\alpha = \pi/6$"),
        (math.pi / 2.0, PURPLE, r"$\alpha = \pi/2$"),
        (math.pi, BLUE, r"$\alpha = \pi$ (hemiball)"),
        (1.5 * math.pi, GREEN, r"$\alpha = 3\pi/2$"),
        (2.0 * math.pi, VERMILION, r"$\alpha = 2\pi$ (slit ball)"),
    ]
    lam_grid_n = np.linspace(10.0, lam_max, 500)
    for alpha, col, lbl in configs_n:
        _, n_lams = enumerate_zeros(alpha, lam_max)
        W = lambda l: (alpha / (9.0 * math.pi ** 2)) * (l ** 1.5)
        ratios = [bisect.bisect_left(n_lams, l - 1e-11) / W(l) for l in lam_grid_n]
        ax2.plot(lam_grid_n, ratios, color=col, linewidth=1.4, label=lbl)

    ax2.axvline(36.0, color=GRAY, linestyle=":", linewidth=1.1)
    ax2.annotate(r"$z = 6$ ($\Lambda = 36$)", xy=(36.0, 1.06), xytext=(55.0, 1.05),
                 fontsize=9.0, color=DARK, arrowprops=dict(arrowstyle="->", color=DARK, lw=1.0))

    ax2.set_xlim(0.0, lam_max)
    ax2.set_ylim(0.9, 2.8)
    ax2.set_xlabel(r"Spectral parameter $\Lambda$")
    ax2.set_ylabel(r"Neumann ratio $N_{N,<}(W_{3,\alpha};\Lambda) / N_{\mathrm{Weyl}}$")
    ax2.set_title(r"(b) Strict Neumann Pólya across $\alpha \in (0, 2\pi]$")
    ax2.grid(True, linestyle=":", alpha=0.4)
    ax2.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cccccc")

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_intro_fig(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), dpi=300)
    fig.subplots_adjust(wspace=0.25, left=0.05, right=0.97, top=0.88, bottom=0.14)

    # Panel (a): 3D Solid Spherical Wedge geometry sketch
    ax1.set_aspect("equal")
    ax1.axis("off")

    # Outer ball outline
    circle = patches.Circle((0, 0), 1.0, fill=True, facecolor="#f4f6f9", edgecolor=GRAY, linewidth=1.3)
    ax1.add_patch(circle)

    # Equator ellipse (dashed back, solid front)
    th = np.linspace(0, np.pi, 100)
    ax1.plot(np.cos(th), 0.28 * np.sin(th), color=GRAY, linestyle="--", linewidth=0.9)
    ax1.plot(np.cos(th), -0.28 * np.sin(th), color=GRAY, linestyle="-", linewidth=1.0)

    # Wedge faces: phi = -35 deg (front left) and phi = +40 deg (front right) projected
    # Face 1 at phi1 = -0.55 rad, Face 2 at phi2 = +0.55 rad
    p1 = (-0.55, -0.23)
    p2 = (0.72, -0.19)
    t_arc = np.linspace(-np.pi / 2, np.pi / 2, 120)
    # Meridian 1
    m1_x = p1[0] * np.cos(t_arc)
    m1_y = np.sin(t_arc) + p1[1] * np.cos(t_arc)
    # Meridian 2
    m2_x = p2[0] * np.cos(t_arc)
    m2_y = np.sin(t_arc) + p2[1] * np.cos(t_arc)

    # Shade wedge interior between axis and two meridians
    poly1_x = np.concatenate([[0.0], m1_x, [0.0]])
    poly1_y = np.concatenate([[-1.0], m1_y, [1.0]])
    ax1.fill(poly1_x, poly1_y, color=BLUE, alpha=0.14)
    poly2_x = np.concatenate([[0.0], m2_x, [0.0]])
    poly2_y = np.concatenate([[-1.0], m2_y, [1.0]])
    ax1.fill(poly2_x, poly2_y, color=BLUE, alpha=0.22)

    # Outer spherical cap arc between equatorial endpoints of m1 and m2
    ang1 = math.atan2(p1[1], p1[0])
    ang2 = math.atan2(p2[1], p2[0])
    # Axis line (polar hinge)
    ax1.plot([0, 0], [-1.06, 1.06], color=DARK, linewidth=1.8)
    ax1.plot(m1_x, m1_y, color=BLUE, linewidth=1.8)
    ax1.plot(m2_x, m2_y, color=BLUE, linewidth=1.8)
    ax1.plot([0, p1[0]], [0, p1[1]], color=BLUE, linewidth=1.2, linestyle="-")
    ax1.plot([0, p2[0]], [0, p2[1]], color=BLUE, linewidth=1.2, linestyle="-")

    # Opening angle arc alpha around origin on equator plane
    arc_x = 0.34 * np.linspace(-0.55, 0.72, 40)
    arc_y = -0.14 - 0.04 * np.cos(np.linspace(-1.2, 1.2, 40))
    ax1.plot(arc_x, arc_y, color=VERMILION, linewidth=2.0)
    ax1.text(0.10, -0.26, r"$\alpha$", color=VERMILION, fontsize=12.5, fontweight="bold", ha="center")

    ax1.scatter([0, 0], [1.0, -1.0], color=DARK, s=28, zorder=5)
    ax1.text(0.06, 1.06, "North pole", fontsize=9.5, color=DARK, va="bottom")
    ax1.text(0.06, -1.08, "South pole", fontsize=9.5, color=DARK, va="top")
    ax1.text(0.32, 0.36, r"$W_{3,\alpha}$", fontsize=12.0, color=BLUE, fontweight="bold")
    ax1.text(-0.62, 0.62, r"$\phi = 0$", fontsize=9.5, color=BLUE)
    ax1.text(0.56, 0.62, r"$\phi = \alpha$", fontsize=9.5, color=BLUE)
    ax1.set_xlim(-1.25, 1.25)
    ax1.set_ylim(-1.25, 1.25)
    ax1.set_title(r"(a) Solid spherical wedge $W_{3,\alpha} \subset B^3$")

    # Panel (b): Summary of max(N_D/W) and min(N_{N,<}/W) vs alpha/pi across Lambda in (0, 5000]
    ratios_a = [0.1, 1/6, 1/3, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0]
    d_maxs, n_mins = [], []
    for a in ratios_a:
        alpha = a * math.pi
        d_lams, n_lams = enumerate_zeros(alpha, 5000.0)
        W = lambda l: (alpha / (9.0 * math.pi ** 2)) * (l ** 1.5)
        d_max = 0.0
        idx = 0
        while idx < len(d_lams):
            lam = d_lams[idx]
            j = idx + 1
            while j < len(d_lams) and abs(d_lams[j] - lam) < 1e-8:
                j += 1
            d_max = max(d_max, j / W(lam))
            idx = j
        n_min = 1e9
        idx = 0
        while idx < len(n_lams):
            lam = n_lams[idx]
            if lam > 1e-9:
                n_min = min(n_min, idx / W(lam))
            j = idx + 1
            while j < len(n_lams) and abs(n_lams[j] - lam) < 1e-8:
                j += 1
            idx = j
        import bisect
        n_min = min(n_min, bisect.bisect_left(n_lams, 5000.0 - 1e-12) / W(5000.0))
        d_maxs.append(d_max)
        n_mins.append(n_min)

    ax2.axhline(1.0, color=DARK, linestyle="--", linewidth=1.2, label="Weyl benchmark (ratio $= 1$)")
    ax2.axhspan(0.0, 1.0, color=BLUE, alpha=0.05)
    ax2.axhspan(1.0, 1.65, color=GREEN, alpha=0.05)
    ax2.plot(ratios_a, d_maxs, "o-", color=BLUE, markersize=5, label=r"Dirichlet $\sup_\Lambda N_D/N_{\mathrm{Weyl}} \leq 1$")
    ax2.plot(ratios_a, n_mins, "s-", color=GREEN, markersize=5, label=r"Neumann $\inf_\Lambda N_{N,<}/N_{\mathrm{Weyl}} \geq 1$")

    ax2.annotate(
        f"Slit ball $\\alpha=2\\pi$:\n$N_D/W \\leq {d_maxs[-1]:.3f}$",
        xy=(2.0, d_maxs[-1]),
        xytext=(1.42, 0.71),
        fontsize=9.0,
        color=BLUE,
        arrowprops=dict(arrowstyle="->", color=BLUE, lw=1.0),
    )
    ax2.annotate(
        f"Slit ball $\\alpha=2\\pi$:\n$N_{{N,<}}/W \\geq {n_mins[-1]:.3f}$",
        xy=(2.0, n_mins[-1]),
        xytext=(1.35, 1.25),
        fontsize=9.0,
        color=GREEN,
        arrowprops=dict(arrowstyle="->", color=GREEN, lw=1.0),
    )

    ax2.set_xlim(0.0, 2.08)
    ax2.set_ylim(0.55, 1.55)
    ax2.set_xlabel(r"Opening angle ratio $\alpha / \pi$")
    ax2.set_ylabel(r"Extremal normalized count ($\Lambda \leq 5000$)")
    ax2.set_title(r"(b) All-angle extremal Weyl ratios ($\alpha \in (0, 2\pi]$)")
    ax2.grid(True, linestyle=":", alpha=0.4)
    ax2.legend(loc="lower left", bbox_to_anchor=(0.14, 0.02), frameon=True, facecolor="white", framealpha=0.94, edgecolor="#cccccc")

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    make_fig1(root / "figures" / "fig1_angular_bounds_and_quarter_step.pdf")
    make_fig2(root / "figures" / "fig2_all_frequency_wedge_ratios.pdf")
    make_intro_fig(root / "intro" / "figures" / "fig1_wedge_geometry_and_ratios.pdf")
    print("Generated all 3 vector PDF figures cleanly.")
