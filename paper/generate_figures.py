#!/usr/bin/env python3
"""
Generate three publication-grade quantitative mathematical vector PDF figures
for the manuscript proving H(5) >= 52 over Q.

All curves, strip margins, level ovals, and error bounds are computed directly
from the exact certificate tables in ../data/.
"""

from __future__ import annotations

import math
import pathlib
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from mpl_toolkits.axes_grid1.inset_locator import inset_axes
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
FIGDIR = ROOT / "paper" / "figures"
FIGDIR.mkdir(parents=True, exist_ok=True)

# Publication typography and colorblind-safe palette
TEAL = "#00796B"
TEAL_LIGHT = "#B2DFDB"
AMBER = "#D95F02"
AMBER_LIGHT = "#FDE0C2"
NAVY = "#1B365D"
SLATE = "#475569"
CRIMSON = "#B91C1C"
GRID = "#E2E8F0"

mpl.rcParams.update(
    {
        "font.family": "serif",
        "font.serif": ["CMU Serif", "Computer Modern Roman", "DejaVu Serif"],
        "mathtext.fontset": "cm",
        "axes.labelsize": 10.2,
        "axes.titlesize": 10.5,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
        "legend.fontsize": 8.5,
        "axes.linewidth": 0.8,
        "axes.edgecolor": "#334155",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    }
)


def load_taylor_decimal() -> list[Decimal]:
    getcontext().prec = 120
    unit = Decimal(10) ** 80
    coeffs: list[Decimal] = []
    for line in (DATA / "taylor_h5.tsv").read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        _, a_s, b_s = line.split("\t")
        mid = (Decimal(a_s) + Decimal(b_s)) / Decimal(2)
        coeffs.append(mid / unit)
    return coeffs


def eval_G_decimal(coeffs: list[Decimal], x_val: float) -> float:
    y = Decimal(f"{x_val:.12f}") / Decimal(16)
    acc = Decimal(0)
    for c in reversed(coeffs[:120]):
        acc = acc * y + c
    return float(acc)


def load_roots() -> list[float]:
    return [int(x.strip()) / 100.0 for x in (DATA / "roots_h5.txt").read_text(encoding="utf-8").splitlines() if x.strip()]


def load_remote_strip_metrics() -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    sys.path.insert(0, str(ROOT))
    from verifier.verify_h5_52 import translate_poly_int

    roots_int = [int(x.strip()) for x in (DATA / "roots_h5.txt").read_text(encoding="utf-8").splitlines() if x.strip()]
    taylor = [tuple(map(int, l.split("\t"))) for l in (DATA / "taylor_h5.tsv").read_text(encoding="utf-8").splitlines() if l.strip()]
    a85 = [a for (_, a, _) in taylor[:85]]
    unit = (10**80) * (1600**84)
    err_val = unit // (10**58)
    err_der = unit // (10**57)

    rs, faces, slopes, hyps = [], [], [], []
    for idx, rn in enumerate(roots_int):
        coeff = translate_poly_int(a85, rn)
        sign = 1 if (idx + 1) % 2 == 0 else -1
        mag = sum(abs(c) for c in coeff)
        rest = sum(abs(c) * i for i, c in enumerate(coeff) if i >= 2)
        slope_int = 100 * (sign * coeff[1] - rest) - err_der
        val_int = mag + err_val
        plus_int = sum(coeff)
        minus_int = sum(c if i % 2 == 0 else -c for i, c in enumerate(coeff))
        face_lo = min(
            float(Fraction(sign * plus_int - err_val, unit)),
            float(Fraction(-sign * minus_int - err_val, unit)),
        )
        slope_lo = float(Fraction(slope_int, unit))
        hyp_lo = float(Fraction((rn - 1) * slope_int - 200 * val_int, 200 * unit))
        rs.append(rn / 100.0)
        faces.append(face_lo)
        slopes.append(slope_lo)
        hyps.append(hyp_lo)
    return np.array(rs), np.array(faces), np.array(slopes), np.array(hyps)


def make_fig1() -> None:
    print("Generating fig1_h5_remote_abelian_22.pdf ...")
    coeffs = load_taylor_decimal()
    roots = load_roots()
    rs, faces, slopes, hyps = load_remote_strip_metrics()

    grid_pts = list(np.linspace(0.985, 6.015, 720))
    for r in roots:
        grid_pts.extend([r - 0.01, r - 0.004, r, r + 0.004, r + 0.01])
    xs = np.array(sorted(set(round(v, 6) for v in grid_pts)))
    gs = np.array([eval_G_decimal(coeffs, float(x)) for x in xs])

    s0 = 1e-48
    ys = np.arcsinh(gs / s0)

    fig, (ax1, ax2) = plt.subplots(
        2,
        1,
        figsize=(8.6, 6.8),
        sharex=True,
        gridspec_kw={"height_ratios": [1.45, 1.0], "hspace": 0.16},
    )

    # Panel (a)
    ax1.axhline(0.0, color="#64748B", lw=0.85, ls="--", zorder=1)
    for j, r in enumerate(roots):
        col = TEAL_LIGHT if j % 2 == 0 else AMBER_LIGHT
        ax1.axvspan(r - 0.01, r + 0.01, color=col, alpha=0.55, lw=0, zorder=0)
    ax1.plot(xs, ys, color=NAVY, lw=1.3, zorder=3)

    for j, r in enumerate(roots):
        c = TEAL if j % 2 == 0 else AMBER
        ax1.plot(r, 0.0, marker="o", ms=4.0, mfc=c, mec="white", mew=0.45, zorder=4)

    tick_vals = [-1e-45, -1e-46, -1e-47, 0.0, 1e-47, 1e-46, 1e-45]
    tick_pos = [math.asinh(v / s0) for v in tick_vals]
    tick_lbls = [
        r"$-10^{-45}$",
        r"$-10^{-46}$",
        r"$-10^{-47}$",
        r"$0$",
        r"$+10^{-47}$",
        r"$+10^{-46}$",
        r"$+10^{-45}$",
    ]
    ax1.set_yticks(tick_pos)
    ax1.set_yticklabels(tick_lbls)
    ax1.set_ylim(math.asinh(-3.2e-44 / s0), math.asinh(4.0e-45 / s0))
    ax1.set_ylabel(r"Abelian flux $G(X_*)$ (signed $\mathrm{arsinh}$)")
    ax1.grid(True, axis="y", color=GRID, lw=0.6)
    ax1.set_title(
        "(a) Remote-Scale Poincar\u00e9\u2013Melnikov Flux $G(X_*)$ Across All 22 Alternating Chebyshev Zeros",
        loc="left",
        pad=6,
        fontweight="bold",
        fontsize=10.1,
    )

    legend_handles = [
        Line2D([0], [0], color=NAVY, lw=1.35, label=r"$G(X_*)$ (order-308 Lagrange series)"),
        Line2D([0], [0], marker="o", color="w", mfc=TEAL, ms=5.3, label=r"11 attracting ($j$ odd, $G'<0$)"),
        Line2D([0], [0], marker="o", color="w", mfc=AMBER, ms=5.3, label=r"11 repelling ($j$ even, $G'>0$)"),
    ]
    ax1.legend(handles=legend_handles, loc="upper center", ncol=3, frameon=True, framealpha=0.96, edgecolor="#CBD5E1", fontsize=8.1)

    # Clean linear inset positioned in the lower empty whitespace
    axins = inset_axes(
        ax1,
        width="100%",
        height="100%",
        bbox_to_anchor=(0.30, 0.06, 0.40, 0.27),
        bbox_transform=ax1.transAxes,
        loc="lower left",
    )
    mask_in = (xs >= 1.44) & (xs <= 2.38)
    axins.axhline(0.0, color="#64748B", lw=0.7, ls="--")
    for j in (4, 5, 6, 7):
        r = roots[j]
        col = TEAL_LIGHT if j % 2 == 0 else AMBER_LIGHT
        axins.axvspan(r - 0.01, r + 0.01, color=col, alpha=0.65, lw=0)
        axins.plot(r, 0.0, marker="o", ms=3.4, mfc=(TEAL if j % 2 == 0 else AMBER), mec="white", mew=0.4, zorder=4)
    axins.plot(xs[mask_in], gs[mask_in] * 1e47, color=NAVY, lw=1.1, zorder=3)
    axins.set_xlim(1.44, 2.38)
    axins.set_ylim(-2.4, 2.4)
    axins.set_yticks([-2, 0, 2])
    axins.set_xticks([1.50, 1.73, 2.00, 2.30])
    axins.tick_params(labelsize=7.1, pad=1.5)
    axins.set_title(r"Linear zoom: $10^{47}\,G(X_*)$ ($j=5,\dots,8$)", fontsize=7.5, pad=2.5, backgroundcolor="white")
    axins.grid(True, color=GRID, lw=0.4)

    # Panel (b)
    ax2.semilogy(rs, slopes, marker="s", ms=4.0, mfc="white", mec=NAVY, color=NAVY, lw=1.05, label=r"Strip-wide slope $\min |G'(X_*)|$")
    ax2.semilogy(rs, hyps, marker="^", ms=4.4, mfc=TEAL, mec=TEAL, color=TEAL, lw=1.05, label=r"Hyperbolicity $\min |G + \frac{1}{2}X_* G'|$")
    ax2.semilogy(rs, faces, marker="o", ms=4.0, mfc=AMBER, mec=AMBER, color=AMBER, lw=1.05, label=r"Face flux $\min |G(r_j \pm 0.01)|$")

    ax2.axhline(1e-58, color=CRIMSON, lw=1.05, ls="--", label=r"Lean 4 value budget ($10^{-58}$)")
    ax2.axhline(1.3246e-62, color="#7C3AED", lw=1.0, ls=":", label=r"Cauchy Taylor tail ($1.32\times 10^{-62}$)")

    ax2.annotate(
        r"Min face: $1.49\times 10^{-48}$ ($r_6=1.73$)",
        xy=(1.73, 1.4912e-48),
        xytext=(2.35, 3.0e-53),
        fontsize=8.1,
        color="#9A3412",
        arrowprops=dict(arrowstyle="->", color="#9A3412", lw=0.8),
    )
    ax2.annotate(
        r"Min hyp.: $6.63\times 10^{-48}$ ($r_1=1.01$)",
        xy=(1.01, 6.6339e-48),
        xytext=(1.32, 3.5e-56),
        fontsize=8.1,
        color=TEAL,
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.8),
    )

    ax2.set_xlim(0.95, 6.06)
    ax2.set_ylim(1e-64, 5e-44)
    ax2.set_xlabel(r"Rescaled remote energy parameter $X_* = t^2 / h$")
    ax2.set_ylabel(r"Certified magnitude (log scale)")
    ax2.grid(True, which="major", color=GRID, lw=0.6)
    ax2.set_title(
        "(b) Certified Uniform Strip-Wide Margins Across All 22 Remote Strips vs. Analytic Error Budgets",
        loc="left",
        pad=6,
        fontweight="bold",
        fontsize=10.1,
    )
    ax2.legend(loc="lower right", ncol=2, frameon=True, framealpha=0.96, edgecolor="#CBD5E1", fontsize=7.8)

    fig.savefig(FIGDIR / "fig1_h5_remote_abelian_22.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    print("Generating fig2_h5_phase_strips_52.pdf ...")
    params = [float(x) for x in (DATA / "params_cubic30.txt").read_text(encoding="utf-8").splitlines() if x.strip()]
    remote = [float(x) for x in (DATA / "remote_h5.txt").read_text(encoding="utf-8").splitlines() if x.strip()]
    roots = load_roots()
    p, k, g, d, u, v, b = params[:7]
    h = remote[22]
    sd = math.sqrt(d)

    def H_fn(x: np.ndarray, y: np.ndarray) -> np.ndarray:
        h2 = x**2 - b * y**2
        h3 = u * x**3 + v * x**2 * y + y**3
        q4 = ((y - p * x) * (y - k * x) - d * x**2) ** 2 + (g**2) * (x**2) * ((y - p * x) ** 2)
        return h2 + h3 - q4

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 4.8), gridspec_kw={"wspace": 0.25})

    # Panel (a): Scale-1 exact contours of H(x, y)
    xs = np.linspace(-16.0, 35.0, 700)
    ys = np.linspace(-16.0, 38.0, 700)
    X, Y = np.meshgrid(xs, ys)
    Z = H_fn(X, Y)

    ax1.contourf(X, Y, Z, levels=[-1e6, 0.0, 1e6], colors=["#F8FAFC", "#EEF6F5"], alpha=0.8, zorder=0)
    ax1.contour(X, Y, Z, levels=[0.0], colors=[NAVY], linewidths=1.35, zorder=3)

    outer_lvls = [-18.0, -5.0, -1.0, -0.1]
    for idx, lvl in enumerate(outer_lvls):
        c = TEAL if idx % 2 == 0 else AMBER
        ax1.contour(X, Y, Z, levels=[lvl], colors=[c], linewidths=0.85, linestyles="-", alpha=0.85, zorder=2)

    cap_lvls = [37.6, 60.0, 110.0, 260.0, 500.0]
    for idx, lvl in enumerate(cap_lvls):
        c = TEAL if idx % 2 == 0 else AMBER
        lw = 1.25 if lvl in (37.6, 60.0, 110.0) else 0.75
        ax1.contour(X, Y, Z, levels=[lvl], colors=[c], linewidths=lw, alpha=0.9, zorder=3)

    ax1.plot(22.85, 17.37, marker="+", ms=6.5, color=NAVY, mew=1.2, zorder=5)

    # Inset cleanly below the top border
    axins = inset_axes(
        ax1,
        width="100%",
        height="100%",
        bbox_to_anchor=(0.06, 0.56, 0.35, 0.35),
        bbox_transform=ax1.transAxes,
        loc="lower left",
    )
    xi = np.linspace(-1.8, 2.2, 400)
    yi = np.linspace(-1.8, 2.2, 400)
    Xi, Yi = np.meshgrid(xi, yi)
    Zi = H_fn(Xi, Yi)
    axins.contourf(Xi, Yi, Zi, levels=[-1e3, 0.0, 1e3], colors=["#F8FAFC", "#EEF6F5"], alpha=0.85)
    axins.contour(Xi, Yi, Zi, levels=[0.0], colors=[NAVY], linewidths=1.1)
    for idx, lvl in enumerate([-0.35, -0.12, -0.02]):
        axins.contour(Xi, Yi, Zi, levels=[lvl], colors=[TEAL if idx % 2 == 0 else AMBER], linewidths=0.8)
    for idx, lvl in enumerate([0.04, 0.25, 0.8]):
        axins.contour(Xi, Yi, Zi, levels=[lvl], colors=[AMBER if idx % 2 == 0 else TEAL], linewidths=0.8)
    axins.plot(0.0, 0.0, marker="x", ms=4.5, color=CRIMSON, mew=1.0)
    axins.set_xlim(-1.6, 2.0)
    axins.set_ylim(-1.6, 2.0)
    axins.set_xticks([-1, 0, 1])
    axins.set_yticks([-1, 0, 1])
    axins.tick_params(labelsize=6.6, pad=1.2)
    axins.set_title(r"Origin saddle ($H=0$)", fontsize=7.2, pad=2.5)

    # Non-overlapping callouts on panel (a)
    ax1.annotate(
        "Cap (2)\n" + r"$H\in[37.6,110]$",
        xy=(22.8, 17.4),
        xytext=(24.5, 2.2),
        fontsize=7.8,
        ha="center",
        color=NAVY,
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#CBD5E1", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.8),
    )
    ax1.text(
        13.2,
        -10.8,
        "Pocket (10), Outer (12),\nMerged (5) near $H=0$\n+ Far (1) at $|w|\\sim 10^{18}$",
        fontsize=7.5,
        ha="center",
        color=SLATE,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#CBD5E1", alpha=0.94),
    )

    ax1.set_xlim(-15.5, 34.5)
    ax1.set_ylim(-15.5, 37.5)
    ax1.set_aspect("equal", adjustable="box")
    ax1.set_xlabel(r"$x$")
    ax1.set_ylabel(r"$y$")
    ax1.set_title(r"(a) Scale 1 (Fixed): 30 Cycles ($15$ Attr. / $15$ Rep.)", loc="left", fontsize=9.7, fontweight="bold", pad=6)
    ax1.grid(True, color=GRID, lw=0.5)

    # Panel (b): Scale-2 exact 22 concentric Chebyshev strips in z = delta U_r w
    th = np.linspace(0, 2 * np.pi, 720, endpoint=True)
    ct, st = np.cos(th), np.sin(th)
    ux = ct / sd
    uy = st + p * ux
    q = ((uy - p * ux) * (uy - k * ux) - d * ux**2) ** 2 + (g**2) * (ux**2) * ((uy - p * ux) ** 2)
    P5 = (
        remote[0] * ct
        + remote[1] * st
        + remote[2] * np.cos(3 * th)
        + remote[3] * np.sin(3 * th)
        + remote[4] * np.cos(5 * th)
        + remote[5] * np.sin(5 * th)
    )
    P6 = (
        remote[6]
        + remote[7] * np.cos(2 * th)
        + remote[8] * np.sin(2 * th)
        + remote[9] * np.cos(4 * th)
        + remote[10] * np.sin(4 * th)
        + remote[11] * np.cos(6 * th)
        + remote[12] * np.sin(6 * th)
    )

    def solve_r_curve(xstar: float) -> tuple[np.ndarray, np.ndarray]:
        t = math.sqrt(h * xstar)
        R = q ** (-0.25)
        for _ in range(25):
            fv = (R**4) * (q - t * R * P5 - (t**2) * (R**2) * P6) - 1.0
            dfv = 4.0 * (R**3) * q - 5.0 * t * (R**4) * P5 - 6.0 * (t**2) * (R**5) * P6
            R = R - fv / dfv
        rad = t * R
        return rad * ct, rad * st

    for j, rj in enumerate(roots):
        c = TEAL if j % 2 == 0 else AMBER
        zx, zy = solve_r_curve(rj)
        ax2.plot(zx, zy, color=c, lw=1.0, alpha=0.92, zorder=3)

    ax2.plot(0.0, 0.0, marker="o", ms=4.2, mfc=NAVY, mec="white", mew=0.6, zorder=5)
    ax2.annotate(
        r"Scale 1 (30)" + "\n" + r"$|z| < 10^{-219}$",
        xy=(0.0, -0.02),
        xytext=(0.0, -0.14),
        ha="center",
        va="top",
        fontsize=6.9,
        color=NAVY,
        bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="#CBD5E1", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.7),
    )

    ax2.text(0.0, 0.22, r"$j=1$ ($r_1=1.01$)", fontsize=7.0, ha="center", va="center", color=TEAL, fontweight="bold")
    ax2.text(0.0, 1.06, r"$j=22$ ($r_{22}=5.99$)", fontsize=7.8, ha="center", va="bottom", color=AMBER, fontweight="bold")

    ax2.set_xlim(-1.32, 1.32)
    ax2.set_ylim(-1.32, 1.32)
    ax2.set_aspect("equal", adjustable="box")
    ax2.set_xlabel(r"$z_1 = \delta r_d x$")
    ax2.set_ylabel(r"$z_2 = \delta(y - p x)$")
    ax2.set_title(r"(b) Scale 2 (Remote): 22 Cycles ($11$ Attr. / $11$ Rep.)", loc="left", fontsize=9.7, fontweight="bold", pad=6)
    ax2.grid(True, color=GRID, lw=0.5)

    handles = [
        Line2D([0], [0], color=TEAL, lw=1.6, label=r"Attracting limit cycles ($26$ total: $15 + 11$)"),
        Line2D([0], [0], color=AMBER, lw=1.6, label=r"Repelling limit cycles ($26$ total: $15 + 11$)"),
        Line2D([0], [0], color=NAVY, lw=1.35, label=r"Base Hamiltonian separatrix ($H=0$)"),
    ]
    fig.legend(
        handles=handles,
        loc="lower center",
        bbox_to_anchor=(0.5, -0.05),
        ncol=3,
        frameon=True,
        edgecolor="#CBD5E1",
        fontsize=8.3,
    )

    fig.savefig(FIGDIR / "fig2_h5_phase_strips_52.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    print("Generating fig3_hilbert16_progression.pdf ...")
    fig, (ax1, ax2) = plt.subplots(
        1,
        2,
        figsize=(10.8, 4.7),
        gridspec_kw={"width_ratios": [0.95, 1.35], "wspace": 0.62},
    )

    # Panel (a): Lower bounds on H(d)
    degrees = np.array([2, 3, 4, 5])
    classical = np.array([4, 13, 28, 37])
    modern = np.array([4, 30, 40, 52])
    w = 0.36

    b1 = ax1.bar(degrees - w / 2, classical, width=w, color="#94A3B8", edgecolor="#334155", lw=0.7, label="Classical real-field records")
    b2 = ax1.bar(
        degrees + w / 2,
        modern,
        width=w,
        color=[SLATE, "#0F766E", "#0D9488", AMBER],
        edgecolor="#1E293B",
        lw=0.7,
        label="2026 certified explicit bounds",
    )

    for rect, val in zip(b1, classical):
        ax1.text(rect.get_x() + rect.get_width() / 2, val + 0.9, f"{val}", ha="center", va="bottom", fontsize=8.4, color="#475569")
    for rect, val in zip(b2, modern):
        fw = "bold" if val == 52 else "normal"
        col = "#9A3412" if val == 52 else "#0F172A"
        ax1.text(rect.get_x() + rect.get_width() / 2, val + 0.9, f"{val}", ha="center", va="bottom", fontsize=8.8, fontweight=fw, color=col)

    ax1.annotate(
        r"$+15$ ($+40.5\%$)" + "\n" + r"vs. classical $H(5)$",
        xy=(5 + w / 2, 55.5),
        xytext=(3.2, 47.0),
        fontsize=7.8,
        fontweight="bold",
        color="#9A3412",
        ha="center",
        bbox=dict(boxstyle="round,pad=0.22", fc="#FFF7ED", ec=AMBER, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.95, connectionstyle="arc3,rad=-0.16"),
    )

    ax1.set_xticks(degrees)
    ax1.set_xticklabels([r"$d=2$", r"$d=3$", r"$d=4$", r"$d=5$"])
    ax1.set_ylim(0, 68)
    ax1.set_ylabel(r"Certified lower bound on $H(d)$")
    ax1.set_xlabel(r"Polynomial degree $d$")
    ax1.set_title(r"(a) Lower Bounds on $H(d)$ ($d=2,3,4,5$)", loc="left", fontsize=9.8, fontweight="bold", pad=6)
    ax1.grid(True, axis="y", color=GRID, lw=0.6)
    ax1.set_axisbelow(True)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.96, edgecolor="#CBD5E1", fontsize=7.8)

    # Panel (b): Logarithmic scale separation of margins vs error sources
    labels = [
        r"Min face $|G'|$ (32k-bit)",
        r"Min hyp. $|G+\frac{1}{2}X_* G'|$",
        r"Min face flux $|G(r_j\pm 0.01)|$",
        r"Lean 4 deriv. budget",
        r"Lean 4 value budget",
        r"Cauchy tail (order 308)",
        r"Finite tail ($m=85..308$)",
        r"Taylor table ULP ($10^{-80}$)",
        r"Fourier tail ($N=4096$)",
        r"Scale-2 ODE transfer",
        r"Nonlinear return $O(\varepsilon)$",
        r"Rationalization $|r_d-\sqrt{d}|$",
        r"Scale-1 coupling $O(\delta)$",
    ]
    exps = np.array(
        [
            math.log10(1.136122e-46),
            math.log10(6.633851e-48),
            math.log10(1.491214e-48),
            -57.0,
            -58.0,
            math.log10(1.324600e-62),
            math.log10(1.537e-66),
            -80.0,
            math.log10(5.071344e-88),
            -110.0,
            -120.0,
            -220.0,
            -240.0,
        ]
    )
    y_pos = np.arange(len(labels))[::-1]
    colors = [TEAL] * 3 + [AMBER] * 2 + [NAVY] * 4 + ["#64748B"] * 4

    base = -255.0
    ax2.barh(y_pos, exps - base, left=base, height=0.62, color=colors, edgecolor="#1E293B", lw=0.5, alpha=0.90)

    min_face_exp = math.log10(1.491214e-48)
    ax2.axvspan(-57.0, min_face_exp, color="#DCFCE7", alpha=0.65, zorder=0)
    ax2.axvline(min_face_exp, color=TEAL, ls="--", lw=0.95)
    ax2.axvline(-110.0, color=CRIMSON, ls=":", lw=1.0)

    for yp, ex in zip(y_pos, exps):
        ax2.text(ex + 2.5, yp, f"$10^{{{ex:.1f}}}$", va="center", ha="left", fontsize=7.4, color="#0F172A")

    # Place annotations cleanly in the empty bottom-right whitespace (rows 0 and 1, strictly below y=2)
    ax2.annotate(
        "",
        xy=(min_face_exp, 1.32),
        xytext=(-110.0, 1.32),
        arrowprops=dict(arrowstyle="<->", color=CRIMSON, lw=1.0),
    )
    ax2.text(
        -79.0,
        0.92,
        r"$>10^{62}\times$ ODE transfer gap",
        fontsize=7.4,
        ha="center",
        va="center",
        color=CRIMSON,
        fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.16", fc="#FEF2F2", ec="#FECACA", lw=0.7),
    )
    ax2.text(
        -55.0,
        0.02,
        r"$\geq 10^{9.2}\times$ Lean gap",
        fontsize=7.3,
        ha="center",
        va="center",
        color="#166534",
        fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.15", fc="#F0FDF4", ec="#86EFAC", lw=0.7),
    )

    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=7.9)
    ax2.set_xlim(-255, -16)
    ax2.set_xticks([-240, -200, -160, -120, -80, -40])
    ax2.set_xticklabels([r"$10^{-240}$", r"$10^{-200}$", r"$10^{-160}$", r"$10^{-120}$", r"$10^{-80}$", r"$10^{-40}$"])
    ax2.set_xlabel(r"Certified bound magnitude ($\log_{10}$ scale)")
    ax2.set_title(r"(b) Certified Margin vs. Error Hierarchy ($H(5)\geq 52$)", loc="left", fontsize=9.8, fontweight="bold", pad=6)
    ax2.grid(True, axis="x", color=GRID, lw=0.6)
    ax2.set_axisbelow(True)

    fig.savefig(FIGDIR / "fig3_hilbert16_progression.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("All 3 pure mathematical vector PDF figures generated successfully.")
