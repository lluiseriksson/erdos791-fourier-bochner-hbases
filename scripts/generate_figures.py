#!/usr/bin/env python3
"""
Generate publication-grade 300-DPI figures for:
  Breaking the 0.45 Barrier on Erdos Problem #791 and Sharp Joint-Jensen
  Fourier-Bochner Upper Bounds for Finite Additive h-Bases

Produces:
  figures/fig1_erdos791_breakthrough.{pdf,png}
  figures/fig2_restricted_and_hbases.{pdf,png}
"""

import json
import math
import os
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
import numpy as np


def eval_F_and_G(cert):
    """Evaluate F(u) on [0, u_max] and G_t(y) on [0, y_max] densely for plotting."""
    h = cert["h"]
    restricted = cert["restricted"]
    u_max = 1.0 / h if restricted else 1.0
    y_max = 1.0 if restricted else float(h)
    t = float(Fraction(cert["t_target"]))
    a0 = float(Fraction(cert["a0"]))

    pos_terms = [(float(Fraction(item["freq_pi"])) * math.pi, float(Fraction(item["weight"]))) for item in cert["a_plus"]]
    neg_terms = [
        (
            float(Fraction(item["freq_pi"])) * math.pi,
            float(Fraction(item["weight"])),
            float(Fraction(item["p"])),
            float(Fraction(item["q"])),
        )
        for item in cert["a_minus"]
    ]

    us = np.linspace(0.0, u_max, 2500)
    Fu = np.full_like(us, a0)
    for th, a in pos_terms:
        Fu += a * np.cos(th * us)
    for th, a, _, _ in neg_terms:
        Fu -= a * np.cos(th * us)

    ys = np.linspace(0.0, y_max, 3000)
    if h == 2:
        Gy = np.full_like(ys, a0)
        for th, a in pos_terms:
            u_re = math.sin(th) / th
            u_im = (1.0 - math.cos(th)) / th
            zx = t * u_re + (1.0 - t) * np.cos(th * ys)
            zy = t * u_im + (1.0 - t) * np.sin(th * ys)
            Gy += a * np.sqrt(zx * zx + zy * zy)
        for th, _, p, q in neg_terms:
            u_re = math.sin(th) / th
            u_im = (1.0 - math.cos(th)) / th
            zx = t * u_re + (1.0 - t) * np.cos(th * ys)
            zy = t * u_im + (1.0 - t) * np.sin(th * ys)
            Gy -= p * zx + q * zy
    else:
        Gy = None

    return us, Fu, ys, Gy


def make_figure_1(certs, fig_dir):
    """
    Figure 1 (2-column GridSpec):
      Left panel (a): Historical timeline of upper bounds on n(2,k)/k^2 (Erdos #791)
                      and n*(2,k)/k^2 (Restricted 2-bases), highlighting breaking 0.45.
      Right top (b):  Certified Bochner kernel F(u) > 0 on [0, 1] for Erdos #791.
      Right bot (c):  Certified Joint-Jensen dual function G_t(y) < 0 on [0, 2].
    """
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
        "legend.fontsize": 8.4,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig = plt.figure(figsize=(12.4, 5.2))
    gs = gridspec.GridSpec(2, 2, width_ratios=[1.15, 1.0], height_ratios=[1.0, 1.0], wspace=0.28, hspace=0.38)

    # Panel (a): Historical timeline
    ax1 = fig.add_subplot(gs[:, 0])

    # Unrestricted Erdos #791 milestones
    unres_years = [1937, 1960, 1969, 1969.6, 2015, 2016, 2026]
    unres_vals = [0.4992, 0.4903, 0.4847, 0.4802, 0.4585, 0.45504, 0.4484]
    unres_labels = [
        ("Rohrbach (1937)\n0.4992", (8, -6)),
        ("Moser (1960)\n0.4903", (-58, -16)),
        ("MPR (1969)\n0.4847", (8, 5)),
        ("Klotz (1969)\n0.4802", (-60, -14)),
        ("Yu (2015)\n0.4585", (7, 8)),
        ("Alzahrani (2016)\n0.45504", (-86, 8)),
        ("This work\n1121/2500 = 0.4484", (-95, -30)),
    ]

    # Restricted h=2 milestones
    res_years = [1969, 2009, 2026]
    res_vals = [0.424346, 0.419822, 0.4109]
    res_labels = [
        ("MPR (1969)\n0.4243", (6, 6)),
        ("Yu (2009)\n0.4198", (-22, 10)),
        ("This work\n4109/10000 = 0.4109", (-102, -26)),
    ]

    ax1.axhline(0.45, color="#b91c1c", linestyle="--", linewidth=1.25, zorder=1)
    ax1.text(1937, 0.4514, "0.45 barrier (Erdős #791)", color="#b91c1c", fontsize=8.5, fontweight="bold")

    ax1.plot(unres_years, unres_vals, "-o", color="#1d4ed8", linewidth=1.8, markersize=5.2,
             label="Unrestricted 2-bases: $\\limsup\\, n(2,k)/k^2$", zorder=3)
    ax1.scatter([2026], [0.4484], color="#dc2626", s=68, zorder=5, edgecolors="#111827", linewidths=0.8)

    ax1.plot(res_years, res_vals, "-s", color="#0f766e", linewidth=1.8, markersize=5.0,
             label="Restricted 2-bases: $\\limsup\\, n^*(2,k)/k^2$", zorder=3)
    ax1.scatter([2026], [0.4109], color="#059669", s=68, marker="s", zorder=5, edgecolors="#111827", linewidths=0.8)

    for (yr, val), (txt, offset) in zip(zip(unres_years, unres_vals), unres_labels):
        is_ours = (yr == 2026)
        need_arrow = is_ours or (yr in (2015, 2016))
        ax1.annotate(
            txt, xy=(yr, val), xytext=offset, textcoords="offset points",
            fontsize=7.6 if not is_ours else 8.0,
            fontweight="bold" if is_ours else "normal",
            color="#991b1b" if is_ours else "#1e3a8a",
            arrowprops=dict(arrowstyle="-", color="#94a3b8", lw=0.7) if need_arrow else None,
        )

    for (yr, val), (txt, offset) in zip(zip(res_years, res_vals), res_labels):
        is_ours = (yr == 2026)
        ax1.annotate(
            txt, xy=(yr, val), xytext=offset, textcoords="offset points",
            fontsize=7.7 if not is_ours else 8.1,
            fontweight="bold" if is_ours else "normal",
            color="#065f46" if is_ours else "#115e59",
            arrowprops=dict(arrowstyle="-", color="#94a3b8", lw=0.6) if is_ours else None,
        )

    ax1.set_xlim(1932, 2033)
    ax1.set_ylim(0.398, 0.506)
    ax1.set_xlabel("Publication year")
    ax1.set_ylabel("Proven asymptotic upper bound")
    ax1.set_title("(a) 89-year progression of additive 2-basis upper bounds", fontweight="bold", pad=8)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cbd5e1")

    # Right panels (b) and (c): F(u) > 0 and G_t(y) < 0 for unres_h2
    us, Fu, ys, Gy = eval_F_and_G(certs["unres_h2"])

    ax2 = fig.add_subplot(gs[0, 1])
    ax2.axhline(0.0, color="#64748b", linestyle="--", linewidth=0.9)
    ax2.plot(us, Fu, color="#1d4ed8", linewidth=1.45)
    ax2.fill_between(us, 0.0, Fu, color="#dbeafe", alpha=0.55)
    min_f_idx = int(np.argmin(Fu))
    ax2.scatter([us[min_f_idx]], [Fu[min_f_idx]], color="#dc2626", s=26, zorder=5)
    ax2.annotate(
        f"$\\min F \\approx {Fu[min_f_idx]:.5f} > 0$",
        xy=(us[min_f_idx], Fu[min_f_idx]), xytext=(16, 18), textcoords="offset points",
        fontsize=8.0, fontweight="bold", color="#991b1b",
        arrowprops=dict(arrowstyle="->", color="#dc2626", lw=0.8),
    )
    ax2.set_xlim(0.0, 1.0)
    ax2.set_xlabel("Difference $u \\in [0, 1]$")
    ax2.set_ylabel("$F(u)$")
    ax2.set_title("(b) Bochner primal kernel $F(u) > 0$ (17 terms, 583 iv-leaves)", fontweight="bold", pad=6)
    ax2.grid(True, linestyle=":", alpha=0.45)

    ax3 = fig.add_subplot(gs[1, 1])
    ax3.axhline(0.0, color="#64748b", linestyle="--", linewidth=0.9)
    ax3.plot(ys, Gy, color="#b91c1c", linewidth=1.45)
    ax3.fill_between(ys, Gy, 0.0, color="#fee2e2", alpha=0.55)
    max_g_idx = int(np.argmax(Gy))
    ax3.scatter([ys[max_g_idx]], [Gy[max_g_idx]], color="#1d4ed8", s=26, zorder=5)
    ax3.annotate(
        f"$\\max G_t \\approx {Gy[max_g_idx]:.5f} < 0$",
        xy=(ys[max_g_idx], Gy[max_g_idx]), xytext=(-115, -24), textcoords="offset points",
        fontsize=8.0, fontweight="bold", color="#1e3a8a",
        arrowprops=dict(arrowstyle="->", color="#1d4ed8", lw=0.8),
    )
    ax3.set_xlim(0.0, 2.0)
    ax3.set_xlabel("Excess sum coordinate $y \\in [0, 2]$")
    ax3.set_ylabel("$G_t(y)$")
    ax3.set_title("(c) Joint-Jensen dual $G_t(y) < 0$ at $t = 1121/1250$ (364 iv-leaves)", fontweight="bold", pad=6)
    ax3.grid(True, linestyle=":", alpha=0.45)

    fig.subplots_adjust(left=0.065, right=0.985, top=0.92, bottom=0.11)
    for ext in ("pdf", "png"):
        out_path = os.path.join(fig_dir, f"fig1_erdos791_breakthrough.{ext}")
        fig.savefig(out_path, dpi=300)
    plt.close(fig)


def make_figure_2(certs, fig_dir):
    """
    Figure 2 (2-panel):
      Left column (a)/(b): Restricted h=2 certified F(u) > 0 on [0, 1/2] and G_t(y) < 0 on [0, 1]
                           (only 11 terms -> t = 4109/5000, n*/k^2 <= 0.4109).
      Right panel (c):     Exact percentage improvement below the trivial 1/h! ceiling
                           across h = 2, 3, 4 for both unrestricted and restricted h-bases.
    """
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
        "legend.fontsize": 8.4,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig = plt.figure(figsize=(12.2, 5.0))
    gs = gridspec.GridSpec(2, 2, width_ratios=[1.05, 1.05], height_ratios=[1.0, 1.0], wspace=0.28, hspace=0.40)

    us, Fu, ys, Gy = eval_F_and_G(certs["res_h2"])

    ax1 = fig.add_subplot(gs[0, 0])
    ax1.axhline(0.0, color="#64748b", linestyle="--", linewidth=0.9)
    ax1.plot(us, Fu, color="#0f766e", linewidth=1.45)
    ax1.fill_between(us, 0.0, Fu, color="#ccfbf1", alpha=0.6)
    min_f_idx = int(np.argmin(Fu))
    ax1.scatter([us[min_f_idx]], [Fu[min_f_idx]], color="#dc2626", s=24, zorder=5)
    ax1.annotate(
        f"$\\min F \\approx {Fu[min_f_idx]:.5f} > 0$",
        xy=(us[min_f_idx], Fu[min_f_idx]), xytext=(-128, 42), textcoords="offset points",
        fontsize=8.0, fontweight="bold", color="#991b1b",
        arrowprops=dict(arrowstyle="->", color="#dc2626", lw=0.8),
    )
    ax1.set_xlim(0.0, 0.5)
    ax1.set_xlabel("Difference $u \\in [0, 1/2]$")
    ax1.set_ylabel("$F(u)$")
    ax1.set_title("(a) Restricted $h=2$ kernel $F(u) > 0$ (11 terms, 394 iv-leaves)", fontweight="bold", pad=6)
    ax1.grid(True, linestyle=":", alpha=0.45)

    ax2 = fig.add_subplot(gs[1, 0])
    ax2.axhline(0.0, color="#64748b", linestyle="--", linewidth=0.9)
    ax2.plot(ys, Gy, color="#047857", linewidth=1.45)
    ax2.fill_between(ys, Gy, 0.0, color="#d1fae5", alpha=0.6)
    max_g_idx = int(np.argmax(Gy))
    ax2.scatter([ys[max_g_idx]], [Gy[max_g_idx]], color="#dc2626", s=24, zorder=5)
    ax2.annotate(
        f"$\\max G_t \\approx {Gy[max_g_idx]:.5f} < 0$",
        xy=(ys[max_g_idx], Gy[max_g_idx]), xytext=(-48, -32), textcoords="offset points",
        fontsize=8.0, fontweight="bold", color="#991b1b",
        arrowprops=dict(arrowstyle="->", color="#dc2626", lw=0.8),
    )
    ax2.set_xlim(0.0, 1.0)
    ax2.set_xlabel("Excess sum coordinate $y \\in [0, 1]$")
    ax2.set_ylabel("$G_t(y)$")
    ax2.set_title("(b) Restricted $h=2$ dual $G_t(y) < 0$ at $t = 4109/5000$ (186 iv-leaves)", fontweight="bold", pad=6)
    ax2.grid(True, linestyle=":", alpha=0.45)

    # Panel (c): Gain below 1/h! across h=2,3,4
    ax3 = fig.add_subplot(gs[:, 1])
    hs = [2, 3, 4]
    unres_t = [float(Fraction(certs[f"unres_h{h}"]["t_target"])) for h in hs]
    res_t = [float(Fraction(certs[f"res_h{h}"]["t_target"])) for h in hs]
    unres_gain = [(1.0 - t) * 100.0 for t in unres_t]
    res_gain = [(1.0 - t) * 100.0 for t in res_t]

    x = np.arange(len(hs))
    w = 0.34
    b1 = ax3.bar(x - w / 2, unres_gain, width=w, color="#1d4ed8", alpha=0.88, edgecolor="#1e3a8a",
                 label="Unrestricted $h$-bases ($A \\subseteq [0, n]$)")
    b2 = ax3.bar(x + w / 2, res_gain, width=w, color="#0f766e", alpha=0.88, edgecolor="#134e4a",
                 label="Restricted $h$-bases ($A \\subseteq [0, n/h]$)")

    # Reference benchmark markers for h=2
    ax3.plot([-0.34, 0.0], [(1.0 - 0.91008) * 100.0] * 2, color="#fef08a", linestyle="--", linewidth=1.6, zorder=4)
    ax3.annotate(
        "Alzahrani '16 (8.99%)",
        xy=(-0.17, 8.99), xytext=(-0.52, 4.2),
        fontsize=7.4, fontweight="bold", color="#991b1b",
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#dc2626", lw=0.6, alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#dc2626", lw=0.8),
        zorder=6,
    )
    ax3.plot([0.0, 0.34], [(1.0 - 0.839644) * 100.0] * 2, color="#fef08a", linestyle="--", linewidth=1.6, zorder=4)
    ax3.annotate(
        "Yu '09 (16.04%)",
        xy=(0.34, 16.04), xytext=(0.41, 15.3),
        fontsize=7.4, fontweight="bold", color="#92400e",
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#b45309", lw=0.6, alpha=0.95),
        zorder=6,
    )

    for rect, val, t_str in zip(b1, unres_gain, [certs[f"unres_h{h}"]["t_target"] for h in hs]):
        ax3.text(rect.get_x() + rect.get_width() / 2.0, val + 0.7,
                 f"{val:.2f}%\n($t={t_str}$)", ha="center", va="bottom", fontsize=7.8,
                 fontweight="bold", color="#1e3a8a")
    for rect, val, t_str in zip(b2, res_gain, [certs[f"res_h{h}"]["t_target"] for h in hs]):
        ax3.text(rect.get_x() + rect.get_width() / 2.0, val + 0.7,
                 f"{val:.2f}%\n($t={t_str}$)", ha="center", va="bottom", fontsize=7.8,
                 fontweight="bold", color="#065f46")

    ax3.set_xticks(x)
    ax3.set_xticklabels(["$h = 2$\n(Erdős #791)", "$h = 3$\n(Young cubes)", "$h = 4$\n(Young squares)"])
    ax3.set_xlim(-0.56, 2.52)
    ax3.set_ylim(0.0, 44.0)
    ax3.set_ylabel("Certified reduction below $1/h!$ ceiling: $(1 - t)\\times 100\\%$")
    ax3.set_title("(c) Exact certified gains below $1/h!$ across orders $h = 2, 3, 4$", fontweight="bold", pad=8)
    ax3.grid(True, axis="y", linestyle=":", alpha=0.45)
    ax3.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cbd5e1")

    fig.subplots_adjust(left=0.075, right=0.985, top=0.91, bottom=0.12)
    for ext in ("pdf", "png"):
        out_path = os.path.join(fig_dir, f"fig2_restricted_and_hbases.{ext}")
        fig.savefig(out_path, dpi=300)
    plt.close(fig)


def main():
    base_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    cert_path = os.path.join(base_dir, "data", "rational_certificates.json")
    fig_dir = os.path.join(base_dir, "figures")
    os.makedirs(fig_dir, exist_ok=True)
    with open(cert_path, "r", encoding="utf-8") as fh:
        certs = json.load(fh)
    make_figure_1(certs, fig_dir)
    make_figure_2(certs, fig_dir)
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
