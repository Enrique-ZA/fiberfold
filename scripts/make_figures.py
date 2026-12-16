from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
from PIL import Image

ROOT = Path(__file__).resolve().parents[1]
FIG_DIR = ROOT / "MANUSCRIPT" / "FIGURES"
FIG_DIR.mkdir(parents=True, exist_ok=True)
SHOTS = ROOT / "screenshots"
DATA = ROOT / "data"

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.9,
    "axes.titlesize": 10.2,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.0,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.0,
    "legend.fontsize": 7.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def make_fig1():
    fig = plt.figure(figsize=(10.6, 6.5))
    gs = fig.add_gridspec(2, 1, height_ratios=[3.6, 1.55], hspace=0.30)
    ax = fig.add_subplot(gs[0])
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 100)
    ax.axis("off")

    tiers = [
        (69, 25, "#EFF6FF", "#1D4ED8",
         r"Level $L=2$: Tissue / Organ Patch CA  $\mathcal{A}^{(2)}$",
         "Coupling graph $G^{(2)}$: Gap junctions ($V_{\\mathrm{mem}}$), Delta-Notch, morphogen fields\n"
         "Memory: Planaria $\\mathrm{BaCl_2}$/octanol polarity, antler pedicle, somite clocks, crypt"),
        (37, 25, "#ECFDF5", "#047857",
         r"Level $L=1$: Single Biological Cell CA  $\mathcal{A}^{(1)}$",
         "Substrate $\\Sigma^{(1)}$ (\"biological 1s & 0s\"): Organelles, cytoskeleton ($G^{(1)}$ at $p_c$), ATP\n"
         "Proteostasis: 80S ribosome extrusion, mito ATP waves, 26S proteasome, Hsp70"),
        (5, 25, "#FFF7ED", "#C2410C",
         r"Level $L=0$: Protein / Chaperone CA  $\mathcal{A}^{(0)}$",
         "Local rules $\\Phi^{(0)}$: Backbone (3.8 A), chiral 1-3 angles, hydrophobic core, steric (4.1 A)\n"
         "Collapses Levinthal search -> kinetic traps, GroEL reset cages, cross-$\\beta$ prions"),
    ]

    for y, h, fc, ec, title, desc in tiers:
        box = FancyBboxPatch((1.5, y), 62.5, h, boxstyle="round,pad=0.5,rounding_size=2.0",
                             facecolor=fc, edgecolor=ec, linewidth=1.6)
        ax.add_patch(box)
        ax.text(3.3, y + h - 3.6, title, fontsize=9.8, fontweight="bold", color=ec, va="top")
        ax.text(3.3, y + h - 10.2, desc, fontsize=8.0, color="#1E293B", va="top", linespacing=1.40)

    for y0, y1, lbl in [
        (30.7, 36.3, r"$\Pi^{(0\to 1)} / \mathcal{B}^{(1\to 0)}$  (upward projection & downward boundary)"),
        (62.7, 68.3, r"$\Pi^{(1\to 2)} / \mathcal{B}^{(2\to 1)}$  (upward projection & downward boundary)"),
    ]:
        arr_up = FancyArrowPatch((21, y0), (21, y1), arrowstyle="-|>", mutation_scale=12,
                                 linewidth=1.5, color="#334155")
        arr_dn = FancyArrowPatch((25, y1), (25, y0), arrowstyle="-|>", mutation_scale=12,
                                 linewidth=1.5, color="#64748B", linestyle="--")
        ax.add_patch(arr_up)
        ax.add_patch(arr_dn)
        ax.text(27.2, 0.5 * (y0 + y1), lbl, fontsize=7.8, color="#334155", va="center")

    dna_box = FancyBboxPatch((69.5, 37), 29.0, 57, boxstyle="round,pad=0.5,rounding_size=2.0",
                             facecolor="#FAF5FF", edgecolor="#7E22CE", linewidth=1.6)
    ax.add_patch(dna_box)
    ax.text(84.0, 92.6, "Evolutionary Rule Carrier\n& Pre-Trained Priors", fontsize=9.2,
            fontweight="bold", color="#6B21A8", ha="center", va="top")
    ax.text(71.2, 83.2,
            r"$\mathbf{\theta_{\mathrm{DNA}}}$ (Genome + Epigenome):" + "\n"
            "• Pre-trains species-specific CA\n"
            "  rulesets (no coordinate blueprint)\n"
            "• Minimal protein frustration priors\n"
            "• Transgenerational epigenetic\n"
            "  write-back (F0 -> F1 priors)\n"
            "Pluripotent Stem Cell Exception:\n"
            "• Uncommitted OCT4/NANOG basin\n"
            "• Trained by niche boundary $\\mathcal{B}^{(2\\to 1)}$",
            fontsize=7.35, color="#1E293B", va="top", linespacing=1.24)

    for yt in [81.5, 49.5]:
        arr = FancyArrowPatch((68.9, yt), (64.6, yt), arrowstyle="<->", mutation_scale=12,
                              linewidth=1.5, color="#7E22CE")
        ax.add_patch(arr)

    sim_box = FancyBboxPatch((69.5, 3.5), 29.0, 27.5, boxstyle="round,pad=0.5,rounding_size=2.0",
                             facecolor="#F1F5F9", edgecolor="#0F172A", linewidth=1.4)
    ax.add_patch(sim_box)
    ax.text(84.0, 29.6, "Pure-Integer CA Stand-In\n(Godot 4.7.2 + Lean 4)", fontsize=8.8,
            fontweight="bold", color="#0F172A", ha="center", va="top")
    ax.text(71.2, 21.4,
            "• 50,000 QNeurons (8 B packed)\n"
            "• FiberBrain (R2=0.9333, Q7/Q15)\n"
            "• ContactFiberBrain (160 QN)\n"
            "• Lean 4: 0 sorry, 5 kernels pass",
            fontsize=7.4, color="#1E293B", va="top", linespacing=1.26)

    ax.set_title("A. Bidirectional Nested Biological Cellular Automaton Architecture", loc="left", pad=4)

    # Bottom panel: 50k QNeuron partition bar with clean non-overlapping callouts
    ax2 = fig.add_subplot(gs[1])
    slices = [
        ("Hydration Shell\n42,000 (84%)", 42000, "#38BDF8"),
        ("Mito", 2000, "#34D399"),
        ("Ribo", 1000, "#60A5FA"),
        ("Prot", 1000, "#F472B6"),
        ("Protein+FB", 2500, "#FB923C"),
        ("GroEL", 1500, "#2DD4BF"),
    ]
    left = 0
    callouts = [
        None,
        (43000, 0.58, 25500, "right", "Mito: 2,000 [42k..44k)"),
        (44500, -0.58, 32500, "right", "80S Ribo: 1,000 [44k..45k)"),
        (45500, 0.58, 39200, "right", "26S Prot: 1,000 [45k..46k)"),
        (47250, -0.58, 49900, "right", "Protein+FiberBrain: 2,500 [46k..48.5k)"),
        (49250, 0.58, 50200, "right", "GroEL: 1,500 [48.5k..50k)"),
    ]
    for idx, (name, count, color) in enumerate(slices):
        ax2.barh([0], [count], left=[left], height=0.44, color=color, edgecolor="#0F172A", linewidth=1.0)
        if idx == 0:
            ax2.text(left + count / 2.0, 0, name, ha="center", va="center", fontsize=8.5, fontweight="bold", color="#0F172A")
        else:
            cx, ty, tx, ha_align, label = callouts[idx]
            y_bar = 0.22 if ty > 0 else -0.22
            ax2.annotate(
                label, xy=(cx, y_bar), xytext=(tx, ty),
                ha=ha_align, va="center", fontsize=7.0, color="#0F172A",
                bbox=dict(boxstyle="round,pad=0.18", fc="#F8FAFC", ec=color, lw=1.0),
                arrowprops=dict(arrowstyle="-", color="#475569", lw=0.85, shrinkA=0, shrinkB=0),
            )
        left += count

    ax2.set_xlim(0, 50500)
    ax2.set_ylim(-0.82, 0.82)
    ax2.set_yticks([])
    ax2.set_xlabel("QNeuron Index in Packed 8-Byte QuantumLattice (100,000 int32 words; Lean-verified disjoint cover)")
    ax2.set_xticks([0, 10000, 20000, 30000, 42000, 44000, 46000, 48500, 50000])
    ax2.set_xticklabels(["0", "10k", "20k", "30k", "42k", "44k", "46k", "48.5k", "50k"], fontsize=7.6)
    ax2.spines["top"].set_visible(False)
    ax2.spines["left"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.set_title("B. Exact 50,000-QNeuron Partition (QuantumLattice.lean: slice_counts_sum, slices_cover)", loc="left", pad=4)

    fig.savefig(FIG_DIR / "fig1_nested_ca_architecture.pdf", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_godot_plate(panels, out_name):
    fig, axes = plt.subplots(2, 2, figsize=(10.6, 6.7), facecolor="#FFFFFF")
    fig.subplots_adjust(wspace=0.08, hspace=0.22)
    for ax, (fname, title, subtitle) in zip(axes.flat, panels):
        im = Image.open(SHOTS / fname)
        w, h = im.size
        crop = im.crop((0, 0, w, int(h * 0.885)))
        ax.imshow(crop)
        ax.set_xticks([])
        ax.set_yticks([])
        for sp in ax.spines.values():
            sp.set_edgecolor("#1E293B")
            sp.set_linewidth(1.1)
        ax.set_title(f"{title}\n{subtitle}", loc="left", fontsize=8.1, fontweight="bold",
                     color="#0F172A", pad=5)
    fig.savefig(FIG_DIR / out_name, dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    panels = [
        ("01_hp35_native_pdb_overlay.png",
         "A. Villin HP35 (PDB: 1YRF, 35 res, 3-helix)",
         "Teacher OFF | Live 1.98 A, Headless 0.617 A, Q=1.000"),
        ("04_trpcage_1l2y.png",
         "B. Trp-cage (PDB: 1L2Y, 20 res, alpha+3_10+PPII)",
         "Teacher OFF | Live 0.47 A, Headless 0.496 A, Q=1.000"),
        ("05_ww_betasheet_2f21.png",
         "C. Fip35 WW Domain (PDB: 2F21, 33 res, beta-sheet)",
         "Teacher OFF | Live 1.02 A, Headless 1.903 A, Q=1.000"),
        ("06_amyloid_fibril_2beg.png",
         "D. Abeta(17-42) Fibril (PDB: 2BEG, 26 res x 8)",
         "8/8 cross-beta stack | Live 1.38 A (4.55 A), Q=1.000"),
    ]
    make_godot_plate(panels, "fig2_godot_3d_folds_gallery.pdf")


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.2))
    fig.subplots_adjust(wspace=0.38)

    proteins = ["1YRF\n(HP35, 35)", "1L2Y\n(Trp-cage, 20)", "2F21\n(WW, 33)", "2BEG\n(Abeta, 26)"]
    pdb_rg = [8.946, 7.001, 8.994, 12.820]
    ff_rg = [9.483, 7.322, 9.334, 13.154]
    rmsd = [0.617, 0.496, 1.903, 1.314]

    x = np.arange(len(proteins))
    w = 0.34
    ax1.bar(x - w/2, pdb_rg, width=w, label=r"PDB Exp. $R_g$ ($\mathrm{\AA}$)", color="#64748B", edgecolor="#1E293B")
    ax1.bar(x + w/2, ff_rg, width=w, label=r"FiberFold $R_g$ (Teacher OFF)", color="#2563EB", edgecolor="#1E293B")
    ax1.set_xticks(x)
    ax1.set_xticklabels(proteins)
    ax1.set_ylabel(r"Radius of Gyration $R_g$ ($\mathrm{\AA}$)")
    ax1.set_ylim(0, 16.5)
    ax1.grid(axis="y", linestyle=":", alpha=0.5)

    ax1r = ax1.twinx()
    ax1r.plot(x, rmsd, "o-", color="#DC2626", linewidth=2.0, markersize=7, label=r"Kabsch $C_\alpha$ RMSD ($\mathrm{\AA}$)")
    ax1r.axhline(2.0, color="#DC2626", linestyle="--", linewidth=1.0, alpha=0.65, label=r"$2.0\ \mathrm{\AA}$ Native Threshold")
    for xi, ri in zip(x, rmsd):
        ax1r.annotate(f"{ri:.3f} A", (xi, ri), xytext=(0, 8), textcoords="offset points",
                      ha="center", fontsize=7.8, fontweight="bold", color="#991B1B",
                      bbox=dict(boxstyle="round,pad=0.14", fc="#FEF2F2", ec="#FCA5A5", lw=0.7))
    ax1r.set_ylabel(r"Kabsch $C_\alpha$ RMSD ($\mathrm{\AA}$)", color="#991B1B")
    ax1r.set_ylim(0, 3.6)

    h1, l1 = ax1.get_legend_handles_labels()
    h2, l2 = ax1r.get_legend_handles_labels()
    ax1.legend(h1 + h2, l1 + l2, loc="upper center", bbox_to_anchor=(0.5, -0.15), ncol=2,
               frameon=True, facecolor="white", framealpha=0.95, fontsize=7.3)
    ax1.set_title("A. Native Fold Accuracy Across Topologies (Q = 1.000)", loc="left")

    tiers = ["Low\n(20 ep)", "Mid\n(80 ep)", "Converged\n(450 ep)"]
    tx = np.arange(len(tiers))
    series = [
        ("1YRF (HP35 alpha)", [1.547, 2.146, 0.576], "o-", "#2563EB"),
        ("1L2Y (Trp-cage)", [0.986, 0.759, 0.545], "s-", "#059669"),
        ("2F21 (WW beta-sheet)", [4.056, 3.847, 2.212], "^-", "#D97706"),
        ("2BEG (Abeta arch)", [1.722, 1.186, 1.226], "D-", "#7C3AED"),
    ]
    for lbl, vals, fmt, col in series:
        ax2.plot(tx, vals, fmt, color=col, linewidth=2.0, markersize=6.5, label=lbl)
    ax2.set_xticks(tx)
    ax2.set_xticklabels(tiers)
    ax2.set_ylabel(r"Zero-Shot Kabsch $C_\alpha$ RMSD ($\mathrm{\AA}$)")
    ax2.set_ylim(0, 4.8)
    ax2.grid(axis="y", linestyle=":", alpha=0.5)

    ax2r = ax2.twinx()
    r2_vals = [0.6841, 0.9233, 0.9333]
    ax2r.plot(tx, r2_vals, "x--", color="#0F172A", linewidth=1.7, markersize=7, label=r"Force-Law $R^2$")
    offsets = [(20, -13), (0, -14), (-12, -14)]
    for xi, r2v, off in zip(tx, r2_vals, offsets):
        ax2r.annotate(f"R2={r2v:.3f}", (xi, r2v), xytext=off, textcoords="offset points",
                      ha="center", fontsize=7.5, fontweight="bold", color="#0F172A",
                      bbox=dict(boxstyle="round,pad=0.12", fc="white", ec="none", alpha=0.80))
    ax2r.set_ylabel(r"FiberBrain Force-Law $R^2$ (Teacher OFF)")
    ax2r.set_ylim(0.50, 1.05)

    h3, l3 = ax2.get_legend_handles_labels()
    h4, l4 = ax2r.get_legend_handles_labels()
    ax2.legend(h3 + h4, l3 + l4, loc="upper center", bbox_to_anchor=(0.5, -0.15), ncol=2,
               frameon=True, facecolor="white", framealpha=0.95, fontsize=7.3)
    ax2.set_title("B. Zero-Shot Generalization vs. CA Training Fitness", loc="left")

    fig.savefig(FIG_DIR / "fig3_folding_accuracy_and_ablation.pdf", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig4():
    cb = json.loads((DATA / "contact_brain.json").read_text())["metrics"]
    fig = plt.figure(figsize=(10.6, 4.1))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.08, 1.05], wspace=0.12)

    ax = fig.add_subplot(gs[0])
    cats = ["All Pairs\n(|i-j|>=3)", "Short\n(3..5)", "Medium\n(6..11)", "Long\n(>=12)", "Top-L/2\n(45 Test)", "Top-L/2\n(4 Ext.)"]
    main_vals = [
        cb["test_roc_all"], cb["test_roc_short"], cb["test_roc_med"],
        cb["test_roc_long"], cb["test_top_l2_all"], cb["ext_top_l2_all"],
    ]
    sec_vals = [
        cb["test_pr_all"], cb["test_pr_short"], cb["test_pr_med"],
        cb["test_pr_long"], cb["test_top_l5_all"], cb["ext_top_l5_all"],
    ]
    rand_vals = [
        cb["test_rand_all"], cb["test_rand_short"], cb["test_rand_med"],
        cb["test_rand_long"], cb["test_rand_l2_all"], 0.126,
    ]
    x = np.arange(len(cats))
    w = 0.26
    ax.bar(x - w, main_vals, width=w, label="ROC-AUC / Top-L/2 Prec.", color="#2563EB", edgecolor="#1E293B")
    ax.bar(x, sec_vals, width=w, label="PR-AUC / Top-L/5 Prec.", color="#0D9488", edgecolor="#1E293B")
    ax.bar(x + w, rand_vals, width=w, label="Random Contact Baseline", color="#CBD5E1", edgecolor="#475569")

    for i, (xi, mv, sv) in enumerate(zip(x, main_vals, sec_vals)):
        ax.text(xi - w - (0.04 if i == 4 else 0.0), mv + 0.015, f"{mv:.3f}", ha="center", va="bottom",
                fontsize=6.8, fontweight="bold", color="#1E3A8A")
        ax.text(xi + (0.06 if i == 4 else 0.0), sv + (0.042 if i == 4 else 0.015), f"{sv:.3f}", ha="center", va="bottom",
                fontsize=6.8, color="#115E59")

    ax.set_xticks(x)
    ax.set_xticklabels(cats, fontsize=7.6)
    ax.set_ylabel("Score / Precision (Pure-Int Teacher OFF)")
    ax.set_ylim(0, 0.94)
    ax.grid(axis="y", linestyle=":", alpha=0.5)
    ax.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.94, fontsize=7.4)
    ax.set_title("A. Unseen-Fold Contact Inference (45 Test + 4 Ext.)", loc="left")

    ax2 = fig.add_subplot(gs[1])
    im = Image.open(SHOTS / "07_denovo_sequence_fold.png")
    wi, hi = im.size
    crop = im.crop((0, 0, wi, int(hi * 0.885)))
    ax2.imshow(crop)
    ax2.set_xticks([])
    ax2.set_yticks([])
    for sp in ax2.spines.values():
        sp.set_edgecolor("#1E293B")
        sp.set_linewidth(1.1)
    ax2.set_title("B. Live 3D De Novo Mode (1YRF, 81 Violet Contacts)", loc="left")

    fig.savefig(FIG_DIR / "fig4_denovo_contact_generalization.pdf", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig5():
    panels = [
        ("02_kinetic_traps.png",
         "A. Stress & Prion Kinetic Trapping (1YRF)",
         "88% ensemble trapped (crimson) | R_g = 6.37 A, Q = 73%"),
        ("03_groel_chaperone_rescue.png",
         "B. GroEL/GroES ATP Iterative Annealing Rescue",
         "Hydrophobic unfolding -> closed hydrophilic cage (1 rescued)"),
        ("08_whole_cell_healthy.png",
         "C. WholeCellCA Homeostasis (Lambda = 0.37, 1YRF)",
         "Steady ATP 3.20 mM | 26S Clog 0% | Amyloid 0.00 uM | 0.66 A"),
        ("09_whole_cell_collapse_amyloid.png",
         "D. Proteostasis Collapse & Fibril Growth (Lambda = 3.89)",
         "Osc. ATP + Prot 0.25x (88% Clog) + Ribo 1.80x -> 12.00 uM"),
    ]
    make_godot_plate(panels, "fig5_chaperone_and_wholecell_godot.pdf")


def make_fig6():
    d = json.loads((DATA / "whole_cell_phase_data.json").read_text())
    fig, axes = plt.subplots(2, 2, figsize=(10.6, 7.6))
    fig.subplots_adjust(wspace=0.33, hspace=0.36)

    ax = axes[0, 0]
    grid = d["grid_6x6"]
    chaps = sorted({row["chap"] for row in grid})
    prots = sorted({row["prot"] for row in grid})
    fib_mat = np.zeros((len(chaps), len(prots)))
    lam_mat = np.zeros((len(chaps), len(prots)))
    for row in grid:
        i = chaps.index(row["chap"])
        j = prots.index(row["prot"])
        fib_mat[i, j] = row["fibril_um"]
        lam_mat[i, j] = row["lambda"]
    im = ax.imshow(fib_mat, origin="lower", cmap="YlOrRd", vmin=0, vmax=12.5, aspect="auto")
    for i in range(len(chaps)):
        for j in range(len(prots)):
            col = "white" if fib_mat[i, j] > 5.0 else "#0F172A"
            ax.text(j, i, f"{lam_mat[i, j]:.2f}\n({fib_mat[i, j]:.0f})", ha="center", va="center",
                    fontsize=6.9, fontweight="bold" if fib_mat[i, j] > 0 else "normal", color=col)
    ax.set_xticks(range(len(prots)))
    ax.set_xticklabels([f"{p:.2f}x" for p in prots])
    ax.set_yticks(range(len(chaps)))
    ax.set_yticklabels([f"{c:.2f}x" for c in chaps])
    ax.set_xlabel("26S Proteasome Activity Multiplier")
    ax.set_ylabel("GroEL/Chaperone Rate Multiplier")
    cbar = fig.colorbar(im, ax=ax, fraction=0.046, pad=0.04)
    cbar.set_label("Amyloid Fibril (uM)", fontsize=8.0)
    ax.set_title("A. Proteostasis Phase Tipping (Cells: Lambda, Fibril uM)", loc="left")

    ax = axes[0, 1]
    hd = d["hysteresis_down"]
    hu = d["hysteresis_up"]
    px_d = [r["prot"] for r in hd]
    fy_d = [r["fibril_um"] for r in hd]
    px_u = [r["prot"] for r in hu]
    fy_u = [r["fibril_um"] for r in hu]
    cy_u = [r["clog"] * 100.0 for r in hu]

    ax.plot(px_d, fy_d, "o-", color="#059669", linewidth=2.2, markersize=6, label="Downward Path (Healthy Init)")
    ax.plot(px_u, fy_u, "s--", color="#DC2626", linewidth=2.2, markersize=6, label="Upward Recovery (Amyloid Init)")
    ax.fill_between([0.40, 1.80], 0, 12.0, color="#FEE2E2", alpha=0.25)
    ax.annotate("Bistable Hysteresis\n(Delta k_prot > 1.40x)", xy=(1.02, 7.3), ha="center",
                fontsize=8.2, fontweight="bold", color="#991B1B")
    ax.set_xlabel("26S Proteasome Activity Multiplier")
    ax.set_ylabel("Amyloid Fibril Mass (uM)")
    ax.set_ylim(-0.6, 13.5)
    ax.grid(True, linestyle=":", alpha=0.5)

    ax_b2 = ax.twinx()
    ax_b2.plot(px_u, cy_u, "^:", color="#9A3412", linewidth=1.4, markersize=5, label="26S Clog % (Up Path)")
    ax_b2.set_ylabel("26S Proteasome Clog (%)", color="#9A3412")
    ax_b2.set_ylim(-5, 105)
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax_b2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc=(0.24, 0.16), frameon=True, facecolor="white", framealpha=0.94, fontsize=7.2)
    ax.set_title("B. Irreversible Bistable Amyloid Hysteresis", loc="left")

    ax = axes[1, 0]
    osc = d["osc_period_sweep"]
    per = [r["period_ticks"] for r in osc]
    fib_o = [r["fibril_um"] for r in osc]
    mis_o = [r["misfold_um"] for r in osc]
    mean_a = [r["mean_atp"] for r in osc]
    min_a = [r["min_atp"] for r in osc]

    ax.plot(per, fib_o, "o-", color="#DC2626", linewidth=2.2, markersize=6, label="Amyloid Fibril (uM)")
    ax.plot(per, mis_o, "s-", color="#2563EB", linewidth=1.8, markersize=5.5, label="Soluble Misfolded Pool (uM)")
    ax.axvline(22.5, color="#B45309", linestyle="--", linewidth=1.3, label=r"Critical $T_c \in (20, 30]$")
    ax.set_xlabel("Mitochondrial ATP Oscillation Period (ticks, 0 = Steady)")
    ax.set_ylabel("Concentration (uM)")
    ax.set_ylim(-0.6, 13.5)
    ax.grid(True, linestyle=":", alpha=0.5)

    ax_c2 = ax.twinx()
    ax_c2.plot(per, mean_a, "d--", color="#059669", linewidth=1.5, markersize=5, label="Mean ATP (2.15-2.23 mM)")
    ax_c2.plot(per, min_a, "v:", color="#64748B", linewidth=1.3, markersize=4.5, label="Trough Min ATP (mM)")
    ax_c2.set_ylabel("Cytosolic ATP (mM)", color="#065F46")
    ax_c2.set_ylim(0.4, 3.2)
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax_c2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc=(0.32, 0.24), frameon=True, facecolor="white", framealpha=0.94, fontsize=6.9)
    ax.set_title("C. Matched-Mean-ATP Oscillation Amyloid Ratchet", loc="left")

    ax = axes[1, 1]
    rib = d["ribo_rescue_sweep"]
    rr = [r["ribo_rate"] for r in rib]
    fib_r = [r["fibril_um"] for r in rib]
    lam_r = [r["lambda"] for r in rib]
    mis_r = [r["misfold_um"] for r in rib]

    ax.plot(rr, fib_r, "o-", color="#DC2626", linewidth=2.2, markersize=6, label="Amyloid Fibril (uM)")
    ax.plot(rr, mis_r, "s-", color="#7C3AED", linewidth=1.8, markersize=5.5, label="Soluble Misfolded Pool (uM)")
    ax.axvline(1.0, color="#059669", linestyle="--", linewidth=1.3, label="Safe Elongation Ceiling (<= 1.00x)")
    ax.set_xlabel("80S Ribosome Extrusion Rate Multiplier")
    ax.set_ylabel("Concentration (uM)")
    ax.set_ylim(-0.6, 13.5)
    ax.grid(True, linestyle=":", alpha=0.5)

    ax_d2 = ax.twinx()
    ax_d2.plot(rr, lam_r, "d--", color="#0F172A", linewidth=1.6, markersize=5.5, label=r"Proteostasis Load $\Lambda$")
    ax_d2.axhline(1.0, color="#0F172A", linestyle=":", linewidth=1.0, alpha=0.6)
    ax_d2.set_ylabel(r"Load Ratio $\Lambda = \Phi_{\mathrm{misfold}} / R_{\mathrm{clear}}$")
    ax_d2.set_ylim(0, 3.6)
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax_d2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="upper left", frameon=True, facecolor="white", framealpha=0.94, fontsize=7.1)
    ax.set_title("D. Co-Translational Ribosome-Slowdown Rescue", loc="left")

    fig.savefig(FIG_DIR / "fig6_wholecell_phase_diagrams.pdf", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    make_fig5()
    make_fig6()
    print("Generated 6 figures in", FIG_DIR)
