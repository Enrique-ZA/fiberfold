# FiberFold — Nested Cellular Automata in Cellular and Molecular Biology

**Author:** Enrique Nelson (`enriquenelson@proton.me`, ORCID: [`0009-0003-2916-2513`](https://orcid.org/0009-0003-2916-2513))  
**Preprint & Archive:** [`Draft.pdf`](Draft.pdf) | [`Draft.md`](Draft.md)  
[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25285418.svg)](https://doi.org/10.5281/zenodo.25285418) [![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25285067.svg)](https://doi.org/10.5281/zenodo.25285067)

This repository packages the complete, self-contained artifacts for **FiberFold**: the preprint manuscript, publication figures, 3D pure-integer Godot 4.7.2 molecular-biophysics and whole-cell proteostasis simulator, pure-C sequence-to-contact trainer, RCSB PDB benchmark datasets, companion tissue-scale cellular automaton simulations (`FiberPlanaria` and `FiberAntler`), and the five-kernel machine-checked Lean 4 formalization.

---

## Repository Layout

```text
.
├── Draft.md                        # Polished manuscript source (Markdown + LaTeX)
├── Draft.pdf                       # Compiled 23-page preprint PDF
├── MANUSCRIPT/FIGURES/             # Six publication-grade PDF figures (fig1..fig6)
├── project.godot                   # Godot 4.7.2 project manifest
├── scenes/main.tscn                # Main 3D viewport scene
├── scripts/                        # Pure-integer QuantumLattice, FiberBrain, WholeCellCA,
│                                   # protein simulator, figure generator, and PDF build scripts
├── tests/                          # Headless Godot verification & phase-sweep scripts
├── data/                           # RCSB PDB structures (1YRF, 1L2Y, 2F21, 2BEG), 180-chain
│                                   # non-redundant dataset, frozen ContactFiberBrain weights,
│                                   # and WholeCellCA phase-sweep JSON
├── tools/                          # PDB dataset builder (Python) and pure-C ContactFiberBrain trainer
├── screenshots/                    # Verified 1600x900 Godot 3D captures used in Figures 2, 4, and 5
├── lean/                           # Lean v4.35.0-rc3 formalization (125 library + 19 Comparator thms)
│   ├── FiberFold/                  # NestedCA, QuantumLattice, FiberBrain, FoldingKinematics, WholeCellProteostasis
│   ├── Challenge.lean              # Standalone Comparator problem specification
│   ├── Solution.lean               # Proven Comparator equivalence solution
│   ├── Verify.lean                 # Exhaustive 144-theorem #print axioms check
│   └── audit_5checkers/            # Logs & summary for lean, nanoda, lean4lean, con-leche, con-ron
├── companions/                     # Tissue-scale CA companions (FiberPlanaria, FiberAntler, shared Java core)
├── CITATION.cff                    # Machine-readable citation metadata (GitHub & Zenodo)
└── LICENSE                         # MIT License (code & formalization)
```

---

## Quick-Start Reproduction

### 1. Godot 4.7.2 Headless Verification Suite
Requires **Godot 4.7.2+** on `PATH`:

```bash
godot --headless --path . --script res://tests/test_fiber_fold.gd
godot --headless --path . --script res://tests/test_contact_brain.gd
godot --headless --path . --script res://tests/test_whole_cell_ca.gd
godot --headless --path . --script res://tests/test_generalization_ablation.gd
```

To launch the interactive 3D simulator, open `project.godot` in Godot 4.7.2 or run `godot --path .`.

### 2. Pure-C `ContactFiberBrain` Trainer
Rebuilds the frozen integer weights in `data/contact_brain.json` (`2,400,000` pure-integer Q7 updates):

```bash
gcc -O3 tools/train_contact_brain.c -o train_contact_brain -lm
./train_contact_brain
```

### 3. Lean 4 Build & Five-Kernel Verification
Requires **Lean `v4.35.0-rc3`** (`elan` reads `lean/lean-toolchain`):

```bash
cd lean
lake update mathlib
lake build FiberFold Solution
lake env lean Verify.lean

# Comparator challenge against all five independent kernels:
lake comparator --paranoid --config comparator.json

# Full 144-theorem transitive closure export & five-kernel replay:
NAMES=$(awk '/^#print axioms /{print $3}' Verify.lean)
lake env leanexport FiberFold Solution -- $NAMES > /tmp/fiberfold_all144.ndjson
lake check --from-export=/tmp/fiberfold_all144.ndjson --paranoid
```

Archived logs from all five checkers (`lean` / `leanchecker-paranoid`, `nanoda`, `lean4lean`, `con-leche --verified`, and `con-ron --verified`) are stored in [`lean/audit_5checkers/FIVE_CHECKER_AUDIT.md`](lean/audit_5checkers/FIVE_CHECKER_AUDIT.md).

### 4. Publication Figures
Regenerate all six figure PDFs in `MANUSCRIPT/FIGURES/` (requires Python 3 with `matplotlib` and `numpy`):

```bash
python3 scripts/make_figures.py
```

### 5. Companion Tissue-Scale CA Simulations
`companions/FiberPlanaria/` and `companions/FiberAntler/` contain the Processing (`.pde`) and Java (`.java`) implementations of bioelectric planarian head regeneration (`1 mM BaCl2` / `1-octanol`) and multi-year deer antler pedicle trophic memory, built on `companions/shared/QuantumLattice.java` and `companions/shared/FiberBrain.java`.

---

## License & Citation

- **Software, Scripts, and Lean 4 Proofs:** Released under the [MIT License](LICENSE).
- **Preprint Manuscript & Figures (`Draft.md`, `Draft.pdf`, `MANUSCRIPT/FIGURES/`):** Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
- **Citation:** Use GitHub's **"Cite this repository"** button or [`CITATION.cff`](CITATION.cff).
