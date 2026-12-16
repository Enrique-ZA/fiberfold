# Five-Checker Paranoid Formal Verification Audit — FiberFold Lean 4 Suite

**Toolchain:** `leanprover/lean4:v4.35.0-rc3` (`leanexport` NDJSON format `3.1.0`) + pinned Mathlib cache (`mathlib4 @ rev a98628e`)  
**Theorem Scope:** `144` public machine-checked theorems (`125` across `FiberFold.*` + `19` Comparator specifications `FiberFoldChallenge.ff_*` in `Solution.lean` / `Challenge.lean`)  
**Sandbox Note:** Container lacks unprivileged user-namespace creation (`bwrap: setting up uid map: Permission denied`), so both Comparator and Export checks were invoked with `--inadvisably-no-sandbox`.

---

## 1. Strict Source Hygiene & Axiom Audit

- **Targeted Mathlib Imports:** Replacing monolithic `import Mathlib` in `FiberFold/WholeCellProteostasis.lean` and `Challenge.lean` with 11 targeted Mathlib modules reduces the `lake build FiberFold Solution Challenge` graph from `8,984` to **`2,098` jobs** (`0` errors, `0` warnings outside intentional `sorry` declarations in `Challenge.lean`). The four discrete core modules (`NestedCA.lean`, `QuantumLattice.lean`, `FiberBrain.lean`, `FoldingKinematics.lean`) compile strictly on pure Lean core `Init` with zero Mathlib or `Std` imports.
- **Zero Comments / Zero Forbidden Keywords (`strict_word_audit.json`):** Across all `9` `.lean` files (`Challenge.lean`, `FiberFold.lean`, `Solution.lean`, `Verify.lean`, and all `5` modules under `FiberFold/`): `0` line comments (`--`), `0` block comments (`/-`), `0` occurrences of `RSSET`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `bv_decide` (all `10` packed-word bitfield lemmas in `QuantumLattice.lean` were rewritten constructively via `BitVec.getLsbD_of_ge`), `0` `unsafe`, `0` `partial`, `0` `local`, `0` `scoped`, `0` `set_option`, and `0` `sorry` outside `Challenge.lean`.
- **Exhaustive Axiom Inventory (`audit_5checkers/verify_all_axioms.log`, `144 / 144` theorems):**
  - `16` theorems: `0` axioms
  - `12` theorems: `{propext}`
  - `44` theorems: `{propext, Quot.sound}`
  - `72` theorems: `{propext, Classical.choice, Quot.sound}`
  - `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool` / `._native` axioms.

---

## 2. Five-Kernel Paranoid Verification Results

Note on full-library export scope: Calling `lake check --paranoid` without `--from-export` dumps every transitive declaration in Mathlib tactic/elaborator modules (`308,883` declarations, `1.5 GB`, including unused metaprogramming types such as `ProofWidgets.Html`, `Aesop`, and tactic-prelude `sorryAx`). Exporting all `144` public theorems directly via `lake env leanexport FiberFold Solution -- <144 names>` captures every library definition, proof, Lean core primitive, and Mathlib lemma actually depended on by all `144` theorems (`90,600,005` bytes, SHA-256 `468c26007ae9e590554b156225fae7068109e5073623755633231e70002adf41`), and replays that complete dependency closure through `lake check --from-export --paranoid`.

| Checker / Kernel | Implementation & Soundness Guarantee | Comparator (`19` Thms, `121 s`) | Full 144-Theorem Export (`144` Thms, `106 s` check) |
| :--- | :--- | :---: | :---: |
| **`lean`** (`leanchecker-paranoid`) | Official Lean `v4.35.0-rc3` C++ kernel (paranoid + default replay) | **PASS** (exit `0`) | **PASS** (exit `0`) |
| **`nanoda`** (`nanoda_bin`) | Independent external Rust type checker (`nanoda_lib`) | **PASS** (exit `0`) | **PASS** (exit `0`) |
| **`lean4lean`** | Independent Lean 4 kernel implemented in Lean 4 | **PASS** (`17,443` decls) | **PASS** (`17,842` decls) |
| **`con-leche`** (`--verified`) | Lean FRO verified kernel carrying `ConLeche.no_proof_of_False` | **PASS** (`17,442` decls) | **PASS** (`17,841` decls) |
| **`con-ron`** (`--verified`) | Independent Rust port of `con-leche` carrying `conron.no_proof_of_False` | **PASS** (`17,442` decls) | **PASS** (`17,841` decls) |

* **Comparator verdict (`audit_5checkers/lake_comparator_paranoid.log`):** `COMP_EXIT=0` (`121 s`), `"Your solution is okay!"` across all 5 kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and `Lean default`).
* **Full 144-theorem export verdict (`audit_5checkers/lake_check_paranoid.log`, `audit_5checkers/fiberfold_all144.sha256`):** `EXPORT_SECS=7`, `CHECK_EXIT=0` (`106 s`), `Uses axioms: propext, Quot.sound, Classical.choice`, accepted by all 5 kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and `Lean default`).

---

## 3. Reproduction Commands

```bash
cd ./lean

# 1. Clean build and exhaustive 144-theorem axiom audit
lake build FiberFold Solution
lake env lean Verify.lean > audit_5checkers/verify_all_axioms.log

# 2. Five-checker Comparator paranoid run (19 flagship theorems)
lake comparator --paranoid --inadvisably-no-sandbox --config comparator.json

# 3. Full 144-theorem transitive closure export & five-checker paranoid replay
NAMES=$(awk '/^#print axioms /{print $3}' Verify.lean)
lake env leanexport FiberFold Solution -- $NAMES > /tmp/fiberfold_all144.ndjson
lake check --from-export=/tmp/fiberfold_all144.ndjson --paranoid --inadvisably-no-sandbox
```
