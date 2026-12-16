# FiberFold Real-World Data Sources

1. **Villin Headpiece HP35 (PDB: `1YRF`, X-Ray Diffraction)**
   - Sequence (35 residues, PDB 41–75): `LSDEDFKAVFGMTRSAFANLPLWKQQHLKKEKGLF`
   - Native Secondary Structure (`1YRF.pdb`): Helix 1 (43–52), Helix 2 (54–59), Helix 3 (62–73)
   - Hydrophobic Core: `Phe46, Ala49, Phe50, Phe57, Leu60, Trp63`
   - Measured Native $R_g$: `8.946 Å` (80 $C_\alpha$ contacts $< 8.5\text{ Å}$ for $|i-j| \ge 3$)
   - Measured Folding Timescale: `~0.7–4.3 µs`
   - arXiv Reference: `cond-mat/0412128v1` (*Study of the Villin Headpiece folding dynamics by combining coarse-grained Monte Carlo evolution and all-atom Molecular Dynamics*)

2. **Trp-cage Miniprotein (PDB: `1L2Y`, Solution NMR)**
   - Sequence (20 residues, TC5b): `NLYIQWLKDGGPSSGRPPPS`
   - Native Secondary Structure (`1L2Y.pdb`): $\alpha$-Helix (1–9), $3_{10}$-Helix (10–15), Polyproline-II cage (16–20)
   - Hydrophobic Core: `Tyr3, Trp6, Leu7, Pro12, Pro17, Pro18, Pro19`
   - Measured Native $R_g$: `7.001 Å` (52 $C_\alpha$ contacts $< 9.0\text{ Å}$ for $|i-j| \ge 3$)
   - Measured Folding Timescale: `~4.1 µs`, RMSD `< 2.0 Å`
   - arXiv Reference: `physics/0405134v1` (*Folding Trp-cage to NMR resolution native structure using a coarse-grained model*)

3. **Fip35 WW Domain (PDB: `2F21`, X-Ray Diffraction)**
   - Sequence (33 residues, Chain A 6–39): antiparallel 3-stranded $\beta$-sheet fold
   - Native Secondary Structure (`2F21.pdb`): $\beta$-Strand 1 (Trp11–Met15), $\beta$-Strand 2 (Val22–Asn26), $\beta$-Strand 3 (Ser32–Gln33)
   - Measured Native $R_g$: `8.994 Å` (78 $C_\alpha$ contacts $< 8.5\text{ Å}$ for $|i-j| \ge 3$)
   - Measured Folding Timescale: `~14 µs`
   - arXiv Reference: `1111.3518v1` (*Dominant Folding Pathways of a WW Domain*)

4. **Alzheimer's A$\beta$(17–42) Amyloid Fibril (PDB: `2BEG`, Solution NMR)**
   - Sequence (26 residues, Chain A–E 17–42): `LVFFAEDVGSNKGAIIGLMVGGVVIA`
   - Native Cross-$\beta$ Arch (`2BEG.pdb`): $\beta$-Strand 1 (Val18–Ser26), $\beta$-Strand 2 (Ile31–Ile41)
   - Measured Native Monomer $R_g$: `12.820 Å` (44 steric-zipper $C_\alpha$ contacts $< 12.0\text{ Å}$)
   - Measured Inter-Chain Cross-$\beta$ Stacking Step (Chain A $\to$ B): `4.552 Å` (`[-0.1551, 0.3416, -4.5369]`)
   - arXiv References: `1204.1777v3`, `1512.03247v1` (*Amyloid Fibril Solubility*)

5. **GroEL / GroES Chaperonin Iterative Annealing**
   - cis-ring cavity diameter: `~45–80 Å` (7-fold rotational symmetry)
   - Mechanism: ATP-driven hydrophobic-to-hydrophilic wall switch & iterative annealing of kinetically trapped proteins
   - arXiv Reference: `1710.07981v2` (*Signaling Networks and Dynamics of Allosteric Transitions in Bacterial Chaperonin GroEL: Implications for Iterative Annealing of Misfolded Proteins*)
